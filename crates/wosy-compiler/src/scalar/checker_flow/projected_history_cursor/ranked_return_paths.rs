//! Rank data preserves path identity without replaying recursive calls.
use super::*;

#[derive(PartialEq, Eq)]
pub(super) enum Operand { Axis(usize), Exact(BigInt) }

#[derive(PartialEq, Eq)]
pub(super) struct RankedStage {
    pub(super) operand: Operand,
    pub(super) guard: wosy_syntax::ByteSpan,
    pub(super) backedge: wosy_syntax::ByteSpan,
    pub(super) taken: bool,
}

pub(super) struct RankedCall {
    pub(super) stages: Vec<RankedStage>,
}

enum Continuation {
    Steps(usize),
    Stage(usize, usize, usize),
    Depths {
        after: usize,
        call: usize,
        stage: usize,
        axis: usize,
        next: BigInt,
        upper: BigInt,
        remaining: VecDeque<(BigInt,BigInt)>,
    },
}

struct Lane {
    state: IntegerInputs,
    history: Vec<CallableHistoryStep>,
    continuation: Continuation,
}

fn exact_depth(value:&BigInt)->Option<u128> {
    let (sign,words)=value.to_u64_digits();
    if sign==num_bigint::Sign::Minus {return None;}
    match words.as_slice() {
        []=>Some(0),
        [low]=>Some(u128::from(*low)),
        [low,high]=>Some(u128::from(*low) | (u128::from(*high)<<64)),
        _=>None,
    }
}

fn after_stage(lane:&mut Lane,stage:&RankedStage,depth:u128,next:Continuation) {
    if depth!=0 {
        lane.history.push(CallableHistoryStep::RankedSourceEdge(
            stage.guard,stage.backedge,stage.taken,depth));
    }
    lane.history.push(CallableHistoryStep::Branch(stage.guard,!stage.taken));
    lane.continuation=next;
}

pub(super) fn publish<'a>(
    failure:IntegerCheckFailure<'a>, steps:&[CallableHistoryStep], calls:&[RankedCall],
    sink:&mut dyn FnMut(IntegerCheckFailure<'a>,Vec<CallableHistoryStep>)->Option<bool>,
)->Option<bool> {
    let mut pending=vec![Lane {state:failure.state, history:Vec::new(),continuation:Continuation::Steps(0)}];
    let zero=BigInt::default();
    while let Some(mut lane)=pending.pop() {
        loop {
            match std::mem::replace(&mut lane.continuation,Continuation::Steps(0)) {
                Continuation::Steps(at) => match steps.get(at) {
                    Some(CallableHistoryStep::UnresolvedRankedReturn(call)) => lane.continuation=Continuation::Stage(at+1,*call,0),
                    Some(event) => {
                        lane.history.push(*event);
                        lane.continuation=Continuation::Steps(at+1);
                    }
                    None => {
                        if sink(IntegerCheckFailure{directive:failure.directive,state:lane.state,
                            axes:failure.axes.clone(),equal_axes:failure.equal_axes.clone()},lane.history)?
                        { return Some(true); }
                        break;
                    }
                },
                Continuation::Stage(after,at,index) => {
                    let call=calls.get(at)?;
                    let Some(stage)=call.stages.get(index) else {
                        lane.continuation=Continuation::Steps(after);
                        continue;
                    };
                    match &stage.operand {
                        Operand::Exact(value) => after_stage(&mut lane,stage,
                            exact_depth(value.max(&zero))?,Continuation::Stage(after,at,index+1)),
                        Operand::Axis(axis) => {
                            let (nonpositive,positive)=lane.state.split_axis(*axis,&BinaryOperator::LessEqual,&zero)?;
                            if !positive.is_unreachable() {
                                let domain=positive.0.iter().try_fold(None,|prior:Option<IntegerSet>,row|
                                    Some(Some(match prior {
                                        Some(prior)=>prior.join((**row.get(*axis)?).clone()),
                                        None=>(**row.get(*axis)?).clone(),
                                    })))??;
                                let mut ranges=domain.intervals().map(|(lo,hi)|(lo.clone(),hi.clone()))
                                    .collect::<VecDeque<_>>();
                                let (next,upper)=ranges.pop_front()?;
                                pending.push(Lane {state:positive,history:lane.history.clone(),
                                    continuation:Continuation::Depths{after,call:at,stage:index,axis:*axis,next,upper,remaining:ranges}});
                            }
                            if nonpositive.is_unreachable() {break;}
                            lane.state=nonpositive;
                            after_stage(&mut lane,stage,0,Continuation::Stage(after,at,index+1));
                        }
                    }
                }
                Continuation::Depths{after,call:at,stage:index,axis,next,upper,mut remaining} => {
                    let stage=calls.get(at)?.stages.get(index)?;
                    // Select a depth only after the authored obligation has
                    // failed. The typed state is narrowed to its feasible
                    // witness before consuming the report quota.
                    let (selected,rest)=lane.state.split_axis(axis,&BinaryOperator::Equal,&next)?;
                    let rest_position=if next<upper {Some((&next+1u8,upper))}
                        else {remaining.pop_front()};
                    if let Some((position,upper))=rest_position.filter(|_|!rest.is_unreachable()) {
                        pending.push(Lane {state:rest,history:lane.history.clone(),
                            continuation:Continuation::Depths{after,call:at,stage:index,axis,next:position,upper,remaining}});
                    }
                    if selected.is_unreachable() {break;}
                    lane.state=selected;
                    after_stage(&mut lane,stage,exact_depth(&next)?,Continuation::Stage(after,at,index+1));
                }
            }
        }
    }
    Some(false)
}
