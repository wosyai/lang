//! Exact return receipts for independent formal arguments, irrespective of arity.
use super::*;

type ProductLane = (Vec<Rc<IntegerSet>>, Vec<IntegerPairPartitionOutput>, Vec<difference::DifferenceCut>);
pub(in super::super) struct ProductPiece {
    inputs: Vec<Rc<IntegerSet>>, span: super::super::ByteSpan, output: IntegerPairPartitionOutput,
    cuts: Vec<difference::DifferenceCut>,
}
pub(in super::super) struct ProductReceipt { pieces: Vec<ProductPiece>, entry: Vec<Rc<IntegerSet>> }

fn independent_cells(row: &IntegerRow, width: usize, work: &mut usize) -> Option<Vec<Rc<IntegerSet>>> {
    if row.entry.is_some() || row.projected_from != 0 { return None; }
    if row.equal_axes.is_none() && row.affine.is_none() {
        return Some(row.cells.get(..width)?.to_vec());
    }
    for i in 0..width {
        for j in 0..i {
            charge_call_work(work, 1)?;
            row.charge_link_lookup(work)?;
            if row.linked_axes(i, j) { return None; }
        }
    }
    Some(row.cells.get(..width)?.to_vec())
}
impl ProductPiece {
    pub(super) fn computed(row: &IntegerRow, width: usize, span: super::super::ByteSpan,
        result: ComputedProjectedValue, work: &mut usize) -> Option<Self> {
        Some(Self { inputs: independent_cells(row, width, work)?, span, cuts: Vec::new(), output: match result {
            ComputedProjectedValue::Singleton(value) => IntegerPairPartitionOutput::Singleton(value),
            ComputedProjectedValue::Identity(axis) => IntegerPairPartitionOutput::InputAlias(axis),
            ComputedProjectedValue::Affine(axis, t) => IntegerPairPartitionOutput::InputAffine(axis,t),
        }})
    }
}
impl ProductReceipt {
    pub(in super::super) fn nullary(value:BigInt,span:super::super::ByteSpan) -> Self {
        Self {entry:Vec::new(),pieces:vec![ProductPiece{inputs:Vec::new(),cuts:Vec::new(),span,
            output:IntegerPairPartitionOutput::Singleton(Rc::new(IntegerSet::singleton(&value)))}]}
    }

    pub(super) fn capture(returned: &[IntegerReturningPath<'_>], computed: &mut Vec<(usize,ComputedIntegerReturn)>,
        entry: Vec<Rc<IntegerSet>>, work: &mut usize) -> Option<Self> {
        let width = entry.len();
        let mut pieces = Vec::new();
        let mut computed = computed.drain(..).peekable();
        for (i, path) in returned.iter().enumerate() {
            while computed.peek().is_some_and(|(at,_)| *at == i) {
                let ComputedIntegerReturn::Product(piece) = computed.next()?.1 else {return None;};
                pieces.push(piece);
            }
            for row in &path.state.0 {
                let inputs = independent_cells(row,width,work)?;
                let output = match path.value {
                    IntegerReturn::Const(v) => IntegerPairPartitionOutput::Singleton(Rc::new(IntegerSet::singleton(v))),
                    IntegerReturn::Alias(id) => {
                        let axis=path.axes.iter().position(|b| *b == id)?;
                        if row.get(axis)?.singleton_value().is_some() {
                            IntegerPairPartitionOutput::Singleton(Rc::clone(&row[axis]))
                        } else if let Some(slot)=(0..width).find(|slot| row.entry_alias(*slot,axis)) {
                            IntegerPairPartitionOutput::InputAlias(slot)
                        } else {
                            let (slot,t)=(0..width).find_map(|slot| Some((slot,row.entry_affine(slot,axis)?)))?;
                            IntegerPairPartitionOutput::InputAffine(slot,t)
                        }
                    }
                };
                pieces.push(ProductPiece{inputs,span:path.span,output,cuts:Vec::new()});
            }
        }
        for (at,result) in computed {
            if at != returned.len() {return None;}
            let ComputedIntegerReturn::Product(p)=result else {return None;};
            pieces.push(p);
        }
        Some(Self { pieces, entry })
    }
    pub(in super::super) fn has_constraints(&self) -> bool {
        self.pieces.iter().any(|piece| !piece.cuts.is_empty())
    }
    pub(in super::super) fn covers(&self, inputs: &[Rc<IntegerSet>], work: &mut usize) -> Option<bool> {
        if self.has_constraints() {
            return covers_cut_product(inputs, &self.pieces, work);
        }
        charge_call_work(work, inputs.len().saturating_mul(self.pieces.len()))?;
        covers_independent_integer_product(inputs, self.pieces.iter().map(|p| p.inputs.as_slice()), work)
    }
    pub(in super::super) fn verify<'a>(&self, producer: &'a FunctionCallSites, guards: &[IntegerSet],
        goal: PartitionedProofGoal<'_>, work: &mut usize) -> Option<PartitionedCallProof<'a>> {
        if self.pieces.iter().any(|piece| !piece.cuts.is_empty()) {
            return self.verify_constrained(producer,guards,goal,work);
        }
        verify_integer_product_return(producer,guards,goal,work,self.pieces.iter().map(|p|(p.span,0,p.inputs.as_slice(),&p.output)))
    }
    fn verify_constrained<'a>(&self, producer: &'a FunctionCallSites, guards: &[IntegerSet],
        goal: PartitionedProofGoal<'_>, work: &mut usize) -> Option<PartitionedCallProof<'a>> {
        let params = &producer.boundary.parameters;
        let bindings = producer.boundary.checker_parameter_bindings.as_deref()?;
        let [result] = producer.boundary.results.as_slice() else {return None;};
        if guards.len() != params.len() || bindings.len() != params.len() {return None;}
        let (relation, expected) = match goal {
            PartitionedProofGoal::Literal(r,v) =>
                (r,IntegerPairPartitionOutput::Singleton(Rc::new(IntegerSet::singleton(v)))),
            PartitionedProofGoal::EntryEquality(axis) => {
                if params.get(axis)?.ty != result.ty {return None;}
                (IntegerRelation::from_operator(&BinaryOperator::Equal)?,IntegerPairPartitionOutput::InputAlias(axis))
            }
            PartitionedProofGoal::EntryAffineComparison {slot,transform,relation} => {
                if params.get(slot)?.ty != result.ty {return None;}
                let (min,max) = super::super::typecheck::integer_bounds(&result.ty)?;
                transform.fits(guards.get(slot)?,&min,&max)?;
                (relation,IntegerPairPartitionOutput::InputAffine(slot,Rc::clone(transform)))
            }
        };
        let mut applicable=false;
        'pieces: for piece in &self.pieces {
            let mut cells=piece.inputs.clone();
            for (cell,guard) in cells.iter_mut().zip(guards) {
                match cell.intersection(guard) {
                    IntegerIntersection::Changed(v)=>*cell=Rc::new(v),
                    IntegerIntersection::Unchanged=>(),
                    IntegerIntersection::Empty=>continue 'pieces,
                }
            }
            if difference::feasible_point(&cells,&piece.cuts,work)?.is_none() {continue;}
            applicable=true;
            let Some(point)=constrained_point(cells,&piece.cuts,&piece.output,relation.complement(),&expected,work)?
                else{continue;};
            let failure = SymbolicLiteralFailure {
                output: piece.span, returned: evaluate_at(&piece.output,&point)?, witness_outside_domain:false,
                state:IntegerInputs::from_cells(vec![point.iter().map(|n|Rc::new(IntegerSet::singleton(n))).collect()]),
                axes:bindings.iter().zip(params).map(|(binding,param)|(binding,&param.ty)).collect(),
            };
            return Some(PartitionedCallProof {applicable,covers_guard:false,failure:Some(failure)});
        }
        Some(PartitionedCallProof {applicable,covers_guard:false,failure:None})
    }

    pub(in super::super) fn image(&self, work: &mut usize) -> Option<IntegerSet> {
        let mut sets=Vec::with_capacity(self.pieces.len());
        for p in &self.pieces {
            let domain=match &p.output {
                IntegerPairPartitionOutput::Singleton(v) => v,
                IntegerPairPartitionOutput::InputAlias(i) | IntegerPairPartitionOutput::InputAffine(i,_) => p.inputs.get(*i)?,
            };
            charge_call_work(work,domain.interval_count().saturating_add(1))?;
            sets.push(match &p.output {
                IntegerPairPartitionOutput::InputAffine(_,t) => t.apply(domain,false),
                _ => domain.as_ref().clone(),
            });
        }
        Some(IntegerSet::union(sets.iter()))
    }
    pub(super) fn attach(&self,path:&IntegerInputs,args:&[ImportedScalarArgument<'_>],types:&[&ScalarType],
        ty:&ScalarType,affine:&mut Option<usize>,meter:&mut usize) -> Option<IntegerInputs> {
        // IntegerInputs cannot encode cross-coordinate cuts. Only the
        // product continuation may consume these relational receipts.
        if args.len()!=types.len() || self.has_constraints() {return None;}
        let mut out=Vec::new();
        let mut used=affine.is_some();
        let work=affine.as_mut().unwrap_or(meter);
        for before in &path.0 {
            // A witnessed intersection alone does not authorize dropping values outside
            // the original proved domain. Require inclusion for every actual argument.
            if args.len() != self.entry.len() {return None;}
            for (arg,domain) in args.iter().zip(&self.entry) {
                match arg {
                    ImportedScalarArgument::Literal(v) if !domain.contains(v) => return None,
                    ImportedScalarArgument::Axis(i) => {
                        let actual = before.get(*i)?;
                        charge_call_work(work, actual.interval_count().saturating_add(domain.interval_count()))?;
                        if !actual.is_subset_of(domain) {return None;}
                    }
                    _ => (),
                }
            }
            let mut matched=false;
            'pieces: for piece in &self.pieces {
                if piece.inputs.len()!=args.len() {return None;}
                charge_call_work(work,before.len().saturating_add(args.len()))?;
                let mut row=before.clone();
                for (arg,cell) in args.iter().zip(&piece.inputs) {
                    match arg {
                        ImportedScalarArgument::Literal(v) if !cell.contains(v) => continue 'pieces,
                        ImportedScalarArgument::Literal(_) => (),
                        ImportedScalarArgument::Axis(i) => {
                            let set=row.get(*i)?;
                            charge_call_work(work,set.interval_count().saturating_add(cell.interval_count()))?;
                            match set.intersection(cell) {
                                IntegerIntersection::Empty => continue 'pieces,
                                IntegerIntersection::Unchanged => (),
                                IntegerIntersection::Changed(set) => {
                                    row.charge_affine_replacement(*i,set.interval_count(),work)?;
                                    row.replace_domain(*i,Rc::new(set));
                                }
                            }
                        }
                    }
                }
                match &piece.output {
                    IntegerPairPartitionOutput::Singleton(v) => { v.singleton_value()?; row.cells.push(Rc::clone(v)); }
                    IntegerPairPartitionOutput::InputAlias(i) | IntegerPairPartitionOutput::InputAffine(i,_) => {
                        if *types.get(*i)? != ty {return None;}
                        let t=match &piece.output {IntegerPairPartitionOutput::InputAffine(_,t)=>Some(t), _=>None};
                        match *args.get(*i)? {
                            ImportedScalarArgument::Literal(v) => {
                                let value=t.map_or_else(||v.clone(),|t|t.apply_point(v));
                                if !super::super::typecheck::integer_literal_fits_type(&value,ty) {return None;}
                                row.cells.push(Rc::new(IntegerSet::singleton(&value)));
                            }
                            ImportedScalarArgument::Axis(axis) => {
                                if let Some(t)=t {
                                    let (min,max)=super::super::typecheck::integer_bounds(ty)?;
                                    t.fits(&row[axis],&min,&max)?;
                                    let plan=row.prepare_affine(axis,&row[axis],t,work)?;
                                    row.append_affine(plan);
                                    used=true;
                                } else {row.append_alias(axis,Rc::clone(&row[axis]));}
                            }
                        }
                    }
                }
                matched=true; out.push(row);
            }
            if !matched {return None;}
        }
        if used {*affine=Some(*work);}
        Some(IntegerInputs(out))
    }
}

/// Subtract every exact return piece from the entry domain. Subtracting
/// a conjunction produces disjoint residuals, one per first failed atom:
/// first the Cartesian intervals, then the ordered difference constraints.
fn covers_cut_product(
    entry: &[Rc<IntegerSet>], pieces: &[ProductPiece], work: &mut usize,
) -> Option<bool> {
    let mut missing = vec![(entry.to_vec(), Vec::new())];
    for piece in pieces {
        if entry.len() != piece.inputs.len() { return None; }
        let mut next = Vec::new();
        for (mut cells, mut cuts) in missing {
            let mut visit = true;
            for (axis, desired) in piece.inputs.iter().enumerate() {
                charge_call_work(work, cells[axis].interval_count().saturating_add(desired.interval_count()))?;
                let common = match cells[axis].intersection(desired) {
                    IntegerIntersection::Empty => { next.push((cells.clone(), cuts.clone())); visit = false; break; }
                    IntegerIntersection::Unchanged => continue,
                    IntegerIntersection::Changed(common) => common,
                };
                let (lo, hi) = cells[axis].extremes()?;
                let mut gaps = Vec::new();
                let mut start = lo.clone();
                for (left, right) in common.intervals() {
                    if &start < left { gaps.push(IntegerSet::closed_interval(start, left - 1u8)?); }
                    start = right + 1u8;
                }
                if &start <= hi { gaps.push(IntegerSet::closed_interval(start, hi.clone())?); }
                let remainder = IntegerSet::union(gaps.iter());
                if let IntegerIntersection::Changed(remaining) = cells[axis].intersection(&remainder) {
                    let mut outside = cells.clone();
                    outside[axis] = Rc::new(remaining);
                    if difference::feasible_point(&outside, &cuts, work)?.is_some() {
                        next.push((outside, cuts.clone()));
                    }
                }
                cells[axis] = Rc::new(common);
            }
            if !visit { continue; }
            for cut in &piece.cuts {
                let mut residual = cuts.clone();
                residual.push(difference::DifferenceCut {
                    from: cut.to, to: cut.from, limit: -&cut.limit - 1u8,
                    from_positive: cut.to_positive, to_positive: cut.from_positive,
                });
                if difference::feasible_point(&cells, &residual, work)?.is_some() {
                    next.push((cells.clone(), residual));
                }
                cuts.push(cut.clone());
                if difference::feasible_point(&cells, &cuts, work)?.is_none() { break; }
            }
        }
        missing = next;
        if missing.is_empty() { return Some(true); }
    }
    Some(missing.is_empty())
}

/// Substitute each callee coordinate with its exact caller expression.
/// Aliased operands pull back to one coordinate; literal arguments are
/// intersected directly. Other coordinates retain their signed cut.
fn add_callee_constraints(
    domains: &mut Vec<Rc<IntegerSet>>, cuts: &mut Vec<difference::DifferenceCut>,
    values: &[IntegerPairPartitionOutput], callee: &[difference::DifferenceCut], work: &mut usize,
) -> Option<bool> {
    let le = IntegerRelation::from_operator(&BinaryOperator::LessEqual)?;
    for cut in callee {
        let left = transform_expression(values.get(cut.to)?, &IntegerAffineTransform::unit(!cut.to_positive, BigInt::default()))?;
        let right = transform_expression(values.get(cut.from)?, &IntegerAffineTransform::unit(!cut.from_positive, cut.limit.clone()))?;
        if matches!((expression_axis(&left), expression_axis(&right)), (Some(a), Some(b)) if a != b) {
            cuts.extend(difference_alternatives(&left, le, &right)?.into_iter().next()?);
            continue;
        }
        let refined = match (expression_axis(&left),expression_axis(&right)) {
            (None,None) => {
                if evaluate_at(&left,&[])? > evaluate_at(&right,&[])? { return Some(false); }
                continue;
            }
            (Some(_),None) => select_literal(domains.clone(),&left, le, &evaluate_at(&right,&[])?,work)?,
            (None,Some(_)) => select_literal(domains.clone(),&right, le.reversed(), &evaluate_at(&left,&[])?,work)?,
            (Some(a),Some(_)) => {
                let identity = IntegerAffineTransform::unit(false,BigInt::default());
                let expected = match &right {IntegerPairPartitionOutput::InputAffine(_, t)=>t.as_ref(), _=>&identity};
                let actual = match &left {IntegerPairPartitionOutput::InputAffine(_, t)=>AxisProofValue::Affine(t), _=>AxisProofValue::Identity};
                let Some((kept,_))=rejected_entry_relation(domains.get(a)?,actual,le.complement(),expected,work)? else {return Some(false);};
                domains[a]=kept;
                continue;
            }
        };
        let Some(refined) = refined.into_iter().next() else {return Some(false);};
        *domains=refined;
    }
    Some(cuts.is_empty() || difference::feasible_point(domains,cuts,work)?.is_some())
}

/// All intermediate result expressions refer to the unchanged caller entry
/// coordinates. This avoids conflating two independent affine provenance groups.
pub(in super::super) struct ProductComposition {
    entry: Vec<Rc<IntegerSet>>,
    lanes: Vec<ProductLane>,
}
pub(in super::super) enum ArgumentSource<'a> { Slot(usize), Literal(&'a BigInt), Boolean(bool), Affine(usize, Vec<IntegerAffineTransform>) }
fn argument_expression(arg: &ArgumentSource<'_>, bindings: &[IntegerPairPartitionOutput]) -> Option<IntegerPairPartitionOutput> {
    match arg {
        ArgumentSource::Literal(n) => Some(IntegerPairPartitionOutput::Singleton(Rc::new(IntegerSet::singleton(n)))),
        ArgumentSource::Slot(slot) => bindings.get(*slot).cloned(),
        ArgumentSource::Boolean(v)=>Some(IntegerPairPartitionOutput::Singleton(Rc::new(IntegerSet::singleton(&BigInt::from(u8::from(*v)))))),
        ArgumentSource::Affine(slot,steps) => steps.iter().try_fold(bindings.get(*slot)?.clone(), |expression,t|transform_expression(&expression,t)),
    }
}

fn restrict_argument(
    domains: &mut [Rc<IntegerSet>], expression: IntegerPairPartitionOutput,
    wanted: &IntegerSet, work: &mut usize,
) -> Option<bool> {
    let (axis, preimage) = match expression {
        IntegerPairPartitionOutput::Singleton(n) => return Some(wanted.contains(n.singleton_value()?)),
        IntegerPairPartitionOutput::InputAlias(axis) => (axis, Cow::Borrowed(wanted)),
        IntegerPairPartitionOutput::InputAffine(axis, t) => (axis, Cow::Owned(t.apply(wanted, true))),
    };
    let current = domains.get_mut(axis)?;
    charge_call_work(work, current.interval_count().saturating_add(preimage.interval_count()))?;
    match current.intersection(&preimage) {
        IntegerIntersection::Empty => return Some(false),
        IntegerIntersection::Changed(v) => *current = Rc::new(v),
        IntegerIntersection::Unchanged => (),
    }
    Some(true)
}

impl ProductComposition {
    pub(in super::super) fn new(entry: Vec<Rc<IntegerSet>>) -> Self {
        Self { lanes: vec![(entry.clone(),(0..entry.len()).map(IntegerPairPartitionOutput::InputAlias).collect(),Vec::new())],entry }
    }
    pub(in super::super) fn bind_arguments(&mut self,args:&[ArgumentSource<'_>]) -> Option<Vec<usize>> {
        let start=self.lanes.first()?.1.len();
        for (_,slots,_) in &mut self.lanes {
            if slots.len()!=start {return None;}
            let bindings=args.iter().map(|arg|argument_expression(arg,slots)).collect::<Option<Vec<_>>>()?;
            slots.extend(bindings);
        }
        Some((start..start+args.len()).collect())
    }
    pub(in super::super) fn slot_count(&self) -> Option<usize> {
        Some(self.lanes.first()?.1.len())
    }
    pub(in super::super) fn finish_frame(&mut self, base:usize, result:usize) -> Option<usize> {
        self.finish_frame_outputs(base, &[result]).map(|outputs| outputs.start)
    }

    pub(in super::super) fn finish_frame_outputs(
        &mut self, base: usize, results: &[usize],
    ) -> Option<std::ops::Range<usize>> {
        // Every tuple component belongs to the same surviving lane and
        // refers to its original entry axes. Project against the intact
        // frame, then retire its locals and publish the receipt together.
        let end = base.checked_add(results.len())?;
        if self.lanes.iter().any(|(_, slots, _)| base > slots.len()
            || results.iter().any(|&result| result >= slots.len()))
        { return None; }
        for (_, slots, _) in &mut self.lanes {
            let outputs = results.iter().map(|&result| slots[result].clone()).collect::<Vec<_>>();
            slots.truncate(base);
            slots.extend(outputs);
        }
        Some(base..end)
    }
    pub(in super::super) fn last_slot(&self) -> Option<usize> {
        self.lanes.first()?.1.len().checked_sub(1)
    }
    pub(in super::super) fn verify_bound_result<'a>(
        &self, provider:&'a FunctionCallSites, arguments:&[usize], result:usize,
        spans:&[super::super::ByteSpan], guard:&[IntegerSet], goal:PartitionedProofGoal<'_>, work:&mut usize,
    ) -> Option<Option<SymbolicLiteralFailure<'a>>> {
        let params=&provider.boundary.parameters;
        let bindings=provider.boundary.checker_parameter_bindings.as_deref()?;
        if arguments.len()!=guard.len() || arguments.len()!=params.len() || arguments.len()!=bindings.len() || spans.len()!=self.lanes.len() {
            return None;
        }
        'lanes: for ((entry,slots,cuts),&span) in self.lanes.iter().zip(spans) {
            let mut domains=entry.clone();
            for (&slot,actual) in arguments.iter().zip(guard) {
                if !restrict_argument(&mut domains,slots.get(slot)?.clone(),actual,work)? {continue 'lanes;}
            }
            if !cuts.is_empty() && difference::feasible_point(&domains,cuts,work)?.is_none(){continue;}
            let output=slots.get(result)?;
            let (relation,expected)=match goal {
                PartitionedProofGoal::Literal(r,v)=>(r,IntegerPairPartitionOutput::Singleton(Rc::new(IntegerSet::singleton(v)))),
                PartitionedProofGoal::EntryEquality(i)=>(
                    IntegerRelation::from_operator(&BinaryOperator::Equal)?,slots.get(*arguments.get(i)?)?.clone()),
                PartitionedProofGoal::EntryAffineComparison {slot,transform,relation}=>(
                    relation,transform_expression(slots.get(*arguments.get(slot)?)?,transform)?),
            };
            let [declared]=provider.boundary.results.as_slice()else{return None;};
            ensure_expression_type(&expected,&domains,cuts,&declared.ty,work)?;
            let Some(point)=constrained_point(domains,cuts,output,relation.complement(),&expected,work)?
                else{continue;};
            let cells=arguments.iter().map(|i|Some(Rc::new(IntegerSet::singleton(&evaluate_at(slots.get(*i)?,&point)?))))
                .collect::<Option<Vec<_>>>()?;
            return Some(Some(SymbolicLiteralFailure{
                output:span,returned:evaluate_at(output,&point)?,witness_outside_domain:false,
                state:IntegerInputs::from_cells(vec![cells]),
                axes:bindings.iter().zip(params).map(|(binding,p)|(binding,&p.ty)).collect(),
            }));
        }
        Some(None)
    }
    fn argument_boxes(
        &self, args: &[ArgumentSource<'_>], parameters: &[ScalarType], work: &mut usize,
    ) -> Option<Vec<Vec<Rc<IntegerSet>>>> {
        if args.len()!=parameters.len() {return None;}
        let mut boxes=Vec::with_capacity(self.lanes.len());
        for (inputs,binding,cuts) in &self.lanes {
            let mut row=Vec::with_capacity(args.len());
            for (arg,parameter) in args.iter().zip(parameters) {
                let expression=match arg {
                    ArgumentSource::Affine(slot,steps)=>{
                        let mut value=binding.get(*slot)?.clone();
                        for t in steps {
                            value=transform_expression(&value,t)?;
                            // The authored intermediate must fit too, even if
                            // the following operation would cancel its offset.
                            ensure_expression_type(&value,inputs,cuts,parameter,work)?;
                        }
                        value
                    }
                    _=>argument_expression(arg,binding)?,
                };
                ensure_expression_type(&expression,inputs,cuts,parameter,work)?;
                let image=match expression {
                    IntegerPairPartitionOutput::Singleton(value)=>value,
                    IntegerPairPartitionOutput::InputAlias(axis)=>inputs.get(axis)?.clone(),
                    IntegerPairPartitionOutput::InputAffine(axis,t)=>{
                        let raw=t.apply(inputs.get(axis)?,false);
                        let bounds=IntegerSet::from_type(parameter)?;
                        Rc::new(match raw.intersection(&bounds) {
                            IntegerIntersection::Unchanged=>raw,
                            IntegerIntersection::Changed(v)=>v,
                            IntegerIntersection::Empty=>return None,
                        })
                    }
                };
                charge_call_work(work,image.interval_count().saturating_add(1))?;
                row.push(image);
            }
            boxes.push(row);
        }
        Some(boxes)
    }
    fn projected_images(boxes:&[Vec<Rc<IntegerSet>>], arity:usize) -> Vec<Rc<IntegerSet>> {
        (0..arity).map(|i| Rc::new(IntegerSet::union(boxes.iter().map(|row|row[i].as_ref())))).collect()
    }
    pub(in super::super) fn argument_images(
        &self, args: &[ArgumentSource<'_>], parameters: &[ScalarType], work: &mut usize,
    ) -> Option<Vec<Rc<IntegerSet>>> {
        let boxes=self.argument_boxes(args,parameters,work)?;
        Some(Self::projected_images(&boxes,args.len()))
    }
    pub(in super::super) fn invoke(&mut self, call: &ActualCallResult, args: &[ArgumentSource<'_>], work: &mut usize) -> Option<()> {
        let mut next=Vec::new();
        let mut visit=|inputs:&[Rc<IntegerSet>], output:&IntegerPairPartitionOutput, callee_cuts:&[difference::DifferenceCut]| -> Option<()> {
            if inputs.len()!=args.len() {return None;}
            'lanes: for (before, bindings,cuts) in &self.lanes {
                let mut domains=before.clone();
                let source = |arg: &ArgumentSource<'_>| argument_expression(arg, bindings);
                for (arg, wanted) in args.iter().zip(inputs) {
                    if !restrict_argument(&mut domains, source(arg)?, wanted, work)? {
                        continue 'lanes;
                    }
                }
                let out=match output {
                    IntegerPairPartitionOutput::Singleton(_) => output.clone(),
                    IntegerPairPartitionOutput::InputAlias(i) => source(args.get(*i)?)?,
                    IntegerPairPartitionOutput::InputAffine(i,t) =>
                        transform_expression(&source(args.get(*i)?)?, t)?,
                };
                let mut cuts=cuts.clone();
                if !callee_cuts.is_empty() {
                    let values=args.iter().map(source).collect::<Option<Vec<_>>>()?;
                    if !add_callee_constraints(&mut domains,&mut cuts,&values,callee_cuts,work)? {continue;}
                } else if !cuts.is_empty() && difference::feasible_point(&domains,&cuts,work)?.is_none(){continue;}
                let mut outputs=bindings.clone();outputs.push(out);
                next.push((domains,outputs,cuts));
            }
            Some(())
        };
        match call {
            ActualCallResult::Product(product) => for p in &product.pieces {
                visit(&p.inputs,&p.output,&p.cuts)?;
            },
            ActualCallResult::PartitionedIntegerPair(pair) if pair.caller_axes == [0,1] =>
                for p in &pair.pieces {if p.anchor!=0{return None;} visit(&p.inputs,&p.output,&[])?;},
            ActualCallResult::PartitionedInteger(pieces) => for p in pieces {
                let output=match &p.output {
                    IntegerPartitionOutput::Singleton(v)=>IntegerPairPartitionOutput::Singleton(Rc::clone(v)),
                    IntegerPartitionOutput::InputAlias=>IntegerPairPartitionOutput::InputAlias(0),
                    IntegerPartitionOutput::InputAffine(t)=>IntegerPairPartitionOutput::InputAffine(0,Rc::clone(t)),
                };
                visit(std::slice::from_ref(&p.input),&output,&[])?;
            }
            _=>return None,
        }
        self.lanes=next; Some(())
    }
    /// Return a concrete point in the original caller domain, with a coherent
    /// value for every callee argument (even when two share the same source).
    #[cfg(test)]
    pub(in super::super) fn reachable_arguments(
        &self, args: &[ArgumentSource<'_>], restrictions: &[IntegerSet], work: &mut usize,
    ) -> Option<Option<Vec<BigInt>>> {
        if args.len() != restrictions.len() { return None; }
        for (before, bindings,cuts) in &self.lanes {
            let mut domains = before.clone();
            let mut expressions = Vec::with_capacity(args.len());
            for (arg, wanted) in args.iter().zip(restrictions) {
                let expression = argument_expression(arg, bindings)?;
                if !restrict_argument(&mut domains, expression.clone(), wanted, work)? {
                    break;
                }
                expressions.push(expression);
            }
            if expressions.len() != args.len() { continue; }
            let Some(witness)=difference::feasible_point(&domains,cuts,work)?else{continue;};
            let point=expressions.iter().map(|expr|evaluate_at(expr,&witness)).collect::<Option<Vec<_>>>()?;
            return Some(Some(point));
        }
        Some(None)
    }
    pub(in super::super) fn verify_reached<'a>(
        &self, call: &ActualCallResult, args: &[ArgumentSource<'_>], provider: &'a FunctionCallSites,
        guard: &[IntegerSet], goal: PartitionedProofGoal<'_>, work: &mut usize,
    ) -> Option<Option<SymbolicLiteralFailure<'a>>> {
        let mut visit = |span, inputs: &[Rc<IntegerSet>], result: &IntegerPairPartitionOutput, callee_cuts:&[difference::DifferenceCut]| {
            if inputs.len() != args.len() || guard.len() != args.len() { return None; }
            'lanes: for (entry, bindings,cuts) in &self.lanes {
                let mut domains = entry.clone();
                let values = args.iter().map(|a| argument_expression(a, bindings)).collect::<Option<Vec<_>>>()?;
                for ((value, available), allowed) in values.iter().zip(inputs).zip(guard) {
                    if !restrict_argument(&mut domains, value.clone(), available, work)?
                        || !restrict_argument(&mut domains, value.clone(), allowed, work)? {
                        continue 'lanes;
                    }
                }
                let mut cuts=cuts.clone();
                if !add_callee_constraints(&mut domains,&mut cuts,&values,callee_cuts,work)? {continue;}
                let output = match result {
                    IntegerPairPartitionOutput::Singleton(_) => result.clone(),
                    IntegerPairPartitionOutput::InputAlias(axis) => values.get(*axis)?.clone(),
                    IntegerPairPartitionOutput::InputAffine(axis, t) => transform_expression(values.get(*axis)?, t)?,
                };
                let (relation,wanted) = match goal {
                    PartitionedProofGoal::EntryEquality(axis) =>
                        (IntegerRelation::from_operator(&BinaryOperator::Equal)?, values.get(axis)?.clone()),
                    PartitionedProofGoal::EntryAffineComparison {slot, transform, relation} => {
                        let wanted=transform_expression(values.get(slot)?,transform)?;
                        let [declared]=provider.boundary.results.as_slice() else{return None;};
                        ensure_expression_type(&wanted,&domains,&cuts,&declared.ty,work)?;
                        (relation,wanted)
                    }
                    PartitionedProofGoal::Literal(relation,bound)=>
                        (relation,IntegerPairPartitionOutput::Singleton(Rc::new(IntegerSet::singleton(bound)))),
                };
                let point=constrained_point(domains,&cuts,&output,relation.complement(),&wanted,work)?;
                let Some(point) = point else { continue; };
                let cells = values.iter().map(|v| Some(Rc::new(IntegerSet::singleton(&evaluate_at(v, &point)?))))
                    .collect::<Option<Vec<_>>>()?;
                return Some(Some(SymbolicLiteralFailure {
                    output: span, returned: evaluate_at(&output, &point)?, witness_outside_domain: false,
                    state: IntegerInputs::from_cells(vec![cells]),
                    axes: provider.boundary.checker_parameter_bindings.as_deref()?.iter().zip(&provider.boundary.parameters)
                        .map(|(binding, parameter)| (binding, &parameter.ty)).collect(),
                }));
            }
            Some(None)
        };
        match call {
            ActualCallResult::Product(product) => for p in &product.pieces {
                if let Some(failure) = visit(p.span, &p.inputs, &p.output, &p.cuts)? { return Some(Some(failure)); }
            },
            ActualCallResult::PartitionedIntegerPair(pair) if pair.caller_axes == [0,1] => for p in &pair.pieces {
                if p.anchor != 0 { return None; }
                if let Some(failure) = visit(p.span, &p.inputs, &p.output, &[])? { return Some(Some(failure)); }
            },
            ActualCallResult::PartitionedInteger(pieces) => for p in pieces {
                let output = match &p.output {
                    IntegerPartitionOutput::Singleton(v) => IntegerPairPartitionOutput::Singleton(Rc::clone(v)),
                    IntegerPartitionOutput::InputAlias => IntegerPairPartitionOutput::InputAlias(0),
                    IntegerPartitionOutput::InputAffine(t) => IntegerPairPartitionOutput::InputAffine(0, Rc::clone(t)),
                };
                let inputs = if args.len() > 1 {
                    // The coincident cursor uses one original axis for all
                    // its formals; preserve their arity in the witness.
                    if !args.windows(2).all(|pair| matches!((&pair[0], &pair[1]),
                        (ArgumentSource::Slot(a), ArgumentSource::Slot(b)) if a == b)) { return None; }
                    Cow::Owned(vec![Rc::clone(&p.input); args.len()])
                } else {
                    Cow::Borrowed(std::slice::from_ref(&p.input))
                };
                if let Some(failure) = visit(p.span, &inputs, &output, &[])? {
                    return Some(Some(failure));
                }
            },
            _ => return None,
        }
        Some(None)
    }

    pub(in super::super) fn typed_output_literal(caller: &FunctionCallSites, expression: OccurrenceOrdinal) -> Option<BigInt> {
        let ty=caller.structure.checked_types.expressions.get(&expression)?;
        if *ty == ScalarType::Bool {
            return caller.structure.checker_ordinary_literal_atoms.get(&expression).cloned();
        }
        let literal=caller.structure.checker_integer_literals.get(&expression)?;
        super::super::typecheck::integer_literal_fits_type(literal,ty).then(||literal.clone())
    }

    pub(in super::super) fn supports_output(caller: &FunctionCallSites, root: FinalOutputSlot) -> bool {
        use super::super::{control::BlockItem, reference::CheckerOrdinaryBoolean as Bool};
        let mut branches = vec![root.expression];
        while let Some(expression) = branches.pop() {
            if matches!(caller.prepared_plain_name(expression), Some(PlainNameIdentity::Lexical(_)))
                || Self::typed_output_literal(caller,expression).is_some() { continue; }
            let Some(ConditionalRegion::Value { condition,then_block,else_block,.. })=caller.conditionals.get(&expression)
                else{return false;};
            if let Some(root) = caller.structure.checker_ordinary_booleans.get(condition) {
                let mut stack = vec![root];
                while let Some(expr)=stack.pop() {
                    match expr {
                        Bool::Constant(_) | Bool::Integer(_) | Bool::Binding(_) => (),
                        Bool::Lexical(p) if !p.contextual => (),
                        Bool::And(pair) | Bool::Or(pair) => stack.extend(pair.iter()),
                        Bool::Not(next) => stack.push(next),
                        _ => return false,
                    }
                }
            } else if !caller.structure.checker_ordinary_integer_comparisons.get(condition).is_some_and(|c|!c.contextual)
                && !matches!(caller.structure.checker_branches.get(condition),Some(CheckerPredicate::Integer(_))) {
                return false;
            }
            for block in [else_block,then_block] {
                let Some([BlockItem{kind:BlockItemKind::FinalOutput(slot),..}])=
                    caller.structure.blocks.get(block.0).map(|b|b.items.as_slice()) else {return false;};
                branches.push(slot.expression);
            }
        }
        true
    }

    fn select_output(
        &mut self, caller: &FunctionCallSites, root: FinalOutputSlot,
        slots: &HashMap<&ReferenceBindingId, usize>, work: &mut usize,
    ) -> Option<(usize,Vec<super::super::ByteSpan>)> {
        use super::super::{control::BlockItem, reference::{CheckerOrdinaryBoolean as Bool, PlainNameIdentity}};
        type BranchDomain = (Vec<Rc<IntegerSet>>, Vec<difference::DifferenceCut>);
        fn split(
            predicate: &Bool, input: BranchDomain, bindings: &[IntegerPairPartitionOutput],
            slots: &HashMap<&ReferenceBindingId, usize>, work: &mut usize,
        ) -> Option<(Vec<BranchDomain>, Vec<BranchDomain>)> {
            match predicate {
                Bool::Constant(v) => return Some(if *v {(vec![input],vec![])}else{(vec![],vec![input])}),
                Bool::Not(inner) => {
                    let (yes,no)=split(inner,input,bindings,slots,work)?;
                    return Some((no,yes));
                }
                Bool::And(pair) | Bool::Or(pair) => {
                    let (mut yes,mut no)=split(&pair[0],input,bindings,slots,work)?;
                    let and=matches!(predicate,Bool::And(_));
                    let open=if and {std::mem::take(&mut yes)}else{std::mem::take(&mut no)};
                    for input in open {
                        let (y,n)=split(&pair[1],input,bindings,slots,work)?;
                        yes.extend(y); no.extend(n);
                    }
                    return Some((yes,no));
                }
                _ => (),
            }
            let (left,right,relation) = match predicate {
                Bool::Binding(id)=>(bindings.get(*slots.get(id)?)?.clone(),
                    IntegerPairPartitionOutput::Singleton(Rc::new(IntegerSet::singleton(&BigInt::from(1u8)))),
                    IntegerRelation::from_operator(&BinaryOperator::Equal)?),
                Bool::Integer(p) => (bindings.get(*slots.get(&p.binding)?)?.clone(),
                    IntegerPairPartitionOutput::Singleton(Rc::new(IntegerSet::singleton(&p.bound))),IntegerRelation::from_operator(&p.operator)?),
                Bool::Lexical(p) if !p.contextual => (
                    bindings.get(*slots.get(&p.operands[0])?)?.clone(),
                    bindings.get(*slots.get(&p.operands[1])?)?.clone(),p.relation),
                _ => return None,
            };
            let (inputs,cuts)=input;
            let select = |mut cells: Vec<Rc<IntegerSet>>, wanted: IntegerRelation, work: &mut usize| {
                match (expression_axis(&left), expression_axis(&right)) {
                    (None,None) => {
                        let yes = wanted.accepts(evaluate_at(&left,&[])?.cmp(&evaluate_at(&right,&[])?));
                        return Some(if yes {vec![cells]}else{vec![]});
                    }
                    (Some(a), Some(b)) if a != b => {
                        // The Cartesian carrier represents this predicate exactly
                        // only if one side has a single possible value.
                        let l = if let Some(v)=cells[a].singleton_value() {Some(evaluate_one(&left,v)?)} else {None};
                        let r = if let Some(v)=cells[b].singleton_value() {Some(evaluate_one(&right,v)?)} else {None};
                        if let Some(value)=l {
                            return select_literal(cells,&right,wanted.reversed(),&value,work);
                        }
                        if let Some(value)=r {
                            return select_literal(cells,&left,wanted,&value,work);
                        }
                        // A relation may be constant throughout two distinct
                        // typed domains even when both coordinates vary.
                        if refuting_point(&cells,&left,wanted,&right,work)?.is_none() {
                            return Some(vec![cells]);
                        }
                        if refuting_point(&cells,&left,wanted.complement(),&right,work)?.is_none() {
                            return Some(vec![]);
                        }
                        return Some(vec![cells]);
                    }
                    (Some(a), Some(_)) => {
                        let id = IntegerAffineTransform::unit(false,BigInt::default());
                        let affine = match &right { IntegerPairPartitionOutput::InputAffine(_,t)=>t.as_ref(),_=>&id };
                        let actual = match &left { IntegerPairPartitionOutput::InputAffine(_,t)=>AxisProofValue::Affine(t),_=>AxisProofValue::Identity };
                        let Some((values,_))=rejected_entry_relation(cells.get(a)?,actual,wanted.complement(),affine,work)?
                            else{return Some(vec![])};
                        cells[a]=values; return Some(vec![cells]);
                    }
                    (Some(_),None) => return select_literal(cells,&left,wanted,&evaluate_at(&right,&[])?,work),
                    (None,Some(_)) => select_literal(cells,&right,wanted.reversed(),&evaluate_at(&left,&[])?,work),
                }
            };
            let with_cuts = |cells: Vec<Rc<IntegerSet>>, relation: IntegerRelation, work: &mut usize| {
                let mut next = Vec::new();
                for selected in select(cells,relation,work)? {
                    match (expression_axis(&left), expression_axis(&right)) {
                        (Some(a),Some(b)) if a != b
                            && selected[a].singleton_value().is_none() && selected[b].singleton_value().is_none()
                            && refuting_point(&selected,&left,relation,&right,work)?.is_some() =>
                        {
                            for mut guards in difference_alternatives(&left,relation,&right)? {
                                guards.extend(cuts.iter().cloned());
                                if difference::feasible_point(&selected,&guards,work)?.is_some() {
                                    next.push((selected.clone(),guards));
                                }
                            }
                        }
                        _ if cuts.is_empty() || difference::feasible_point(&selected,&cuts,work)?.is_some() =>
                            next.push((selected,cuts.clone())),
                        _ => (),
                    }
                }
                Some(next)
            };
            let yes=with_cuts(inputs.clone(),relation,work)?;
            let no=with_cuts(inputs,relation.complement(),work)?;
            Some((yes,no))
        }
        if !covers_independent_integer_product(&self.entry,
            self.lanes.iter().map(|(inputs,_,_)|inputs.as_slice()),work)? { return None; }
        let mut lanes=Vec::new();
        let mut stack=std::mem::take(&mut self.lanes).into_iter()
            .map(|(cells,values,cuts)|((cells,cuts),Rc::new(values),root)).collect::<Vec<_>>();
        while let Some((domain,binding,tail))=stack.pop() {
            let direct = if let Some(PlainNameIdentity::Lexical(id))=caller.prepared_plain_name(tail.expression) {
                Some(binding.get(*slots.get(id)?)?.clone())
            } else { Self::typed_output_literal(caller,tail.expression)
                .map(|literal|IntegerPairPartitionOutput::Singleton(Rc::new(IntegerSet::singleton(&literal)))) };
            if let Some(output)=direct {
                let mut values=Rc::unwrap_or_clone(binding);
                values.push(output);
                lanes.push((domain.0,values,domain.1,tail.span));
                continue;
            }
            let ConditionalRegion::Value{condition,then_block,else_block,..}=caller.conditionals.get(&tail.expression)?
                else {return None;};
            let predicates=&caller.structure;
            let fallback;
            let predicate=if let Some(predicate)=predicates.checker_ordinary_booleans.get(condition) {predicate}
                else {
                    fallback=if let Some(c)=predicates.checker_ordinary_integer_comparisons.get(condition) {Bool::Lexical(c.clone())}
                        else if let Some(CheckerPredicate::Integer(c))=predicates.checker_branches.get(condition) {Bool::Integer(c.clone())}
                        else {return None;};
                    &fallback
                };
            let (yes,no)=split(predicate,domain,&binding,slots,work)?;
            for (boxen,block) in [(no,else_block),(yes,then_block)] {
                let [BlockItem{kind:BlockItemKind::FinalOutput(slot),..}]=caller.structure.blocks.get(block.0)?.items.as_slice()
                    else {return None;};
                stack.extend(boxen.into_iter().map(|cells|(cells,Rc::clone(&binding),*slot)));
            }
        }
        let mut spans=Vec::with_capacity(lanes.len());
        self.lanes=lanes.into_iter().map(|(inputs,values,cuts,span)| {
            spans.push(span);
            (inputs,values,cuts)
        }).collect();
        Some((self.last_slot()?,spans))
    }
    pub(in super::super) fn bind_output(
        &mut self, caller:&FunctionCallSites, tail:FinalOutputSlot,
        slots:&HashMap<&ReferenceBindingId,usize>, work:&mut usize,
    ) -> Option<(usize,Vec<super::super::ByteSpan>)> {
        self.select_output(caller,tail,slots,work)
    }
    pub(in super::super) fn finish_output(
        mut self,caller:&FunctionCallSites,tail:FinalOutputSlot,
        slots:&HashMap<&ReferenceBindingId,usize>,work:&mut usize,
    ) -> Option<ProductReceipt> {
        let (_,spans)=self.bind_output(caller,tail,slots,work)?;
        Some(ProductReceipt{entry:self.entry,pieces:self.lanes.into_iter().zip(spans).map(|((inputs,mut values,cuts),span)| {
            // The lane retains all its original branch constraints.
            Some(ProductPiece{inputs, cuts, span, output:values.pop()?})
        }).collect::<Option<_>>()?})
    }
    pub(in super::super) fn finish(self, span: super::super::ByteSpan, work: &mut usize)->Option<ProductReceipt> {
        let product=ProductReceipt {entry:self.entry, pieces:self.lanes.into_iter().map(|(inputs,mut outputs,cuts)| {
            Some(ProductPiece{span,inputs,output:outputs.pop()?,cuts})
        }).collect::<Option<_>>()?};
        product.covers(&product.entry,work)?.then_some(product)
    }
}

#[cfg(test)]
#[test]
fn reachable_arguments_respect_both_views_of_the_same_input() {
    let full = Rc::new(IntegerSet::closed_interval(BigInt::from(0), BigInt::from(10)).unwrap());
    let mut plan = ProductComposition::new(vec![Rc::clone(&full)]);
    let derived = ActualCallResult::Product(ProductReceipt {
        entry: vec![Rc::clone(&full)],
        pieces: vec![ProductPiece {
            inputs: vec![full],
            cuts: Vec::new(),
            span: super::super::ByteSpan { start: 0, end: 0 },
            output: IntegerPairPartitionOutput::InputAffine(
                0, Rc::new(IntegerAffineTransform::unit(false, BigInt::from(1))),
            ),
        }],
    });
    plan.invoke(&derived, &[ArgumentSource::Slot(0)], &mut 0).unwrap();
    let args = [ArgumentSource::Slot(0), ArgumentSource::Slot(1)];
    let eq = |n| IntegerSet::singleton(&BigInt::from(n));
    assert_eq!(plan.reachable_arguments(&args, &[eq(4), eq(7)], &mut 0), Some(None));
    assert_eq!(plan.reachable_arguments(&args, &[eq(4), eq(5)], &mut 0), Some(Some(vec![4.into(), 5.into()])));
}

fn expression_axis(expr: &IntegerPairPartitionOutput) -> Option<usize> {
    match expr {
        IntegerPairPartitionOutput::Singleton(_) => None,
        IntegerPairPartitionOutput::InputAlias(axis) | IntegerPairPartitionOutput::InputAffine(axis, _) => Some(*axis),
    }
}

fn evaluate_at(expr: &IntegerPairPartitionOutput, point: &[BigInt]) -> Option<BigInt> {
    Some(match expr {
        IntegerPairPartitionOutput::Singleton(v) => v.singleton_value()?.clone(),
        IntegerPairPartitionOutput::InputAlias(axis) => point.get(*axis)?.clone(),
        IntegerPairPartitionOutput::InputAffine(axis, t) => t.apply_point(point.get(*axis)?),
    })
}

/// Exact equality witness for two unit-affine expressions on a Cartesian
/// box. Only a common source can cancel a varying expression.
fn unequal_point(
    inputs: &[Rc<IntegerSet>], left: &IntegerPairPartitionOutput, right: &IntegerPairPartitionOutput,
) -> Option<Option<Vec<BigInt>>> {
    let mut point = inputs.iter().map(|axis| axis.extremes().map(|(lo, _)| lo.clone()))
        .collect::<Option<Vec<_>>>()?;
    if evaluate_at(left, &point)? != evaluate_at(right, &point)? {
        return Some(Some(point));
    }
    let lhs = expression_axis(left);
    let rhs = expression_axis(right);
    for axis in [lhs, rhs].into_iter().flatten() {
        let (lo, hi) = inputs.get(axis)?.extremes()?;
        point[axis] = hi.clone();
        if evaluate_at(left, &point)? != evaluate_at(right, &point)? {
            return Some(Some(point));
        }
        point[axis] = lo.clone();
    }
    Some(None)
}

pub(super) fn refuting_point(
    inputs: &[Rc<IntegerSet>], left: &IntegerPairPartitionOutput, relation: IntegerRelation,
    right: &IntegerPairPartitionOutput, work: &mut usize,
) -> Option<Option<Vec<BigInt>>> {
    use std::cmp::Ordering::{Equal, Less, Greater};
    let rejected = relation.complement();
    if rejected.accepts(Less) && rejected.accepts(Greater) && !rejected.accepts(Equal) {
        return unequal_point(inputs, left, right);
    }
    let lhs = expression_axis(left);
    let rhs = expression_axis(right);
    let mut point = inputs.iter().map(|d| d.extremes().map(|(lo, _)| lo.clone())).collect::<Option<Vec<_>>>()?;
    let identity = IntegerAffineTransform::unit(false, BigInt::default());
    fn axis_transform<'a>(expr: &'a IntegerPairPartitionOutput, identity: &'a IntegerAffineTransform) -> Option<&'a IntegerAffineTransform> {
        match expr {
            IntegerPairPartitionOutput::InputAlias(_) => Some(identity),
            IntegerPairPartitionOutput::InputAffine(_, t) => Some(t.as_ref()),
            _ => None,
        }
    }
    if let (Some(axis), Some(other)) = (lhs,rhs) {
        if axis == other {
            let actual = match left {
                IntegerPairPartitionOutput::InputAffine(_, t) => AxisProofValue::Affine(t),
                _ => AxisProofValue::Identity,
            };
            if let Some((bad,_)) = rejected_entry_relation(inputs.get(axis)?, actual, relation, axis_transform(right, &identity)?, work)? {
                point[axis] = bad.extremes()?.0.clone();
                return Some(Some(point));
            }
            return Some(None);
        }
    }
    let image = |expr: &IntegerPairPartitionOutput,d: Option<usize>| -> Option<IntegerSet> {
        Some(match expr {
            IntegerPairPartitionOutput::Singleton(v) => v.as_ref().clone(),
            _ => axis_transform(expr, &identity)?.apply(inputs.get(d?)?, false),
        })
    };
    let a = image(left,lhs)?;
    let b = image(right,rhs)?;
    let (amin,amax) = a.extremes()?;
    let (bmin,bmax) = b.extremes()?;
    let equal;
    let (av,bv) = if rejected.accepts(Less) && amin < bmax {(amin,bmax)}
        else if rejected.accepts(Greater) && amax > bmin {(amax,bmin)}
        else if rejected.accepts(Equal) {
            equal = match a.intersection(&b) {
                IntegerIntersection::Empty => return Some(None),
                IntegerIntersection::Changed(v) => v,
                IntegerIntersection::Unchanged => a.clone(),
            };
            let n = equal.extremes()?.0;
            (n,n)
        } else {return Some(None);};
    for (expr,axis,value) in [(left,lhs,av),(right,rhs,bv)] {
        if let Some(axis) = axis { point[axis] = axis_transform(expr, &identity)?.inverse().apply_point(value); }
    }
    Some(Some(point))
}

pub(super) fn transform_expression(expr: &IntegerPairPartitionOutput, transform: &IntegerAffineTransform)
    -> Option<IntegerPairPartitionOutput> {
    Some(match expr {
        IntegerPairPartitionOutput::Singleton(value) => IntegerPairPartitionOutput::Singleton(
            Rc::new(IntegerSet::singleton(&transform.apply_point(value.singleton_value()?)))),
        IntegerPairPartitionOutput::InputAlias(axis) if transform.identity_everywhere() =>
            IntegerPairPartitionOutput::InputAlias(*axis),
        IntegerPairPartitionOutput::InputAlias(axis) => IntegerPairPartitionOutput::InputAffine(*axis,
            Rc::new(transform.compose(&IntegerAffineTransform::unit(false, BigInt::default())))),
        IntegerPairPartitionOutput::InputAffine(axis, t) => {
            let combined = transform.compose(t);
            if combined.identity_everywhere() { IntegerPairPartitionOutput::InputAlias(*axis) }
            else { IntegerPairPartitionOutput::InputAffine(*axis, Rc::new(combined)) }
        }
    })
}


fn evaluate_one(expr: &IntegerPairPartitionOutput, value: &BigInt) -> Option<BigInt> {
    Some(match expr {
        IntegerPairPartitionOutput::InputAlias(_) => value.clone(),
        IntegerPairPartitionOutput::InputAffine(_, t) => t.apply_point(value),
        IntegerPairPartitionOutput::Singleton(v) => v.singleton_value()?.clone(),
    })
}

fn select_literal(
    mut cells: Vec<Rc<IntegerSet>>, expr: &IntegerPairPartitionOutput,
    wanted: IntegerRelation, value: &BigInt, work: &mut usize,
) -> Option<Vec<Vec<Rc<IntegerSet>>>> {
    let (axis, relation, cut) = match expr {
        IntegerPairPartitionOutput::InputAlias(axis) => (*axis, wanted, value.clone()),
        IntegerPairPartitionOutput::InputAffine(axis,t) => {
            let (relation,cut) = t.pull_back_cut(wanted,value);
            (*axis,relation,cut)
        }
        _ => return None,
    };
    let domain=cells.get_mut(axis)?;
    charge_call_work(work,domain.interval_count().saturating_add(1))?;
    let kept=domain.keep_relation(relation,&cut);
    if kept.is_empty() {Some(vec![])} else {*domain=Rc::new(kept);Some(vec![cells])}
}

mod difference;


fn difference_alternatives(
    left: &IntegerPairPartitionOutput, relation: IntegerRelation, right: &IntegerPairPartitionOutput,
) -> Option<Vec<Vec<difference::DifferenceCut>>> {
    use std::cmp::Ordering::{Less,Equal,Greater};
    fn term(expr: &IntegerPairPartitionOutput) -> Option<(usize,bool,BigInt)> {
        Some(match expr {
            IntegerPairPartitionOutput::InputAlias(axis) => (*axis,false,BigInt::default()),
            IntegerPairPartitionOutput::InputAffine(axis,t) => (*axis,t.reflected,t.offset.clone()),
            _ => return None,
        })
    }
    let (a,reflect,a0)=term(left)?;
    let (b,r,b0)=term(right)?;
    use difference::DifferenceCut;
    let le=|strict:bool| DifferenceCut {from:b,to:a,limit:&b0-&a0-u8::from(strict),from_positive:!r,to_positive:!reflect};
    let ge=|strict:bool| DifferenceCut {from:a,to:b,limit:&a0-&b0-u8::from(strict),from_positive:!reflect,to_positive:!r};
    Some(match (relation.accepts(Less),relation.accepts(Equal),relation.accepts(Greater)) {
        (true,true,true)=>vec![vec![]],
        (true,true,false)=>vec![vec![le(false)]],
        (false,true,true)=>vec![vec![ge(false)]],
        (true,false,false)=>vec![vec![le(true)]],
        (false,false,true)=>vec![vec![ge(true)]],
        (false,true,false)=>vec![vec![le(false),ge(false)]],
        (true,false,true)=>vec![vec![le(true)],vec![ge(true)]],
        (false,false,false)=>vec![],
    })
}

fn constrained_point(
    mut cells: Vec<Rc<IntegerSet>>, cuts: &[difference::DifferenceCut],
    left:&IntegerPairPartitionOutput, wanted:IntegerRelation,right:&IntegerPairPartitionOutput,work:&mut usize,
) -> Option<Option<Vec<BigInt>>> {
    match (expression_axis(left),expression_axis(right)) {
        (Some(a),Some(b)) if a != b => {
            // Test universality first, then use the full exact inverse relation.
            if refuting_point(&cells,left,wanted.complement(),right,work)?.is_none(){return Some(None);}
            if refuting_point(&cells,left,wanted,right,work)?.is_none(){return difference::feasible_point(&cells,cuts,work);}
            for mut more in difference_alternatives(left,wanted,right)? {
                more.extend(cuts.iter().cloned());
                if let Some(point)=difference::feasible_point(&cells,&more,work)? {return Some(Some(point));}
            }
        }
        (Some(a),Some(_)) => {
            let id=IntegerAffineTransform::unit(false,BigInt::default());
            let transform=match right {IntegerPairPartitionOutput::InputAffine(_,t)=>t.as_ref(),_=>&id};
            let actual=match left {IntegerPairPartitionOutput::InputAffine(_,t)=>AxisProofValue::Affine(t),_=>AxisProofValue::Identity};
            if let Some((values,_))=rejected_entry_relation(cells.get(a)?,actual,wanted.complement(),transform,work)? {
                cells[a]=values;
                return difference::feasible_point(&cells,cuts,work);
            }
        }
        (Some(_),None) => {
            for domain in select_literal(cells,left,wanted,&evaluate_at(right,&[])?,work)? {
                if let Some(point)=difference::feasible_point(&domain,cuts,work)? {return Some(Some(point));}
            }
        }
        (None,Some(_)) => return constrained_point(cells,cuts,right,wanted.reversed(),left,work),
        (None,None) =>
            if wanted.accepts(evaluate_at(left,&[])?.cmp(&evaluate_at(right,&[])?)) {
                return difference::feasible_point(&cells,cuts,work);
            },
    }
    Some(None)
}


fn ensure_expression_type(
    expression:&IntegerPairPartitionOutput, domains:&[Rc<IntegerSet>], cuts:&[difference::DifferenceCut],
    ty:&ScalarType, work:&mut usize,
) -> Option<()> {
    let (lo,hi)=if *ty==ScalarType::Bool {(0.into(),1.into())} else {super::super::typecheck::integer_bounds(ty)?};
    let fits=match expression {
        IntegerPairPartitionOutput::Singleton(n) => {
            let n=n.singleton_value()?;
            n>=&lo && n<=&hi
        }
        IntegerPairPartitionOutput::InputAlias(axis) => {
            let (first,last)=domains.get(*axis)?.extremes()?;
            first>=&lo && last<=&hi
        }
        IntegerPairPartitionOutput::InputAffine(axis,t)=>t.fits(domains.get(*axis)?,&lo,&hi).is_some(),
    };
    if fits {return Some(());}
    if cuts.is_empty(){return None;}
    for (op,bound) in [(BinaryOperator::Less,lo),(BinaryOperator::Greater,hi)] {
        let goal=IntegerRelation::from_operator(&op)?;
        let bound=IntegerPairPartitionOutput::Singleton(Rc::new(IntegerSet::singleton(&bound)));
        if constrained_point(domains.to_vec(),cuts,expression,goal,&bound,work)?.is_some(){return None;}
    }
    Some(())
}
