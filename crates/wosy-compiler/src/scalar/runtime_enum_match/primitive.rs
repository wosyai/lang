use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct IntegerExpression {
    pub(crate) span: ByteSpan,
    pub(crate) ty: ScalarType,
    pub(crate) kind: IntegerKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum IntegerKind {
    Literal(BigInt),
    Formal(ByteSpan),
    Payload(usize),
    Binary { operator: BinaryOperator, operands: Box<[IntegerExpression; 2]> },
}

pub(super) fn compile(
    source: &SourceIdentity, expression: &ScalarExpression, ty: &ScalarType,
    names: &impl Fn(&str) -> Option<(ScalarType, IntegerKind)>, work: &mut usize,
) -> Result<IntegerExpression, Diagnostic> {
    enum Work<'a> {
        Visit(&'a ScalarExpression),
        Combine(ByteSpan, &'a BinaryOperator),
    }
    let mut pending = vec![Work::Visit(expression)];
    let mut operands = Vec::new();
    while let Some(step) = pending.pop() {
        match step {
            Work::Combine(span, operator) => {
                let missing = || diagnostic(source, span, "invalid runtime enum primitive operand");
                let right = operands.pop().ok_or_else(missing)?;
                let left = operands.pop().ok_or_else(missing)?;
                operands.push(IntegerExpression { span, ty: ty.clone(),
                    kind: IntegerKind::Binary { operator: operator.clone(), operands: Box::new([left, right]) } });
            }
            Work::Visit(expression) => {
                let span = expression_span(expression);
                let error = |message| diagnostic(source, span, message);
                analysis_budget::charge_call_work(work, 1)
                    .ok_or_else(|| error("runtime enum primitive expression work cannot be represented"))?;
                if !is_integer_type(ty) { return Err(error("runtime enum expression requires an integer type")); }
                let kind = match expression {
                    ScalarExpression::Name { name, .. } => {
                        let (actual, binding) = names(name)
                            .ok_or_else(|| error("runtime enum expression requires an in-scope primitive binding"))?;
                        if &actual != ty { return Err(error("runtime enum expression binding has a different integer type")); }
                        binding
                    }
                    ScalarExpression::Binary { operator, left, right, .. }
                        if matches!(operator, BinaryOperator::IntegerMode(crate::scalar::IntegerArithmeticKind::Add, crate::scalar::IntegerArithmeticMode::Wrapping) | BinaryOperator::BitAnd
                            | BinaryOperator::BitOr | BinaryOperator::BitXor) => {
                        pending.push(Work::Combine(span, operator));
                        pending.push(Work::Visit(right));
                        pending.push(Work::Visit(left));
                        continue;
                    }
                    _ => {
                        let value = concrete_integer_literal(expression).ok_or_else(||
                            error("runtime enum expression requires a total integer operator, literal or primitive binding"))?;
                        if !integer_literal_fits_type(&value, ty) {
                            return Err(error("payload literal does not fit the declared integer type"));
                        }
                        IntegerKind::Literal(value.into_owned())
                    }
                };
                operands.push(IntegerExpression { span, ty: ty.clone(), kind });
            }
        }
    }
    if operands.len() != 1 {
        return Err(diagnostic(source, expression_span(expression), "invalid runtime enum primitive operand sequence"));
    }
    Ok(operands.pop().unwrap())
}

pub(super) fn comparison_type(left: &ScalarExpression, right: &ScalarExpression, formals: &Formals,
    work: &mut usize,
) -> Option<ScalarType> {
    let mut pending = vec![right, left];
    while let Some(expression) = pending.pop() {
        analysis_budget::charge_call_work(work, 1)?;
        match expression {
            ScalarExpression::Name { name, .. } => {
                let (_, ty) = formals.get(name)?;
                return is_integer_type(ty).then(|| ty.clone());
            }
            ScalarExpression::Binary { left, right, .. } => {
                pending.push(right);
                pending.push(left);
            }
            _ => {}
        }
    }
    None
}

impl IntegerExpression {
    pub(super) fn for_each_formal(&self, visit: &mut impl FnMut(ByteSpan, ByteSpan)) {
        let mut pending = vec![self];
        while let Some(expr) = pending.pop() {
            match &expr.kind {
                IntegerKind::Formal(declaration) => visit(expr.span, *declaration),
                IntegerKind::Binary { operands, .. } => {
                    pending.push(&operands[1]);
                    pending.push(&operands[0]);
                }
                _ => {}
            }
        }
    }
}
