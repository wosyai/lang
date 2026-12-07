use super::*;

// Only resolved call receipts contribute to the ordinary specialization
// closure. Each template and arm has its own formal ordinal namespace.
type GenericBody = (usize, usize, Option<usize>);
type FormalSlot = (GenericBody, usize);

fn visit_generic_type_occurrences(
    ty: &ScalarType,
    nested: bool,
    visit: &mut impl FnMut(&str, bool),
) {
    match ty {
        ScalarType::Named { name, .. } => visit(name, nested),
        ScalarType::RawPointer(inner)
        | ScalarType::CheckedReference { inner, .. }
        | ScalarType::Array { element: inner, .. }
        | ScalarType::RuntimeArray { element: inner, .. } =>
            visit_generic_type_occurrences(inner, true, visit),
        ScalarType::Callable { parameters, outputs } => {
            for child in parameters.iter().chain(outputs.outputs.iter().map(|output| &output.ty)) {
                visit_generic_type_occurrences(child, true, visit);
            }
        }
        // Nominal identities are already closed and do not contain caller type variables.
        _ => {}
    }
}

#[derive(Default)]
struct SpecializationDependencies {
    next: BTreeMap<FormalSlot, BTreeSet<FormalSlot>>,
    wrapping: BTreeSet<(FormalSlot, FormalSlot)>,
}

impl SpecializationDependencies {
    fn call(
        &mut self,
        caller: GenericBody,
        parameters: &[crate::scalar::ScalarGenericParameter],
        callee: GenericBody,
        arguments: &[crate::scalar::ScalarTypeArgument],
    ) {
        for (destination, argument) in arguments.iter().enumerate() {
            visit_generic_type_occurrences(&argument.ty, false, &mut |name, wrapped| {
                if let Some(origin) = parameters.iter().position(|parameter| parameter.name == name) {
                    let from = (caller, origin);
                    let to = (callee, destination);
                    self.next.entry(from).or_default().insert(to);
                    if wrapped {
                        self.wrapping.insert((from, to));
                    }
                }
            });
        }
    }

    // Identity/permutation cycles do not manufacture new type shapes.
    // A constructor-growing edge is unbounded precisely when its formal
    // can flow back to its starting slot through other template edges.
    fn validate_finite(&self) -> Result<(), String> {
        for &(origin, destination) in &self.wrapping {
            let mut seen = BTreeSet::new();
            let mut pending = vec![destination];
            while let Some(slot) = pending.pop() {
                if slot == origin {
                    return Err("generic call cycle requires infinitely many concrete types".into());
                }
                if seen.insert(slot) {
                    if let Some(edges) = self.next.get(&slot) { pending.extend(edges); }
                }
            }
        }
        Ok(())
    }
}

type CheckedGenericCall<'a> = (GenericBody, &'a [crate::scalar::ScalarTypeArgument]);
fn checked_generic_calls<'a>(
    cfg: &'a ScalarReferenceCfg,
    declarations: &HashMap<(&wosy_syntax::SourceIdentity, wosy_syntax::ByteSpan), GenericBody>,
) -> Result<Vec<CheckedGenericCall<'a>>, String> {
        let mut calls = Vec::new();
        for point in &cfg.initial_points {
            let CfgPointKind::Call {
                output: 0, expression: ScalarExpression::Call { type_arguments, .. },
                target: ResolvedCallTarget::ModuleCallable {
                    source, declaration_span, concrete: crate::scalar::ConcreteCallSelection::Declaration,
                }, ..
            } = &point.kind else { continue; };
            if type_arguments.is_empty() { continue; }
            let &target = declarations.get(&(source, *declaration_span))
                .ok_or("validated generic body call does not resolve to its checked template")?;
            calls.push((target, type_arguments.as_slice()));
        }
        Ok(calls)
}

pub(super) fn reserve_checked_body_generics<'a>(
    build: &crate::scalar::ScalarBuildValidation<'_>,
    modules: &[(usize, &'a wosy_syntax::SourceIdentity, &'a [ScalarItem])],
    specializations: &mut BTreeMap<usize, BTreeMap<String, LlvmSpecialization<'a>>>,
    overloads: &BTreeMap<usize, BTreeMap<String, LlvmSpecialization<'a>>>,
    symbol: impl Fn(&wosy_syntax::SourceIdentity, &str) -> String,
) -> Result<(), String> {
    use std::collections::VecDeque;

    // Only exact checked declaration identities may reserve a generic
    // instance. User names are used only to construct the assigned symbol.
    let mut declarations = HashMap::new();
    let mut bodies = BTreeMap::new();
    let mut pending = VecDeque::new();
    for &(module, source, items) in modules {
        for (item, row) in items.iter().enumerate() {
            let ScalarItem::Function(function) = row else { continue; };
            for (arm, body) in std::iter::once((None, function))
                .chain(function.overload_arms.iter().enumerate().map(|(i, arm)| (Some(i), arm)))
            {
                if !body.overload_arms.is_empty() { continue; }
                let key = (module, item, arm);
                bodies.insert(key, (source, body));
                if arm.is_none() {
                    if body.generic_parameters.is_empty() {
                        pending.push_back((key, BTreeMap::new()));
                    } else {
                        declarations.insert((source, body.name_span), key);
                    }
                }
            }
        }
    }
    for (&module, rows) in specializations.iter().chain(overloads) {
        pending.extend(rows.values().map(|row| (
            (module, row.item_ordinal, row.arm_index), row.substitutions.clone(),
        )));
    }

    // Collect the call receipts once per body and replay only their type
    // arguments as concrete callers are reached. CFG and AST stay borrowed.
    let mut calls_by_body = BTreeMap::<GenericBody, Vec<CheckedGenericCall<'_>>>::new();
    let mut growth = SpecializationDependencies::default();
    let mut startup_calls = Vec::new();
    for &(module, _, _) in modules {
        for cfg in build.startup_lexical_reference_cfgs(module) {
            startup_calls.extend(checked_generic_calls(cfg, &declarations)?);
        }
    }
    while !startup_calls.is_empty() || !pending.is_empty() {
        let (calls, substitutions): (Cow<_>, _) = if !startup_calls.is_empty() {
            (Cow::Owned(std::mem::take(&mut startup_calls)), BTreeMap::new())
        } else {
            let (caller, substitutions) = pending.pop_front().expect("specialization queue");
            let (_, declaration) = bodies[&caller];
            let calls = match calls_by_body.entry(caller) {
                std::collections::btree_map::Entry::Occupied(existing) => existing.into_mut(),
                std::collections::btree_map::Entry::Vacant(entry) => {
                    let mut calls = Vec::new();
                    for cfg in build.all_body_reference_cfgs(caller.0, caller.1, caller.2) {
                        calls.extend(checked_generic_calls(cfg, &declarations)?);
                    }
                    for &(callee, arguments) in &calls {
                        growth.call(caller, &declaration.generic_parameters, callee, arguments);
                    }
                    growth.validate_finite()?;
                    entry.insert(calls)
                }
            };
            (Cow::Borrowed(calls.as_slice()), substitutions)
        };
        for &(callee, authored) in calls.iter() {
            let (source, template) = bodies[&callee];
            let arguments = authored.iter().map(|row|
                crate::scalar::substitute_type(&row.ty, &substitutions)
            ).collect::<Vec<_>>();
            let base = symbol(source, &template.name);
            let key = generic_specialization_key(&base, &arguments);
            let rows = specializations.get_mut(&callee.0).expect("indexed specialization destination");
            if rows.contains_key(&key) { continue; }
            insert_generic_specialization(rows, template, callee.1, &arguments, &base)?;
            pending.push_back((callee, rows[&key].substitutions.clone()));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn generic_reservation_checks_type_growth_instead_of_counting_instantiations() {
        let first = ((0, 0, None), 0);
        let second = ((0, 1, None), 0);
        let mut graph = SpecializationDependencies::default();
        graph.next.entry(first).or_default().insert(second);
        graph.wrapping.insert((first, second));
        assert!(graph.validate_finite().is_ok(), "acyclic growth is finite");
        graph.next.entry(second).or_default().insert(first);
        assert!(graph.validate_finite().is_err(), "one positive-depth cycle grows indefinitely");
        graph.wrapping.clear();
        assert!(graph.validate_finite().is_ok(), "type-preserving recursion reuses instances");
    }
}
