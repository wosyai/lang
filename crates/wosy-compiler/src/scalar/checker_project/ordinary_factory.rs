//! Closed, read-only callable values returned from an actual startup activation.
use super::*;
use super::super::reference::PlainNameIdentity;

/// Captures here are immutable because both the leaf and factory have a
/// checked effect-free shape. Do not extend value snapshots to a writable
/// capture: that needs an environment location shared by its aliases.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Descriptor<'a> {
    pub(super) ty: &'a ScalarType,
    pub(super) factory: PreparedCallable,
    pub(super) site: ByteSpan,
    pub(super) captures: Rc<Vec<BigInt>>,
}

pub(in crate::scalar) struct Template<'a> {
    pub(in crate::scalar) ty: &'a ScalarType,
    pub(in crate::scalar) site: ByteSpan,
    pub(in crate::scalar) source:&'a wosy_syntax::SourceIdentity,
    pub(in crate::scalar) parameters:Vec<usize>,
    writes:bool,
}

pub(super) fn closed(body: &FunctionCallSites) -> bool { template(body).is_some() }

pub(in crate::scalar) fn template(body: &FunctionCallSites) -> Option<Template<'_>> {
    let [out] = body.boundary.results.as_slice() else { return None; };
    let ScalarType::Callable { parameters, outputs } = &out.ty else { return None; };
    if !body.checker_pure_calling_frame() || body.contextual_formal().is_some()
        || !body.call_occurrences.is_empty() || !body.conditionals.is_empty()
        || !body.structure.module_storage_uses.is_empty() || !body.callable_escapes.is_empty()
    { return None; }
    let [block] = body.structure.blocks.as_slice() else { return None; };
    if block.unsafe_context { return None; }
    let [constructed, terminal] = block.items.as_slice() else { return None; };
    let BlockItemKind::ClosureConstruction { span } = constructed.kind else { return None; };
    let BlockItemKind::FinalOutput(slot) = terminal.kind else { return None; };
    let (id, ty, original) = body.structure.projected_lexical_closures.get(&(body.structure.root, constructed.position))?;
    if span != *original || slot.output != 0 || !super::super::scalar_type_equal(ty, &out.ty)
        || !matches!(body.prepared_plain_name(slot.expression), Some(PlainNameIdentity::Lexical(returned)) if returned == id)
    { return None; }
    let (leaf, captures) = body.checked_lexical_descriptor(span)?;
    let writes=super::super::checker_flow::selected_callable::closed_lexical_capture_writes(leaf,captures);
    if (!writes && !super::super::checker_flow::selected_callable::closed_read_only_body(leaf))
        || !leaf.boundary.parameters.iter().map(|argument| &argument.ty).eq(parameters)
        || !leaf.boundary.results.iter().map(|result| &result.ty).eq(outputs.outputs.iter().map(|out| &out.ty))
    { return None; }
    let parent = body.boundary.checker_parameter_bindings.as_deref()?;
    let captures = captures.iter().map(|captured| {
        let at = parent.iter().position(|owner| owner == &captured.identity)?;
        let formal = body.boundary.parameters.get(at)?;
        (formal.ty == captured.ty && is_integer_type(&formal.ty)).then_some(at)
    }).collect::<Option<Vec<_>>>()?;
    Some(Template {ty:&out.ty,site:span,source:&id.source,parameters:captures,writes})
}

pub(super) fn initialize<'a>(
    body: &FunctionCallSites, factory: PreparedCallable, ty: &'a ScalarType,
    actuals: &[&BigInt],
) -> Option<Descriptor<'a>> {
    let built = template(body)?;
    if built.writes || !super::super::scalar_type_equal(built.ty,ty)
        || actuals.len() != body.boundary.parameters.len()
        || !body.boundary.parameters.iter().zip(actuals)
            .all(|(slot, value)| is_integer_type(&slot.ty) && integer_literal_fits_type(value, &slot.ty))
    { return None; }
    let captures = built.parameters.iter().map(|&i| actuals.get(i).map(|value| (*value).clone()))
        .collect::<Option<Vec<_>>>()?;
    Some(Descriptor { ty, factory, site: built.site, captures: Rc::new(captures) })
}
