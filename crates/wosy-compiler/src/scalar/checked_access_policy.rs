//! Typed bindings to the project's selected checked-access source.
//! Retain its original source identity and executable graph, without
//! adding a structural startup or a callable to the user's package.

use super::{
    SemanticBodyId, SemanticCheckedAccessPolicy, SemanticLookup, SemanticModuleId, SemanticPrimitive,
    SemanticType,
};
use crate::{PreparedScalarProject, ScalarPreparationInputs, StdlibPolicySource};
use std::sync::atomic::Ordering;

pub(super) struct CheckedAccessPolicy {
    selected: SemanticCheckedAccessPolicy,
    companion: Option<Box<PreparedScalarProject>>,
}

impl CheckedAccessPolicy {
    pub(super) fn bind(prepared: &PreparedScalarProject, source: &StdlibPolicySource) -> Result<Self, String> {
        let reject = |detail| format!("{}: {detail}", source.identity.path);
        let target = prepared.project().modules.first().ok_or_else(|| reject("no prepared target".to_owned()))?.target_layout;
        if prepared.project().modules.iter().any(|module| module.target_layout != target) {
            return Err(reject("checked access must use the exact prepared target layout".into()));
        }
        let module = SemanticModuleId::from(&source.identity);
        let existing = prepared.project().modules.iter().find(|found|
            SemanticModuleId::from(&found.source) == module);
        let companion = match existing {
            Some(found) if found.source == source.identity => None,
            Some(_) => return Err(reject("checked-access source conflicts with the accepted module identity".into())),
            None => {
                let parsed = crate::parse_source(source.identity.clone(), source.text.clone(), &source.comment_categories);
                if let Some(error) = parsed.diagnostics.first() {
                    return Err(reject(format!("invalid checked-access policy: {}", error.message)));
                }
                let declarations = crate::derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
                let verified = crate::prepare_scalar_project(vec![(declarations, vec![])],
                    vec![source.identity.clone()], ScalarPreparationInputs { target_layout: target })
                    .map_err(|rejection| reject(format!("invalid checked-access Prepare: {:?}", rejection.diagnostics)))?;
                Some(Box::new(verified))
            }
        };
        let body = companion.as_deref().unwrap_or(prepared);
        if body.project().modules.iter().filter(|loaded| SemanticModuleId::from(&loaded.source) == module)
            .any(|loaded| loaded.items.iter().any(|item| !matches!(item,
                crate::ScalarItem::Function(_) | crate::ScalarItem::Extern(_))))
        {
            // The effective helper ABI is a set of standalone functions,
            // not an implicitly dispatched module initialization.
            return Err(reject("checked-access policy cannot depend on its own ordinary startup".into()));
        }
        let primitive = SemanticType::Primitive;
        let select = |name: &str, parameters| {
            let SemanticLookup::Found(source) = body.semantic_ordinary_body(&SemanticBodyId { module: module.clone(), name: name.into() })
                .result else { return Err(reject(format!("expected one ordinary policy body named {name}"))); };
            let template = source.template_id().ok_or_else(|| reject(format!("{name} has no typed template")))?;
            let signature = SemanticType::Callable { parameters, outputs: vec![primitive(SemanticPrimitive::Unit)] };
            if template.signature != signature || template.generic_arity != 0 {
                return Err(reject(format!("{name} does not implement its checked-access ABI")));
            }
            template.instance(Vec::new()).ok_or_else(|| reject(format!("{name} does not have an ordinary instance")))
        };
        let non_null = select("check_non_null_address",
            vec![SemanticType::RawPointer(Box::new(primitive(SemanticPrimitive::U8)))])?;
        let in_extent = select("check_index_in_extent", vec![primitive(SemanticPrimitive::U64); 2])?;
        source.used.store(true, Ordering::Relaxed);
        Ok(Self { selected: SemanticCheckedAccessPolicy { source: source.identity.clone(), non_null, in_extent }, companion })
    }

    pub(super) fn selected(&self) -> &SemanticCheckedAccessPolicy { &self.selected }

    pub(super) fn companion_for(&self, module: &SemanticModuleId) -> Option<&PreparedScalarProject> {
        (&self.selected.non_null.template.function.module == module).then(|| self.companion.as_deref()).flatten()
    }
}
