use super::*;

// Inspect the type checker's input to preparation, not an emitted store.
// In particular do not continue to the call walker with a rejected project.
#[test]
fn nominal_copy_leaf_retains_declared_field_but_no_occurrence_table_after_rejection() {
    let source = SourceIdentity::new("test".into(), "leaf".into(), "src/main.w".into(), "1".into());
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for (record, mutable, field_number) in [
            ("Buffer", true, 0usize), ("Other", true, 0), ("Buffer", true, 1),
            ("Buffer", false, 0),
        ] {
            let member = if field_number == 0 { "entries" } else { "other" };
            let mode = if mutable { "*!" } else { "*" };
            let text = format!("%%start\nstruct copy Slot {{ i32 key; i32 tag; }}\nstruct Buffer {{ Slot[] entries; Slot[] other; }}\nstruct Other {{ Slot[] entries; Slot[] other; }}\nunit({mode}{record},u64,Slot) leaf=fn(next,at,current){{ (*next).{member}[at]=current; }};\n%%end");
            let parsed = crate::parse_source(source.clone(), text, &[]);
            assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
            let decls = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
            let mut module = ScalarModule::new(source.clone(), decls.items, Vec::new());
            module.structs = decls.structs;
            module.target_layout = layout;
            let (inspection, rows) = typecheck_scalar_project_with_occurrences(
                ScalarProject::new(vec![module], vec![source.clone()]),
            );
            let module = &inspection.project.modules[0];
            assert!(rows.is_empty(), "rejected project cannot publish checked occurrences");
            let slot = &module.structs[0];
            let owner = if record == "Buffer" { &module.structs[1] } else { &module.structs[2] };
            let buffer_entries = &module.structs[1].fields[0].id;
            let ScalarItem::Function(f) = &module.items[0] else { panic!("leaf") };
            let [ScalarBlockItem::Assignment(group)] = f.body.items.as_slice() else { panic!("one store") };
            let [target] = group.targets.as_slice() else { panic!("one target") };
            let ScalarPlace::Index { base, index, .. } = &target.place else { panic!("index") };
            let ScalarPlace::Field { base: deref, field: ScalarFieldReference::Resolved(field), .. } = base.as_ref() else { panic!("resolved field") };
            let ScalarPlace::Dereference { pointer, .. } = deref.as_ref() else { panic!("record dereference") };
            assert_eq!(field, &owner.fields[field_number].id);
            assert_eq!(field == buffer_entries, record == "Buffer" && field_number == 0);
            let ScalarType::Callable { parameters, .. } = &f.signature else { panic!("signature") };
            let slot_ty = ScalarType::Struct(slot.id.clone());
            let owner_ty = ScalarType::Struct(owner.id.clone());
            let mode = if mutable { ScalarReferenceMutability::Mutable } else { ScalarReferenceMutability::Shared };
            assert!(matches!(&owner.fields[field_number].ty, ScalarType::RuntimeArray { element, .. } if **element == slot_ty));
            assert_eq!(slot.copy_policy, CopyPolicy::Copy);
            assert!(matches!(parameters.as_slice(),
                [ScalarType::CheckedReference { mutability, inner }, ScalarType::U64, rhs] if *mutability == mode && **inner == owner_ty && rhs == &slot_ty));
            // Names below describe the single assignment; they do not establish a loan.
            let [rhs] = group.values.as_slice() else { panic!("one Copy input") };
            for (expr, formal) in [pointer.as_ref(), index.as_ref(), rhs].into_iter().zip(&f.parameters) {
                assert!(matches!(expr, ScalarExpression::Name { name, .. } if name == formal));
            }
            // Current L1 boundary, not a language rule for a future qualified leaf.
            let expected = if mutable { "assignment place requires a scalar leaf type" }
                else { "assignment dereference requires a mutable checked reference" };
            assert!(inspection.diagnostics.iter().any(|d| d.code == "B0003" && d.message == expected), "{:?}", inspection.diagnostics);
        }
    }
}
