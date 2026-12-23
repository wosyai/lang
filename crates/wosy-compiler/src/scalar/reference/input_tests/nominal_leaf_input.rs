use super::*;

// Inspect the type checker's input to preparation, not an emitted store.
// In particular do not continue to the call walker with a rejected project.
#[test]
fn nominal_copy_leaf_separates_resolved_place_types_from_store_authority() {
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
            let (inspection, mut rows) = typecheck_scalar_project_with_occurrences(
                ScalarProject::new(vec![module], vec![source.clone()]),
            );
            let module = &inspection.project.modules[0];
            let row = &mut rows[0];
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
            assert_eq!(row.take_expression_type(pointer), Some(parameters[0].clone()));
            if !mutable {
                assert!(inspection.diagnostics.iter().any(|d| d.code == "B0003" && d.message == "assignment dereference requires a mutable checked reference"), "{:?}", inspection.diagnostics);
                assert_ne!(row.take_place_type(&target.place), Some(ScalarType::Struct(slot.id.clone())));
                continue;
            }
            assert_eq!(slot.copy_policy, CopyPolicy::Copy);
            assert_eq!(row.take_place_type(deref), Some(ScalarType::Struct(owner.id.clone())));
            assert_eq!(row.take_place_type(base), Some(owner.fields[field_number].ty.clone()));
            assert_eq!(row.take_expression_type(index), Some(ScalarType::U64));
            assert_eq!(row.take_place_type(&target.place), Some(ScalarType::Struct(slot.id.clone())));
            let [rhs] = group.values.as_slice() else { panic!("one Copy input") };
            assert_eq!(row.take_expression_type(rhs), Some(parameters[2].clone()));
            // Current L1 boundary, not a language rule for a future qualified leaf.
            assert!(inspection.diagnostics.iter().any(|d| d.code == "B0003" && d.message == "assignment place requires a scalar leaf type"), "{:?}", inspection.diagnostics);
        }
    }
}
