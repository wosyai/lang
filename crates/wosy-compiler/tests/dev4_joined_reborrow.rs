use wosy_compiler::{
    analyze_scalar_build, derive_scalar_declarations_from_cst, derive_scalar_program_with_layout,
    emit_scalar_build_project_llvm, emit_scalar_llvm, emit_scalar_project_llvm, parse_source,
    prepare_scalar_project, validate_scalar_project, ScalarModule, ScalarNamespaceBinding,
    ScalarPreparationInputs, ScalarProject, ScalarTargetLayout,
};
use wosy_syntax::SourceIdentity;

#[derive(Clone, Copy)]
enum Expected {
    Valid,
    NullParent,
    DynamicProjection,
    OutOfRangeProjection,
    KnownAbsentProjection,
    LiveConflict,
    LiveSelectedFieldConflict,
    ExactProjectionConflict { target: &'static str, operand: &'static str, loan: &'static str },
    LiveNestedFieldConflict,
    LiveJoinedProjectionConflict,
    LiveParentProjectionConflict,
    LiveLexicalSiblingConflict,
    LiveMutableProjectionConflict,
    LiveIndexedProjectionConflict,
    LiveSiblingIndexConflict,
    LiveAcrossIndependentJoinedFamilies,
    LiveAcrossSecondJoinedFamily,
    LiveAcrossDirectReaderArgument,
    LiveSelectedIndexConflict,
    LiveDescendantConflict,
    LiveFamilyConflict,
    LiveMutableConflict,
    FrozenMutableConflict,
    LiveExclusiveConflict,
    Declined,
}

fn check(text: &str, expected: Expected) {
    check_case(text, expected, None);
}

fn check_case(text: &str, expected: Expected, witness_dir: Option<&str>) {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    for (target, layout) in [
        ("native64", ScalarTargetLayout::NATIVE64),
        ("wasm32", ScalarTargetLayout::WASM32),
    ] {
        let parsed = parse_source(source.clone(), text.to_owned(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let single = derive_scalar_program_with_layout(&parsed.result, layout);
        let project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(single.program.clone(), Vec::new())],
            vec![source.clone()],
        ));
        for (route, diagnostics) in [
            ("standalone", &single.diagnostics), ("project", &project.diagnostics)
        ] {
            match expected {
                Expected::Valid => assert!(diagnostics.is_empty(), "{target}/{route}: {diagnostics:?}"),
                Expected::NullParent | Expected::DynamicProjection | Expected::OutOfRangeProjection | Expected::KnownAbsentProjection => {
                    let (reborrow, message) = match expected {
                        Expected::DynamicProjection => ("&!(*parent).values[index]",
                            "checked projected borrow requires a proved in-range index"),
                        Expected::OutOfRangeProjection => ("&!(*parent).values[2]",
                            "checked projected borrow requires an in-range index into a fixed ordinary scalar array"),
                        Expected::KnownAbsentProjection => ("&!(*parent).values[1]", "missing required dereference origin"),
                        _ => ("&(*parent)", "missing required dereference origin"),
                    };
                    let start = text.find(reborrow).expect("child reborrow") as u32;
                    assert!(diagnostics.iter().any(|diagnostic| {
                        diagnostic.code == "B0003"
                            && diagnostic.message == message
                            && diagnostic.labels.first().is_some_and(|label| label.span.range.start == start)
                    }), "{target}/{route}: {diagnostics:?}");
                }
                Expected::LiveAcrossIndependentJoinedFamilies | Expected::LiveAcrossSecondJoinedFamily => {
                    let (write, borrow, source) = if matches!(expected, Expected::LiveAcrossIndependentJoinedFamilies) {
                        ("first_left = 17;", "&(*first)", "&!first_left")
                    } else {
                        ("second_left = 19;", "&(*second)", "&!second_left")
                    };
                    let mutation = text.find(write).unwrap() as u32;
                    let current = text.find(borrow).unwrap() as u32;
                    let predecessor = text.find(source).unwrap() as u32;
                    assert!(diagnostics.iter().any(|d| d.code == "B0003"
                        && d.labels.first().is_some_and(|label| label.span.range.start == mutation)
                        && d.labels.iter().skip(1).any(|label|
                            matches!(label.span.range.start, start if start == current || start == predecessor))),
                        "{target}/{route}: {diagnostics:?}");
                }
                Expected::LiveAcrossDirectReaderArgument => {
                    let mutation = text.find("direct_owner = 19;")
                        .or_else(|| text.find("direct_owner = false;")).unwrap() as u32;
                    let loan = text.find("&direct_owner").unwrap() as u32;
                    assert!(diagnostics.iter().any(|d| d.code == "B0003"
                        && d.labels.first().is_some_and(|label| label.span.range.start == mutation)
                        && d.labels.iter().skip(1).any(|label| label.span.range.start == loan)),
                        "{target}/{route}: {diagnostics:?}");
                }
                Expected::LiveSiblingIndexConflict => {
                    let projection = "&!(*group).values[0]";
                    let mut issues = text.match_indices(projection);
                    let earlier = issues.next().unwrap().0 as u32;
                    let later = issues.next().unwrap().0 as u32;
                    assert!(diagnostics.iter().any(|d| d.code == "B0003"
                        && d.labels.first().is_some_and(|label| label.span.range.start == later)
                        && d.labels.iter().skip(1).any(|label| label.span.range.start == earlier)),
                        "{target}/{route}: {diagnostics:?}");
                }
                Expected::Declined => assert!(diagnostics.iter().any(|item| item.code == "B0003"), "{target}/{route}: {diagnostics:?}"),
                Expected::ExactProjectionConflict { target: write, operand, loan } => {
                    let start = (text.find(write).expect("conflicting projection") + write.find(operand).unwrap()) as u32;
                    let end = start + operand.len() as u32;
                    let issued = text.find(loan).expect("exact loan") as u32;
                    assert!(diagnostics.iter().any(|d| d.code == "B0003"
                        && d.message == "read or move of unavailable place"
                        && d.labels.first().is_some_and(|label| label.span.range.start == start && label.span.range.end == end)
                        && d.labels.iter().skip(1).any(|label| label.span.range.start == issued
                            && label.span.range.end == issued + loan.len() as u32)),
                        "{target}/{route}: {diagnostics:?}");
                }
                Expected::LiveConflict | Expected::LiveSelectedFieldConflict | Expected::LiveNestedFieldConflict | Expected::LiveJoinedProjectionConflict | Expected::LiveParentProjectionConflict | Expected::LiveLexicalSiblingConflict | Expected::LiveMutableProjectionConflict | Expected::LiveIndexedProjectionConflict | Expected::LiveSelectedIndexConflict | Expected::LiveDescendantConflict | Expected::LiveFamilyConflict | Expected::LiveMutableConflict | Expected::FrozenMutableConflict | Expected::LiveExclusiveConflict => {
                    let write = match expected {
                        Expected::FrozenMutableConflict | Expected::LiveExclusiveConflict => "*child = seen + 4",
                        Expected::LiveSelectedFieldConflict => "owner.left = 3",
                        Expected::LiveNestedFieldConflict => "owner.values[0] = 3",
                        Expected::LiveParentProjectionConflict => "(*parent).value = 4",
                        Expected::LiveLexicalSiblingConflict => "first.other = 4",
                        Expected::LiveJoinedProjectionConflict | Expected::LiveMutableProjectionConflict => "first.value = 3",
                        Expected::LiveSelectedIndexConflict => "bytes[0] = 3",
                        Expected::LiveIndexedProjectionConflict => "first.values[1] = 3",
                        _ => "first = 3",
                    };
                    let write = text.find(write).expect("conflicting write") as u32;
                    let exact_operand = match expected {
                        // Indirect stores first read their checked holder; a direct
                        // projected store is diagnosed at its resolved field token.
                        Expected::FrozenMutableConflict | Expected::LiveExclusiveConflict => Some((1, "child".len())),
                        Expected::LiveSelectedFieldConflict => Some(("owner.".len(), "left".len())),
                        Expected::LiveNestedFieldConflict => Some(("owner.".len(), "values".len())),
                        Expected::LiveParentProjectionConflict => Some(("(*parent).".len(), "value".len())),
                        Expected::LiveLexicalSiblingConflict => Some(("first.".len(), "other".len())),
                        Expected::LiveJoinedProjectionConflict | Expected::LiveMutableProjectionConflict => Some(("first.".len(), "value".len())),
                        Expected::LiveSelectedIndexConflict => Some((0, "bytes".len())),
                        Expected::LiveIndexedProjectionConflict => Some(("first.".len(), "values".len())),
                        _ => None,
                    };
                    let write = write + exact_operand.map_or(0, |(shift, _)| shift as u32);
                    let loan = match expected {
                        Expected::LiveDescendantConflict => "&(*child)",
                        Expected::LiveFamilyConflict => "&(*left)",
                        Expected::LiveMutableConflict => "&!(*parent)",
                        Expected::FrozenMutableConflict => "&(*child)",
                        Expected::LiveExclusiveConflict => "&!(*child)",
                        Expected::LiveJoinedProjectionConflict | Expected::LiveParentProjectionConflict
                            | Expected::LiveLexicalSiblingConflict => "&(*parent).value",
                        Expected::LiveMutableProjectionConflict => "&!(*parent).value",
                        Expected::LiveIndexedProjectionConflict => "&!(*parent).values[1]",
                        _ => "&(*parent)",
                    };
                    let child = text.find(loan).expect("child reborrow") as u32;
                    assert!(diagnostics.iter().any(|diagnostic| {
                        diagnostic.code == "B0003"
                            && (exact_operand.is_none() || diagnostic.message == "read or move of unavailable place")
                            && diagnostic.labels.first().is_some_and(|label| {
                                label.span.range.start == write
                                    && exact_operand.is_none_or(|(_, len)| label.span.range.end == write + len as u32)
                            })
                            && diagnostic.labels.iter().skip(1).any(|label| {
                                label.span.range.start == child
                                    && (exact_operand.is_none() || label.span.range.end == child + loan.len() as u32)
                            })
                    }), "{target}/{route}: {diagnostics:?}");
                }
            }
        }
        if matches!(expected, Expected::Valid) && (text.contains("child") || witness_dir.is_some()) {
            let standalone = emit_scalar_llvm(&single).expect("standalone LLVM").to_text();
            let project = emit_scalar_project_llvm(&project).expect("project LLVM").to_text();
            if let Some(out) = witness_dir.and_then(std::env::var_os) {
                for (route, ir) in [("standalone", standalone), ("project", project)] {
                    let path = std::path::PathBuf::from(&out).join(format!("{target}-{route}.ll"));
                    std::fs::write(path, &ir).unwrap();
                }
            }
        }
    }
}

fn joined(second: &str, child: bool, before_read: &str, after_read: &str) -> String {
    let observe = if child { "*u8 child = &(*parent);" } else { "" };
    let read = if child { "*child" } else { "*parent" };
    format!(r#"%%start
u8(bool) inspect = fn(choose) {{
    u8 first = 7;
    u8 second = 9;
    *!u8 parent = null;
    if (choose) {{ parent = &!first; }} else {{ {second} }};
    {observe}
    {before_read}
    u8 seen = {read};
    {after_read}
    seen
}};
if (inspect(true) != 7 || inspect(false) != 9) {{ core.system_panic(); }};
%%end"#)
}

#[test]
fn nested_holder_liveness_respects_exact_overwrite_and_last_use() {
    let program = r#"%%start
u8(bool, bool) select_value = fn(outer, inner) {
    u8 first = 7;
    u8 second = 9;
    *u8 child = &first;
    if (outer) {
        if (inner) { child = &second; first = 3; } else { second = 11; };
    } else {
        child = &second;
        first = 5;
    };
    u8 value = *child;
    first = 1;
    if (first == 1) { value } else { 0 }
};
u8(bool) inspect = fn(choose) {
    if (choose) {
        if (select_value(true, true) == 9 && select_value(true, false) == 7) { 7 } else { 0 }
    } else {
        if (select_value(false, true) == 9 && select_value(false, false) == 9) { 9 } else { 0 }
    }
};
if (inspect(true) != 7 || inspect(false) != 9) { core.system_panic(); };
%%end"#;
    check_case(program, Expected::Valid, Some("WOSY_NESTED_HOLDER_LIVENESS_IR_DIR"));

    let live = program.replace("second = 11;", "first = 4; second = 11;");
    assert_ne!(live, program);
    check(&live, Expected::ExactProjectionConflict {
        target: "first = 4", operand: "first", loan: "&first",
    });
}

#[test]
fn selected_allocation_loan_ends_before_lexical_cleanup_after_reader_call() {
    let program = r#"%%start
u8(*u8) read_selected = fn(view) { *view };
u8(u64, bool) observe = fn(count, choose) {
    u8[count] first;
    u8[count] second;
    first[0] = 7;
    second[0] = 9;
    *!u8 parent = null;
    if (choose) { parent = &!first[0]; } else { parent = &!second[0]; };
    *u8 child = &(*parent);
    read_selected(child)
};
u8(bool) inspect = fn(choose) { observe(2, choose) };
if (inspect(true) != 7 || inspect(false) != 9) { core.system_panic(); };
%%end"#;
    check_case(program, Expected::Valid, Some("WOSY_ALLOCATED_JOINED_READER_IR_DIR"));

    let duplicate_allocation = program.replace("&!second[0]", "&!first[1]")
        .replace("    u8[count] second;\n", "").replace("second[0] = 9;", "first[1] = 9;");
    assert_ne!(duplicate_allocation, program);
    check(&duplicate_allocation, Expected::NullParent);
}

#[test]
fn selected_allocation_is_explicitly_released_after_certified_reader() {
    let program = r#"%%start
u8(*u8) read_selected = fn(view) { *view };
u8(u64, bool) observe = fn(count, choose) {
    u8[count] first;
    u8[count] second;
    first[0] = 7;
    second[0] = 9;
    *!u8 parent = null;
    if (choose) { parent = &!first[0]; } else { parent = &!second[0]; };
    *u8 child = &(*parent);
    u8 observed = read_selected(child);
    unsafe { core.free(parent); };
    observed
};
u8(bool) inspect = fn(choose) { observe(2, choose) };
if (inspect(true) != 7 || inspect(false) != 9) { core.system_panic(); };
%%end"#;
    check_case(program, Expected::Valid, Some("WOSY_ALLOCATED_JOINED_EXPLICIT_RELEASE_IR_DIR"));
}

#[test]
fn recursive_frames_preserve_distinct_nested_borrow_and_release_endpoints() {
    let program = r#"%%start
u8(*u8) read_selected = fn(view) { *view };
u8(u64, bool) walk = fn(depth, choose) {
    if (depth == 0) {
        0
    } else {
        u8[depth] first;
        u8[depth] second;
        first[0] = 7;
        second[0] = 9;
        *!u8 parent = null;
        if (choose) { parent = &!first[0]; } else { parent = &!second[0]; };
        *u8 child = &(*parent);
        u8 observed = read_selected(child);
        unsafe { core.free(parent); };
        u64 step = 1;
        u8 remaining = walk(depth - step, !choose);
        observed + remaining
    }
};
u8(bool) inspect = fn(choose) {
    if (walk(2, choose) == 16) { if (choose) { 7 } else { 9 } } else { 0 }
};
if (inspect(true) != 7 || inspect(false) != 9) { core.system_panic(); };
%%end"#;
    check_case(program, Expected::Valid, Some("WOSY_RECURSIVE_NESTED_JOINED_RELEASE_IR_DIR"));
}

#[test]
fn exclusive_allocated_family_writes_freezes_resumes_and_releases_per_frame() {
    let program = r#"%%start
u8(*u8) read_selected = fn(view) { *view };
u8(u64, bool) walk = fn(depth, choose) {
    if (depth == 0) {
        0
    } else {
        u8[depth] first;
        u8[depth] second;
        first[0] = 7;
        second[0] = 9;
        *!u8 parent = null;
        if (choose) { parent = &!first[0]; } else { parent = &!second[0]; };
        *!u8 child = &!(*parent);
        u8 before = *child;
        *child = before + 2;
        *u8 frozen = &(*child);
        u8 observed = read_selected(frozen);
        *child = before + 4;
        u8 after = *child;
        unsafe { core.free(parent); };
        u64 step = 1;
        u8 remaining = walk(depth - step, !choose);
        if (observed == before + 2 && after == before + 4) { after + remaining } else { 0 }
    }
};
u8(bool) inspect = fn(choose) {
    if (walk(2, choose) == 24) { if (choose) { 7 } else { 9 } } else { 0 }
};
if (inspect(true) != 7 || inspect(false) != 9) { core.system_panic(); };
%%end"#;
    check_case(program, Expected::Valid, Some("WOSY_EXCLUSIVE_ALLOCATED_FAMILY_IR_DIR"));
}

#[test]
fn checked_release_tracks_selected_allocation_and_its_loan_cohort() {
    let program = r#"%%start
u8(u64, bool) read_other = fn(count, choose) {
    u8[count] first;
    u8[count] second;
    first[0] = 7;
    second[0] = 9;
    *u8 selected = &first[1];
    *u8 child = &second[0];
    if (choose) {
        selected = &second[1];
        child = &first[0];
    };
    unsafe { core.free(selected); };
    *child
};
u8(bool) inspect = fn(choose) { read_other(2, choose) };
if (inspect(true) != 7 || inspect(false) != 9) { core.system_panic(); };
%%end"#;
    check_case(program, Expected::Valid, Some("WOSY_CHECKED_RELEASE_COHORT_IR_DIR"));

}

#[test]
fn distinct_joined_shared_child_is_resolved_per_path() {
    check(&joined("parent = &!second;", false, "", ""), Expected::Valid);
    check(&joined("parent = &!second;", true, "", "first = 3;"), Expected::Valid);
}

#[test]
fn conditional_null_parent_does_not_issue_a_child_loan() {
    check(&joined("second;", true, "", ""), Expected::NullParent);
}

#[test]
fn joined_sibling_scalar_fields_keep_disjoint_place_authority() {
    let program = joined("parent = &!owner.right;", true, "", "owner.other = 4; u8 observed = *child;")
        .replace("%%start\n", "%%start\nstruct copy Trio { u8 left; u8 right; u8 other; }\n")
        .replace("u8 first = 7;\n    u8 second = 9;",
            "Trio owner = { .left = 7; .right = 9; .other = 0; };")
        .replace("&!first", "&!owner.left")
        .replace("    seen\n", "    if (observed == seen && owner.other == 4) { observed } else { 0 }\n");
    check_case(&program, Expected::Valid, Some("WOSY_JOINED_SIBLING_FIELDS_IR_DIR"));
    let live = program.replace("owner.other = 4;", "owner.left = 3; owner.other = 4;");
    assert_ne!(live, program);
    check(&live, Expected::LiveSelectedFieldConflict);
    let overlapping = program.replace("&!owner.right", "&!owner.left");
    assert_ne!(overlapping, program);
    check(&overlapping, Expected::NullParent);
}

fn independent_index_parameter(program: &str) -> String {
    let result = program
        .replace("u8(bool) inspect = fn(choose)", "u8(bool, u64) inspect = fn(choose, index)")
        .replace("inspect(true)", "inspect(true, 0)")
        .replace("inspect(false)", "inspect(false, 1)");
    assert_ne!(result, program);
    result
}

#[test]
fn joined_constant_array_elements_keep_disjoint_place_authority() {
    let program = joined("parent = &!bytes[1];", true, "", "bytes[2] = 4; u8 observed = *child;")
        .replace("u8 first = 7;\n    u8 second = 9;", "u8[3] bytes = [7, 9, 0];")
        .replace("&!first", "&!bytes[0]")
        .replace("    seen\n", "    if (observed == seen && bytes[2] == 4) { observed } else { 0 }\n");
    check_case(&program, Expected::Valid, Some("WOSY_JOINED_ARRAY_ELEMENTS_IR_DIR"));
    let live = program.replace("bytes[2] = 4;", "bytes[0] = 3; bytes[2] = 4;");
    assert_ne!(live, program);
    check(&live, Expected::LiveSelectedIndexConflict);
    let overlapping = program.replace("&!bytes[1]", "&!bytes[0]");
    assert_ne!(overlapping, program);
    check(&overlapping, Expected::NullParent);
    let calculated = program.replace("parent = &!bytes[1];", "u64 slot = 0 + 1; parent = &!bytes[slot];");
    assert_ne!(calculated, program);
    check_case(&calculated, Expected::Valid, Some("WOSY_JOINED_CALCULATED_ELEMENTS_IR_DIR"));
    let dynamic = program.replace("parent = &!bytes[1];", "parent = &!bytes[index];");
    assert_ne!(dynamic, program);
    check(&independent_index_parameter(&dynamic), Expected::NullParent);
}

#[test]
fn joined_composite_places_preserve_index_and_field_disjointness() {
    let program = joined("parent = &!owner.values[1];", true, "", "owner.other[0] = 4; u8 observed = *child;")
        .replace("%%start\n", "%%start\nstruct Record { u8[2] values; u8[2] other; }\n")
        .replace("u8 first = 7;\n    u8 second = 9;",
            "Record owner = { .values = [7, 9]; .other = [0, 0]; };")
        .replace("&!first", "&!owner.values[0]")
        .replace("    seen\n", "    if (observed == seen && owner.other[0] == 4) { observed } else { 0 }\n");
    check_case(&program, Expected::Valid, Some("WOSY_JOINED_COMPOSITE_PLACES_IR_DIR"));
    let live = program.replace("owner.other[0] = 4;", "owner.values[0] = 3; owner.other[0] = 4;");
    assert_ne!(live, program);
    check(&live, Expected::LiveNestedFieldConflict);
    let overlapping = program.replace("&!owner.values[1]", "&!owner.values[0]");
    assert_ne!(overlapping, program);
    check(&overlapping, Expected::NullParent);
    let calculated = program.replace("parent = &!owner.values[1];", "parent = &!owner.values[1 + 0];");
    assert_ne!(calculated, program);
    check_case(&calculated, Expected::Valid, Some("WOSY_JOINED_CALCULATED_COMPOSITE_IR_DIR"));
    let dynamic = program.replace("parent = &!owner.values[1];", "parent = &!owner.values[index];");
    assert_ne!(dynamic, program);
    check(&independent_index_parameter(&dynamic), Expected::NullParent);
}

#[test]
fn joined_nested_selection_resolves_four_exact_lexical_predecessors() {
    let program = r#"%%start
u8(bool, bool) select_value = fn(outer, inner) {
    u8 first = 7;
    u8 second = 8;
    u8 third = 9;
    u8 fourth = 10;
    *!u8 parent = null;
    if (outer) {
        if (inner) { parent = &!first; } else { parent = &!second; };
    } else {
        if (inner) { parent = &!third; } else { parent = &!fourth; };
    };
    *u8 child = &(*parent);
    u8 seen = *child;
    first = 3;
    if (first == 3) { seen } else { 0 }
};
u8(bool) inspect = fn(choose) {
    if (choose) {
        if (select_value(true, true) == 7 && select_value(true, false) == 8) { 7 } else { 0 }
    } else {
        if (select_value(false, true) == 9 && select_value(false, false) == 10) { 9 } else { 0 }
    }
};
if (inspect(true) != 7 || inspect(false) != 9) { core.system_panic(); };
%%end"#;
    check_case(program, Expected::Valid, Some("WOSY_JOINED_FOUR_PARENTS_IR_DIR"));
    let overlap = program.replace("parent = &!fourth;", "fourth; parent = &!first;");
    assert_ne!(overlap, program);
    check(&overlap, Expected::NullParent);
    let absent = program.replace("parent = &!fourth;", "fourth;");
    assert_ne!(absent, program);
    check(&absent, Expected::NullParent);
    let above_cap = program
        .replace("u8(bool, bool) select_value = fn(outer, inner)",
            "u8(bool, bool, bool) select_value = fn(outer, inner, extra)")
        .replace("u8 fourth = 10;", "u8 fourth = 10; u8 fifth = 11;")
        .replace("parent = &!fourth;", "if (extra) { parent = &!fourth; } else { parent = &!fifth; };")
        .replace("select_value(true, true)", "select_value(true, true, false)")
        .replace("select_value(true, false)", "select_value(true, false, false)")
        .replace("select_value(false, true)", "select_value(false, true, false)")
        .replace("select_value(false, false) == 10",
            "select_value(false, false, true) == 10 && select_value(false, false, false) == 11");
    assert_ne!(above_cap, program);
    check(&above_cap, Expected::Valid);
    let absent_fifth = above_cap.replace("parent = &!fifth;", "fifth;");
    check(&absent_fifth, Expected::NullParent);
}

#[test]
fn joined_predecessors_reuse_same_loan_across_independent_edges() {
    let program = r#"%%start
u8(bool, bool) select_value = fn(outer, inner) {
    u8 first = 7;
    u8 second = 9;
    u8 third = 13;
    u8 fourth = 15;
    *!u8 parent = null;
    *u8 side = null;
    if (outer) { parent = &!first; } else { parent = &!second; };
    if (inner) { side = &third; } else { side = &fourth; };
    *u8 child = &(*parent);
    u8 seen = *child;
    u8 side_value = *side;
    first = 3;
    bool correct_side = if (inner) { side_value == 13 } else { side_value == 15 };
    if (first == 3 && correct_side) { seen } else { 0 }
};
u8(bool) inspect = fn(choose) {
    u8 left = select_value(choose, true);
    u8 right = select_value(choose, false);
    if (left == right) { left } else { 0 }
};
if (inspect(true) != 7 || inspect(false) != 9) { core.system_panic(); };
%%end"#;
    check_case(program, Expected::Valid, Some("WOSY_JOINED_DUPLICATE_EDGES_IR_DIR"));
    let live = program.replace("u8 seen = *child;\n    u8 side_value = *side;\n    first = 3;",
        "first = 3;\n    u8 seen = *child;\n    u8 side_value = *side;");
    assert_ne!(live, program);
    check(&live, Expected::LiveConflict);
}

#[test]
fn joined_struct_parent_reborrows_one_exact_scalar_field() {
    let program = joined("parent = &!second;", true, "", "first.value = 3;")
        .replace("%%start\n", "%%start\nstruct copy Pair { u8 value; u8 other; }\n")
        .replace("u8 first = 7;\n    u8 second = 9;",
            "Pair first = { .value = 7; .other = 1; }; Pair second = { .value = 9; .other = 2; };")
        .replace("*!u8 parent = null;", "*!Pair parent = null;")
        .replace("&(*parent)", "&(*parent).value")
        .replace("    seen\n", "    if (first.value == 3 && second.value == 9) { seen } else { 0 }\n");
    check_case(&program, Expected::Valid, Some("WOSY_JOINED_STRUCT_PROJECTION_IR_DIR"));

    let live = program.replace("u8 seen = *child;\n    first.value = 3;",
        "first.value = 3;\n    u8 seen = *child;");
    assert_ne!(live, program);
    check(&live, Expected::LiveJoinedProjectionConflict);
}

#[test]
fn joined_struct_parent_grants_one_exclusive_scalar_field() {
    let program = joined_with_pointer_read(
        "*child = seen + 2; *u8 frozen = &(*child); u8 read = pointer(frozen); *child = seen + 4; \
         u8 changed = *child; u8 first_value = first.value; u8 second_value = second.value;",
        "*value",
    ).replace("%%start\n", "%%start\nstruct copy Pair { u8 value; u8 other; }\n")
        .replace("u8 first = 7;\n    u8 second = 9;",
            "Pair first = { .value = 7; .other = 1; }; Pair second = { .value = 9; .other = 2; };")
        .replace("*!u8 parent = null;", "*!Pair parent = null;")
        .replace("*u8 child = &(*parent);", "*!u8 child = &!(*parent).value;")
        .replace("    seen\n",
            "    if (first.other == 1 && second.other == 2 && read == seen + 2 && changed == seen + 4) { if (choose) { if (first_value == 11 && second_value == 9) { seen } else { 0 } } else { if (first_value == 7 && second_value == 13) { seen } else { 0 } } } else { 0 }\n");
    check_case(&program, Expected::Valid, Some("WOSY_JOINED_MUTABLE_PROJECTION_IR_DIR"));

    let live = program.replace("u8 seen = *child;", "first.value = 3; u8 seen = *child;");
    assert_ne!(live, program);
    check(&live, Expected::LiveMutableProjectionConflict);
    let frozen = program.replace("u8 read = pointer(frozen); *child = seen + 4;",
        "*child = seen + 4; u8 read = pointer(frozen);");
    assert_ne!(frozen, program);
    check(&frozen, Expected::FrozenMutableConflict);
}

#[test]
fn joined_struct_parent_grants_in_range_literal_array_element() {
    let program = joined("parent = &!second;", true, "",
        "*child = seen + 2; u8 changed = *child; u8 left = first.values[1]; u8 right = second.values[1];")
        .replace("%%start\n", "%%start\nstruct Record { u8[2] values; }\n")
        .replace("u8 first = 7;\n    u8 second = 9;",
            "Record first = { .values = [1, 7]; }; Record second = { .values = [2, 9]; };")
        .replace("*!u8 parent = null;", "*!Record parent = null;")
        .replace("*u8 child = &(*parent);", "*!u8 child = &!(*parent).values[1];")
        .replace("    seen\n",
            "    if (first.values[0] == 1 && second.values[0] == 2 && changed == seen + 2) { if (choose) { if (left == 9 && right == 9) { seen } else { 0 } } else { if (left == 7 && right == 11) { seen } else { 0 } } } else { 0 }\n");
    check_case(&program, Expected::Valid, Some("WOSY_JOINED_INDEXED_PROJECTION_IR_DIR"));

    let live = program.replace("u8 seen = *child;", "first.values[1] = 3; u8 seen = *child;");
    assert_ne!(live, program);
    check(&live, Expected::LiveIndexedProjectionConflict);
    let calculated = program.replace("*!u8 child = &!(*parent).values[1];",
        "u64 index = 1; *!u8 child = &!(*parent).values[index];");
    assert_ne!(calculated, program);
    check_case(&calculated, Expected::Valid, Some("WOSY_JOINED_CALCULATED_PROJECTION_IR_DIR"));
    let dynamic = program.replace("*!u8 child = &!(*parent).values[1];",
        "*!u8 child = &!(*parent).values[index];");
    assert_ne!(dynamic, program);
    check(&independent_index_parameter(&dynamic), Expected::DynamicProjection);
    let outside = program.replace("&!(*parent).values[1]", "&!(*parent).values[2]");
    assert_ne!(outside, program);
    check(&outside, Expected::OutOfRangeProjection);

}

#[test]
fn joined_shared_field_permits_sibling_write_only_through_selected_parent() {
    let program = joined("parent = &!second;", true, "",
        "(*parent).other = 4; u8 observed = *child; u8 left = first.other; u8 right = second.other;")
        .replace("%%start\n", "%%start\nstruct copy Pair { u8 value; u8 other; }\n")
        .replace("u8 first = 7;\n    u8 second = 9;",
            "Pair first = { .value = 7; .other = 1; }; Pair second = { .value = 9; .other = 2; };")
        .replace("*!u8 parent = null;", "*!Pair parent = null;")
        .replace("&(*parent)", "&(*parent).value")
        .replace("    seen\n",
            "    if (observed == seen) { if (choose) { if (left == 4 && right == 2) { seen } else { 0 } } else { if (left == 1 && right == 4) { seen } else { 0 } } } else { 0 }\n");
    check_case(&program, Expected::Valid, Some("WOSY_JOINED_PARENT_SIBLING_IR_DIR"));

    let overlap = program.replace("(*parent).other = 4;", "(*parent).value = 4;");
    assert_ne!(overlap, program);
    check(&overlap, Expected::LiveParentProjectionConflict);
    let lexical = program.replace("(*parent).other = 4;", "first.other = 4;");
    assert_ne!(lexical, program);
    check(&lexical, Expected::LiveLexicalSiblingConflict);
}

#[test]
fn joined_exclusive_field_and_selected_parent_write_disjoint_fields() {
    let program = joined("parent = &!second;", true, "",
        "*child = seen + 2; (*parent).other = 4; u8 observed = *child; \
         u8 left = first.other; u8 right = second.other; u8 left_value = first.value; u8 right_value = second.value;")
        .replace("%%start\n", "%%start\nstruct copy Pair { u8 value; u8 other; }\n")
        .replace("u8 first = 7;\n    u8 second = 9;",
            "Pair first = { .value = 7; .other = 1; }; Pair second = { .value = 9; .other = 2; };")
        .replace("*!u8 parent = null;", "*!Pair parent = null;")
        .replace("*u8 child = &(*parent);", "*!u8 child = &!(*parent).value;")
        .replace("    seen\n",
            "    if (observed == seen + 2) { if (choose) { if (left == 4 && right == 2 && left_value == 9 && right_value == 9) { seen } else { 0 } } else { if (left == 1 && right == 4 && left_value == 7 && right_value == 11) { seen } else { 0 } } } else { 0 }\n");
    check_case(&program, Expected::Valid, Some("WOSY_JOINED_PARENT_EXCLUSIVE_SIBLING_IR_DIR"));

    for (target, operand) in [("(*parent).value = 4", "value"), ("first.other = 4", "other")] {
        let live = program.replace("(*parent).other = 4", target);
        assert_ne!(live, program);
        check(&live, Expected::ExactProjectionConflict { target, operand, loan: "&!(*parent).value" });
    }
}

#[test]
fn known_mutable_parent_grants_in_range_literal_array_element() {
    let program = r#"%%start
struct Record { u8[2] values; }
u8(bool) inspect = fn(choose) {
    Record first = { .values = [1, 7]; };
    *!Record parent = &!first;
    *!u8 child = &!(*parent).values[1];
    u8 seen = *child;
    *child = seen + 2;
    u8 observed = *child;
    if (observed == 9 && first.values[0] == 1 && first.values[1] == 9) {
        if (choose) { 7 } else { 9 }
    } else { 0 }
};
if (inspect(true) != 7 || inspect(false) != 9) { core.system_panic(); };
%%end"#;
    check_case(program, Expected::Valid, Some("WOSY_KNOWN_INDEXED_PROJECTION_IR_DIR"));

    let live = program.replace("u8 observed = *child;", "first.values[1] = 3; u8 observed = *child;");
    assert_ne!(live, program);
    check(&live, Expected::LiveIndexedProjectionConflict);

    let absent = program.replace("*!Record parent = &!first;", "*!Record parent = null;");
    assert_ne!(absent, program);
    check(&absent, Expected::KnownAbsentProjection);
}

#[test]
fn selected_parent_writes_disjoint_literal_array_element_while_child_lives() {
    let program = joined("parent = &!second;", true, "",
        "*child = seen + 2; (*parent).values[0] = 4; u8 observed = *child; \
         u8 left = first.values[0]; u8 right = second.values[0];")
        .replace("%%start\n", "%%start\nstruct Record { u8[2] values; }\n")
        .replace("u8 first = 7;\n    u8 second = 9;",
            "Record first = { .values = [1, 7]; }; Record second = { .values = [2, 9]; };")
        .replace("*!u8 parent = null;", "*!Record parent = null;")
        .replace("*u8 child = &(*parent);", "*!u8 child = &!(*parent).values[1];")
        .replace("    seen\n",
            "    if (observed == seen + 2) { if (choose) { if (left == 4 && right == 2) { seen } else { 0 } } else { if (left == 1 && right == 4) { seen } else { 0 } } } else { 0 }\n");
    check_case(&program, Expected::Valid, Some("WOSY_JOINED_PARENT_DISJOINT_INDEX_IR_DIR"));

    let calculated = program.replace("(*parent).values[0] = 4",
        "u64 slot = 1 - 1; (*parent).values[slot] = 4");
    assert_ne!(calculated, program);
    check_case(&calculated, Expected::Valid, Some("WOSY_JOINED_CALCULATED_STORE_IR_DIR"));

    for (replacement, target, operand) in [
        ("(*parent).values[1] = 4", "(*parent).values[1] = 4", "values"),
        ("first.values[0] = 4", "first.values[0] = 4", "values"),
        ("(*parent).values[index] = 4", "(*parent).values[index] = 4", "index"),
    ] {
        let live = program.replace("(*parent).values[0] = 4", replacement);
        assert_ne!(live, program);
        let input = if operand == "index" { independent_index_parameter(&live) } else { live };
        check(&input, Expected::ExactProjectionConflict { target, operand, loan: "&!(*parent).values[1]" });
    }
}

#[test]
fn child_blocks_selected_owner_write_until_its_last_use() {
    check(&joined("parent = &!second;", true, "first = 3;", ""), Expected::LiveConflict);
}


#[test]
fn joined_child_never_outlives_a_branch_local_owner() {
    check(&joined("second; u8 branch_local = 9; parent = &!branch_local;", true, "", ""), Expected::Declined);
}

#[test]
fn joined_shared_child_does_not_widen_same_root_rebound_parents() {
    check(&joined("second; parent = &!first;", true, "", ""), Expected::NullParent);
}

#[test]
fn joined_child_survives_consecutive_unrelated_scalar_stores() {
    let program = joined("parent = &!second;", true, "unrelated = 4; unrelated = 5;", "first = 3; unrelated;");
    let program = program.replace("u8 first = 7;", "u8 first = 7; u8 unrelated = 0;");
    check(&program, Expected::Valid);
}

#[test]
fn joined_child_still_blocks_selected_owner_after_an_unrelated_store() {
    let program = joined("parent = &!second;", true, "unrelated = 4; first = 3;", "unrelated;");
    let program = program.replace("u8 first = 7;", "u8 first = 7; u8 unrelated = 0;");
    check(&program, Expected::LiveConflict);
}

#[test]
fn joined_child_reads_both_use_the_selected_owner() {
    let program = joined("parent = &!second;", true, "", "u8 again = *child; first = 3;");
    let program = program.replace("    seen\n", "    if (again == seen) { seen } else { 0 }\n");
    check(&program, Expected::Valid);
}

#[test]
fn joined_child_first_observed_in_nested_arms_stays_live_until_used() {
    let program = joined_with_pointer_read("first = 3;", "*value")
        .replace("u8 seen = *child;",
            "u8 seen = if (choose) { pointer(child) } else { *child };")
        .replace("    seen\n", "    if (first == 3) { seen } else { 0 }\n");
    check_case(&program, Expected::Valid, Some("WOSY_JOINED_FIRST_BRANCH_READ_IR_DIR"));

    let live = program.replace("u8 seen = if (choose) { pointer(child) } else { *child };\n    first = 3;",
        "first = 3;\n    u8 seen = if (choose) { pointer(child) } else { *child };");
    assert_ne!(live, program);
    check(&live, Expected::LiveConflict);
}

#[test]
fn joined_child_observations_in_nested_arms_end_before_owner_reuse() {
    let program = joined_with_pointer_read(
        "u8 observed = if (choose) { pointer(child) } else { *child }; first = 3;",
        "*value",
    ).replace("    seen\n", "    if (observed == seen && first == 3) { observed } else { 0 }\n");
    check_case(&program, Expected::Valid, Some("WOSY_JOINED_BRANCH_READ_IR_DIR"));

    let live = program.replace(
        "if (choose) { pointer(child) } else { *child }; first = 3;",
        "if (choose) { first = 3; pointer(child) } else { *child };",
    );
    assert_ne!(live, program);
    check(&live, Expected::LiveConflict);
}

#[test]
fn joined_child_stays_live_between_typed_reads() {
    let program = joined("parent = &!second;", true, "", "first = 3; u8 again = *child; again;");
    check(&program, Expected::LiveConflict);
}

#[test]
fn joined_child_alias_keeps_its_selected_predecessor_until_last_use() {
    let program = joined("parent = &!second;", true, "",
        "*u8 alias = child; u8 again = *alias; first = 3;");
    let program = program.replace("    seen\n", "    if (again == seen) { again } else { 0 }\n");
    check_case(&program, Expected::Valid, Some("WOSY_REBORROW_ALIAS_IR_DIR"));

    let live = program.replace("u8 again = *alias; first = 3;", "first = 3; u8 again = *alias;");
    assert_ne!(live, program);
    check(&live, Expected::LiveConflict);
}

#[test]
fn joined_child_alias_retains_its_origin_through_a_certified_reader() {
    let program = joined_with_pointer_read(
        "*u8 alias = child; *u8 copied = alias; u8 again = pointer(copied); first = 3;", "*value",
    );
    let program = program.replace("    seen\n", "    if (again == seen) { again } else { 0 }\n");
    check_case(&program, Expected::Valid, Some("WOSY_REBORROW_ALIAS_CALL_IR_DIR"));
    let live = program.replace("u8 again = pointer(copied); first = 3;", "first = 3; u8 again = pointer(copied);");
    assert_ne!(live, program);
    check(&live, Expected::LiveConflict);
}

#[test]
fn joined_child_alias_chain_retains_its_exact_authority() {
    for (size, expected) in [(8, Expected::Valid), (9, Expected::Valid), (18, Expected::Valid)] {
        let mut body = String::new();
        let mut from = "child".to_owned();
        for i in 0..size {
            let name = format!("alias_{i}");
            body.push_str(&format!("*u8 {name} = {from}; "));
            from = name;
        }
        body.push_str(&format!("u8 again = *{from}; first = 3;"));
        let program = joined("parent = &!second;", true, "", &body)
            .replace("    seen\n", "    if (again == seen) { again } else { 0 }\n");
        check(&program, expected);
    }
}

#[test]
fn joined_child_alias_does_not_authorize_rebinding() {
    let program = joined("parent = &!second;", true, "",
        "*u8 alias = child; alias = null; u8 again = *alias; again;");
    check(&program, Expected::Declined);
}

#[test]
fn joined_shared_descendant_uses_the_selected_parent_until_its_last_read() {
    let program = joined("parent = &!second;", true, "",
        "*u8 nested = &(*child); u8 again = *nested; first = 3;")
        .replace("    seen\n", "    if (again == seen) { again } else { 0 }\n");
    check_case(&program, Expected::Valid, Some("WOSY_REBORROW_DESCENDANT_IR_DIR"));
    let live = program.replace("u8 again = *nested; first = 3;", "first = 3; u8 again = *nested;");
    assert_ne!(live, program);
    check(&live, Expected::LiveDescendantConflict);
    let alias = program.replace("*u8 nested = &(*child);", "*u8 alias = child; *u8 nested = &(*alias);");
    assert_ne!(alias, program);
    check(&alias, Expected::Valid);
    let third = program.replace("u8 again = *nested;", "*u8 third = &(*nested); u8 again = *third;");
    assert_ne!(third, program);
    check(&third, Expected::Valid);
}

#[test]
fn joined_loan_family_preserves_sibling_and_nested_alias_authority() {
    let program = joined_with_pointer_read(
        "*u8 left = &(*child); *u8 right = &(*child); *u8 deep = &(*left); *u8 alias = deep; \
         u8 sibling = *right; u8 again = pointer(alias); first = 3;", "*value",
    ).replace("    seen\n", "    if (again == seen && sibling == seen) { again } else { 0 }\n");
    check_case(&program, Expected::Valid, Some("WOSY_REBORROW_FAMILY_IR_DIR"));
    let live = program.replace("u8 again = pointer(alias); first = 3;", "first = 3; u8 again = pointer(alias);");
    assert_ne!(live, program);
    check(&live, Expected::LiveFamilyConflict);
}

#[test]
fn joined_descendant_family_follows_all_issuances() {
    for (size, expected) in [(4, Expected::Valid), (5, Expected::Valid), (12, Expected::Valid)] {
        let mut body = String::new();
        let mut from = "child".to_owned();
        for i in 0..size {
            let name = format!("borrow_{i}");
            body.push_str(&format!("*u8 {name} = &(*{from}); "));
            from = name;
        }
        body.push_str(&format!("u8 again = *{from}; first = 3;"));
        let program = joined("parent = &!second;", true, "", &body)
            .replace("    seen\n", "    if (again == seen) { again } else { 0 }\n");
        check(&program, expected);
    }
}

#[test]
fn joined_mutable_child_updates_only_its_selected_lexical_owner() {
    let program = joined("parent = &!second;", true, "",
        "*child = seen + 2; u8 changed = *child; u8 left = first; u8 right = second; first = 3;")
        .replace("*u8 child = &(*parent);", "*!u8 child = &!(*parent);")
        .replace("    seen\n", "    if (choose) { if (changed == 9 && left == 9 && right == 9) { seen } else { 0 } } else { if (changed == 11 && left == 7 && right == 11) { seen } else { 0 } }\n");
    assert!(program.contains("*!u8 child = &!(*parent);"));
    check_case(&program, Expected::Valid, Some("WOSY_JOINED_MUTABLE_IR_DIR"));
    let live = program.replace("u8 changed = *child; u8 left = first; u8 right = second; first = 3;",
        "first = 3; u8 changed = *child; u8 left = first; u8 right = second;");
    assert_ne!(live, program);
    check(&live, Expected::LiveMutableConflict);

}

#[test]
fn joined_exclusive_descendant_transfers_scalar_write_until_last_use() {
    let program = joined("parent = &!second;", true, "",
        "*!u8 nested = &!(*child); *nested = seen + 2; u8 during = *nested; *child = seen + 4; \
         u8 changed = *child; u8 left = first; u8 right = second;")
        .replace("*u8 child = &(*parent);", "*!u8 child = &!(*parent);")
        .replace("    seen\n", "    if (choose) { if (during == 9 && changed == 11 && left == 11 && right == 9) { seen } else { 0 } } else { if (during == 11 && changed == 13 && left == 7 && right == 13) { seen } else { 0 } }\n");
    check_case(&program, Expected::Valid, Some("WOSY_JOINED_EXCLUSIVE_IR_DIR"));

    let live = program.replace("u8 during = *nested; *child = seen + 4;",
        "*child = seen + 4; u8 during = *nested;");
    assert_ne!(live, program);
    check(&live, Expected::LiveExclusiveConflict);

    let second = program.replace("*child = seen + 4; u8 changed = *child;",
        "*!u8 again = &!(*child); *again = seen + 4; u8 changed = *again;");
    assert_ne!(second, program);
    check(&second, Expected::Valid);

    let overlapping = second.replace("u8 during = *nested; *!u8 again = &!(*child);",
        "*!u8 again = &!(*child); u8 during = *nested;");
    assert_ne!(overlapping, second);
    check(&overlapping, Expected::Declined);
}

fn joined_exclusive_write_program() -> String {
    joined_with_pointer_read(
        "*u8 frozen = &(*child); u8 during = pointer(frozen); *!u8 nested = &!(*child); \
         u8 value = seen + 2; change(value, nested); u8 via_call = *child; \
         *child = seen + 4; u8 changed = *child; u8 left = first; u8 right = second;",
        "*value",
    )
        .replace("*u8 child = &(*parent);", "*!u8 child = &!(*parent);")
        .replace("    seen\n", "    if (during != seen || via_call != seen + 2) { 0 } else { if (choose) { if (changed == 11 && left == 11 && right == 9) { seen } else { 0 } } else { if (changed == 13 && left == 7 && right == 13) { seen } else { 0 } } }\n")
}

#[test]
fn joined_exclusive_descendant_can_transfer_one_checked_scalar_write_to_local_callee() {
    let program = joined_exclusive_write_program()
        .replace("%%start\n", "%%start\nunit(u8, *!u8) change = fn(value, target) { *target = value; };\n");
    assert!(program.contains("change(value, nested)"));
    check_case(&program, Expected::Valid, Some("WOSY_JOINED_EXCLUSIVE_CALLEE_IR_DIR"));
}

#[test]
fn joined_exclusive_descendant_only_accepts_exact_imported_scalar_writer() {
    let source = |path: &str| SourceIdentity::new("project".into(), "package".into(), path.into(), "r1".into());
    let app = source("src/main.w");
    let writer = source("src/writer.w");
    let decoy = source("src/decoy.w");
    let program = joined_exclusive_write_program()
        .replace("%%start\n", "%%start\nwriter = namespace package \"src/writer.w\";\n")
        .replace("change(value, nested)", "writer.change(value, nested)");
    assert!(program.contains("writer.change(value, nested)"));
    let exact = "%%start\nunit(u8, *!u8) change = fn(value, target) { *target = value; };\n%%end";
    // Same call signature and same single legal store, but this body is not
    // the exact prepared assignment shape. A decoy certificate does not help.
    let unsupported = exact.replace("*target = value;", "u8 copied = value; *target = copied;");
    let declarations = |source: &SourceIdentity, text: &str| {
        let parsed = parse_source(source.clone(), text.to_owned(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        derive_scalar_declarations_from_cst(parsed.result.canonical_cst())
    };
    for (target, target_layout) in [("native64", ScalarTargetLayout::NATIVE64), ("wasm32", ScalarTargetLayout::WASM32)] {
        let prepare = |body: &str| {
            let root = declarations(&app, &program);
            let namespace = root.namespaces().next().unwrap();
            let bindings = vec![ScalarNamespaceBinding { binding: namespace.binding.clone(),
                target: writer.clone(), span: namespace.span }];
            prepare_scalar_project(vec![(root, bindings),
                (declarations(&writer, body), vec![]), (declarations(&decoy, exact), vec![])],
                vec![app.clone(), writer.clone(), decoy.clone()], ScalarPreparationInputs { target_layout }).unwrap()
        };
        let prepared = prepare(exact);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).expect("imported joined write LLVM").to_text();
        let writer_prefix = "wosy_fn__7061636b616765__7372632f7772697465722e77__7231__";
        let decoy_prefix = "wosy_fn__7061636b616765__7372632f6465636f792e77__7231__";
        let calls = |prefix: &str| ir.lines().filter(|line| line.trim_start().starts_with("call void @")
            && line.contains(prefix) && line.contains("6368616e6765(")).count();
        assert_eq!(calls(writer_prefix), 1, "{target}: {ir}");
        assert_eq!(calls(decoy_prefix), 0, "{target}: {ir}");
        if let Some(out) = std::env::var_os("WOSY_JOINED_IMPORTED_WRITE_IR_DIR") {
            let path = std::path::PathBuf::from(out).join(format!("{target}-project.ll"));
            std::fs::write(path, ir).unwrap();
        }
        let prepared = prepare(&unsupported);
        let build = analyze_scalar_build(&prepared);
        let reborrow = program.find("&!(*parent)").unwrap() as u32;
        assert!(build.diagnostics().iter().any(|d| d.code == "B0003" && d.labels.first()
            .is_some_and(|label| label.span.range.start == reborrow)), "{target}: {:?}", build.diagnostics());
    }
}

#[test]
fn joined_mutable_child_writes_in_separate_arms_after_edge_local_freeze() {
    let program = joined_with_pointer_read(
        "u8 observed = if (choose) { *u8 frozen = &(*child); u8 read = pointer(frozen); *child = seen + 4; read } \
         else { *child = seen + 2; seen }; u8 changed = *child; u8 left = first; u8 right = second;",
        "*value",
    ).replace("*u8 child = &(*parent);", "*!u8 child = &!(*parent);")
        .replace("    seen\n", "    if (choose) { if (observed == 7 && changed == 11 && left == 11 && right == 9) { seen } else { 0 } } else { if (observed == 9 && changed == 11 && left == 7 && right == 11) { seen } else { 0 } }\n");
    check_case(&program, Expected::Valid, Some("WOSY_JOINED_BRANCH_WRITE_IR_DIR"));

    let live = program.replace(
        "u8 read = pointer(frozen); *child = seen + 4;",
        "*child = seen + 4; u8 read = pointer(frozen);",
    );
    assert_ne!(live, program);
    check(&live, Expected::FrozenMutableConflict);
}

#[test]
fn joined_mutable_child_releases_branch_local_freeze_before_merge() {
    let program = joined_with_pointer_read(
        "u8 observed = if (choose) { *u8 frozen = &(*child); pointer(frozen) } else { *child }; \
         *child = seen + 4; u8 changed = *child; u8 left = first; u8 right = second;",
        "*value",
    ).replace("*u8 child = &(*parent);", "*!u8 child = &!(*parent);")
        .replace("    seen\n", "    if (choose) { if (observed == 7 && changed == 11 && left == 11 && right == 9) { seen } else { 0 } } else { if (observed == 9 && changed == 13 && left == 7 && right == 13) { seen } else { 0 } }\n");
    check_case(&program, Expected::Valid, Some("WOSY_JOINED_BRANCH_FREEZE_IR_DIR"));

    let live = program.replace(
        "*u8 frozen = &(*child); pointer(frozen)",
        "*u8 frozen = &(*child); first = 3; pointer(frozen)",
    );
    assert_ne!(live, program);
    check(&live, Expected::LiveDescendantConflict);
}

#[test]
fn joined_mutable_child_resumes_writes_after_shared_descendant_last_use() {
    let program = joined_with_pointer_read(
        "*child = seen + 2; *u8 frozen = &(*child); *u8 alias = frozen; u8 observed = pointer(alias); \
         *child = seen + 4; u8 changed = *child; u8 left = first; u8 right = second;", "*value",
    ).replace("*u8 child = &(*parent);", "*!u8 child = &!(*parent);")
        .replace("    seen\n", "    if (choose) { if (observed == 9 && changed == 11 && left == 11 && right == 9) { seen } else { 0 } } else { if (observed == 11 && changed == 13 && left == 7 && right == 13) { seen } else { 0 } }\n");
    check_case(&program, Expected::Valid, Some("WOSY_JOINED_FREEZE_IR_DIR"));
    let live = program.replace("u8 observed = pointer(alias); *child = seen + 4;",
        "*child = seen + 4; u8 observed = pointer(alias);");
    assert_ne!(live, program);
    check(&live, Expected::FrozenMutableConflict);
}

fn joined_with_scalar_call(after_read: &str) -> String {
    let program = joined("parent = &!second;", true, "", after_read);
    program.replace("%%start\n", "%%start\nu8(u8) scalar = fn(value) { value };\n")
}

#[test]
fn joined_child_survives_a_direct_scalar_call() {
    let program = joined_with_scalar_call("u8 through_call = scalar(seen); u8 again = *child; first = 3;");
    let program = program.replace("    seen\n", "    if (again == through_call) { seen } else { 0 }\n");
    check_case(&program, Expected::Valid, Some("WOSY_REBORROW_TEST_IR_DIR"));
}

#[test]
fn joined_child_remains_live_after_a_direct_scalar_call() {
    let program = joined_with_scalar_call("u8 through_call = scalar(seen); first = 3; u8 again = *child; through_call; again;");
    check(&program, Expected::LiveConflict);
}

fn joined_with_pointer_read(after_read: &str, behavior: &str) -> String {
    let program = joined("parent = &!second;", true, "", after_read);
    program.replace("%%start\n", &format!("%%start\nu8(*u8) pointer = fn(value) {{ {behavior} }};\n"))
}

#[test]
fn joined_child_is_read_by_exact_callee_with_scalar_prefix_argument() {
    let program = joined_with_pointer_read(
        "u8 bias = 2; u8 observed = pointer(bias, child); first = 3;", "*value",
    ).replace("u8(*u8) pointer = fn(value) { *value };",
        "u8(u8, *u8) pointer = fn(bias, value) { bias + *value };")
        .replace("    seen\n", "    if (observed == seen + bias && first == 3) { seen } else { 0 }\n");
    check_case(&program, Expected::Valid, Some("WOSY_JOINED_SCALAR_PREFIX_IR_DIR"));

    let live = program.replace("u8 observed = pointer(bias, child); first = 3;",
        "first = 3; u8 observed = pointer(bias, child);");
    assert_ne!(live, program);
    check(&live, Expected::LiveConflict);

    let uncertified = program.replace("bias + *value", "bias + *value + *value");
    assert_ne!(uncertified, program);
    check(&uncertified, Expected::NullParent);
}

#[test]
fn joined_child_returned_by_exact_identity_keeps_loan_live() {
    let program = joined("parent = &!second;", true, "",
        "*u8 echoed = identity(child); u8 observed = *echoed; first = 3;")
        .replace("%%start\n", "%%start\n*u8(*u8) identity = fn(value) { value };\n")
        .replace("    seen\n", "    if (observed == seen && first == 3) { observed } else { 0 }\n");
    check_case(&program, Expected::Valid, Some("WOSY_JOINED_RETURNED_ALIAS_IR_DIR"));

    let live = program.replace("u8 observed = *echoed; first = 3;",
        "first = 3; u8 observed = *echoed;");
    assert_ne!(live, program);
    check(&live, Expected::LiveConflict);

    let rebound = program.replace("u8 observed = *echoed;", "echoed = &second; u8 observed = *echoed;");
    assert_ne!(rebound, program);
    check(&rebound, Expected::NullParent);
}

#[test]
fn joined_child_returned_through_grounded_alias_chain_remains_exact() {
    let program = joined("parent = &!second;", true, "",
        "*u8 echoed = identity(child); u8 observed = *echoed; first = 3;")
        .replace("%%start\n", "%%start\n*u8(*u8) identity = fn(value) { middle(value) };\n\
            *u8(*u8) middle = fn(value) { terminal(value) };\n\
            *u8(*u8) terminal = fn(value) { value };\n")
        .replace("    seen\n", "    if (observed == seen && first == 3) { observed } else { 0 }\n");
    check_case(&program, Expected::Valid, Some("WOSY_JOINED_RETURNED_CHAIN_IR_DIR"));

    let live = program.replace("u8 observed = *echoed; first = 3;",
        "first = 3; u8 observed = *echoed;");
    assert_ne!(live, program);
    check(&live, Expected::LiveConflict);

    let cycle = program.replace("{ value };", "{ identity(value) };");
    assert_ne!(cycle, program);
    check(&cycle, Expected::NullParent);
}

#[test]
fn joined_child_crosses_grounded_forward_reader_chain() {
    let program = joined_with_pointer_read("u8 observed = pointer(child); first = 3;", "*value")
        .replace("u8(*u8) pointer = fn(value) { *value };",
            "u8(*u8) pointer = fn(value) { middle(value) };\n\
             u8(*u8) middle = fn(value) { terminal(value) };\n\
             u8(*u8) terminal = fn(value) { *value };")
        .replace("    seen\n", "    if (observed == seen && first == 3) { observed } else { 0 }\n");
    check_case(&program, Expected::Valid, Some("WOSY_JOINED_FORWARD_READER_IR_DIR"));

    let live = program.replace("u8 observed = pointer(child); first = 3;",
        "first = 3; u8 observed = pointer(child);");
    assert_ne!(live, program);
    check(&live, Expected::LiveConflict);

    let composed = program.replace("{ *value };", "{ *value + *value };")
        .replace("observed == seen && first", "observed == seen + seen && first");
    assert_ne!(composed, program);
    check(&composed, Expected::Valid);

    let ungrounded = program.replace("{ *value };", "{ u8 local = *value; if (local == 0) { core.system_panic(); }; local };");
    assert_ne!(ungrounded, program);
    check(&ungrounded, Expected::NullParent);

    let cycle = program.replace("{ *value };", "{ pointer(value) };");
    assert_ne!(cycle, program);
    check(&cycle, Expected::NullParent);
}

#[test]
fn joined_child_is_read_by_pure_conditional_callee() {
    let body = "if (*value == 7) { *value + 1 } else { *value + 2 }";
    let program = joined_with_pointer_read("u8 observed = pointer(child); first = 3;", body)
        .replace("    seen\n", "    if (first == 3) { if (choose) { if (observed == 8) { seen } else { 0 } } else { if (observed == 11) { seen } else { 0 } } } else { 0 }\n");
    check_case(&program, Expected::Valid, Some("WOSY_JOINED_CONDITIONAL_READER_IR_DIR"));

    let live = program.replace("u8 observed = pointer(child); first = 3;",
        "first = 3; u8 observed = pointer(child);");
    assert_ne!(live, program);
    check(&live, Expected::LiveConflict);
    let opaque = program.replace("{ *value + 2 }", "{ u8 local = *value; if (local == 0) { core.system_panic(); }; local + 2 }");
    assert_ne!(opaque, program);
    check(&opaque, Expected::NullParent);
    // The larger expression preserves the value and all typed read effects.
    let pair = "(0 + 0)";
    let four = format!("({pair} + {pair})");
    let eight = format!("({four} + {four})");
    let above_cap = program.replace("*value + 2", &format!("(*value + 2) + ({eight} + {eight})"));
    assert_ne!(above_cap, program);
    check(&above_cap, Expected::Valid);
}

#[test]
fn selected_loan_reader_uses_exact_independent_boolean_formal() {
    let program = joined_with_pointer_read(
        "u8 low = pointer(true, child); u8 high = pointer(false, child); first = 3;", "*value",
    ).replace("u8(*u8) pointer = fn(value) { *value };",
        "u8(bool, *u8) pointer = fn(use_low, value) { if (use_low) { *value + 1 } else { *value + 2 } };")
        .replace("    seen\n",
            "    if (first == 3 && low == seen + 1 && high == seen + 2) { seen } else { 0 }\n");
    check_case(&program, Expected::Valid, Some("WOSY_JOINED_CONDITIONAL_BOOL_IR_DIR"));

    let live = program.replace("u8 high = pointer(false, child); first = 3;",
        "first = 3; u8 high = pointer(false, child);");
    assert_ne!(live, program);
    check(&live, Expected::LiveConflict);
    let uncertified = program.replace("{ *value + 2 }", "{ u8 local = *value; if (local == 0) { core.system_panic(); }; local + 2 }");
    assert_ne!(uncertified, program);
    check(&uncertified, Expected::NullParent);
}

#[test]
fn joined_child_is_read_by_checked_callee_before_selected_owner_is_reusable() {
    let program = joined_with_pointer_read(
        "u8 through_call = pointer(child); first = 3;", "*value",
    );
    let program = program.replace("    seen\n", "    if (through_call == seen) { through_call } else { 0 }\n");
    check_case(&program, Expected::Valid, Some("WOSY_REBORROW_CALL_TEST_IR_DIR"));
}

#[test]
fn joined_child_stays_live_until_checked_callee_reads_it() {
    let program = joined_with_pointer_read(
        "first = 3; u8 through_call = pointer(child); through_call;", "*value",
    );
    check(&program, Expected::LiveConflict);
}

#[test]
fn joined_child_is_read_by_checked_scalar_arithmetic_before_owner_reuse() {
    for behavior in ["*value + 1", "1 + *value"] {
        let program = joined_with_pointer_read(
            "u8 through_call = pointer(child); first = 3;", behavior,
        );
        let program = program.replace(
            "    seen\n",
            "    if (through_call == seen + 1) { seen } else { 0 }\n",
        );
        check(&program, Expected::Valid);
    }
}

#[test]
fn joined_child_stays_live_until_checked_scalar_arithmetic_reads_it() {
    let program = joined_with_pointer_read(
        "first = 3; u8 through_call = pointer(child); through_call;", "*value + 1",
    );
    check(&program, Expected::LiveConflict);
}

#[test]
fn joined_child_is_read_more_than_once_by_one_exact_scalar_reader() {
    for behavior in ["*value + *value", "1 + (*value + *value) - 1"] {
        let program = joined_with_pointer_read(
            "u8 through_call = pointer(child); first = 3;", behavior,
        );
        let program = program.replace(
            "    seen\n",
            "    if (through_call == seen + seen) { seen } else { 0 }\n",
        );
        check(&program, Expected::Valid);

        let conflict = joined_with_pointer_read(
            "first = 3; u8 through_call = pointer(child); through_call;", behavior,
        );
        check(&conflict, Expected::LiveConflict);
    }
}

#[test]
fn joined_child_declines_a_callee_without_a_prepared_read_effect() {
    let program = joined_with_pointer_read(
        "u8 through_call = pointer(child); through_call;", "read_alt(value) + read_alt(value)",
    ).replace("%%start", "%%start\nu8(*u8) read_alt = fn(value) { *value };");
    check(&program, Expected::NullParent);
}

#[test]
fn returned_joined_alias_cannot_escape_its_lexical_owners() {
    let program = r#"%%start
*u8(*u8) identity = fn(value) { value };
*u8(bool) escape = fn(choose) {
    u8 first = 7;
    u8 second = 9;
    *!u8 parent = null;
    if (choose) { parent = &!first; } else { parent = &!second; };
    *u8 child = &(*parent);
    *u8 echoed = identity(child);
    echoed
};
%%end"#;
    check(program, Expected::NullParent);
    let wrapper = program.replace("*u8(*u8) identity = fn(value) { value };",
        "*u8(*u8) identity = fn(value) { terminal(value) };\n*u8(*u8) terminal = fn(value) { value };");
    assert_ne!(wrapper, program);
    check(&wrapper, Expected::NullParent);
}

#[test]
fn joined_child_uses_only_the_certified_imported_reader() {
    let app = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    let imported = SourceIdentity::new("project".into(), "package".into(), "src/reader.w".into(), "r1".into());
    let decoy = SourceIdentity::new("project".into(), "package".into(), "src/decoy.w".into(), "r1".into());
    let certified = "%%start\nu8(*u8) read = fn(view) { *view };\n%%end";
    let uncertified = certified.replace("{ *view }", "{ u8 observed = *view; if (observed == 0) { core.system_panic(); }; observed }");
    let program = joined("parent = &!second;", true, "",
        "u8 observed = reader.read(child); first = 3;")
        .replace("%%start", "%%start\nreader = namespace package \"src/reader.w\";")
        .replace("    seen\n", "    if (observed == seen && first == 3) { observed } else { 0 }\n");
    let live = program.replace("u8 observed = reader.read(child); first = 3;",
        "first = 3; u8 observed = reader.read(child);");
    assert_ne!(live, program);
    let declarations = |source: &SourceIdentity, text: &str| {
        let parsed = parse_source(source.clone(), text.to_owned(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        derive_scalar_declarations_from_cst(parsed.result.canonical_cst())
    };
    for (target, target_layout) in [("native64", ScalarTargetLayout::NATIVE64), ("wasm32", ScalarTargetLayout::WASM32)] {
        let prepare = |main: &str, reader: &str| {
            let root = declarations(&app, main);
            let namespace = root.namespaces().next().unwrap();
            let bindings = vec![ScalarNamespaceBinding { binding: namespace.binding.clone(),
                target: imported.clone(), span: namespace.span }];
            prepare_scalar_project(vec![(root, bindings),
                (declarations(&imported, reader), vec![]), (declarations(&decoy, certified), vec![])],
                vec![app.clone(), imported.clone(), decoy.clone()], ScalarPreparationInputs { target_layout }).unwrap()
        };
        let prepared = prepare(&program, certified);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).expect("imported joined read LLVM").to_text();
        if let Some(out) = std::env::var_os("WOSY_JOINED_IMPORTED_READ_IR_DIR") {
            let path = std::path::PathBuf::from(out).join(format!("{target}-project.ll"));
            std::fs::write(path, ir).unwrap();
        }
        let prepared = prepare(&program, &uncertified);
        let build = analyze_scalar_build(&prepared);
        let reborrow = program.find("&(*parent)").unwrap() as u32;
        assert!(build.diagnostics().iter().any(|d| d.code == "B0003" && d.labels.first()
            .is_some_and(|label| label.span.range.start == reborrow)), "{target}: {:?}", build.diagnostics());

        let prepared = prepare(&live, certified);
        let build = analyze_scalar_build(&prepared);
        let write = live.find("first = 3").unwrap() as u32;
        assert!(build.diagnostics().iter().any(|d| d.code == "B0003"
            && d.labels.first().is_some_and(|label| label.span.range.start == write)
            && d.labels.iter().skip(1).any(|label| label.span.range.start == reborrow)),
            "{target}: {:?}", build.diagnostics());
    }
}

#[test]
fn joined_reader_wrapper_is_grounded_across_exact_module_declarations() {
    let source = |path: &str| SourceIdentity::new("project".into(), "package".into(), path.into(), "r1".into());
    let app = source("src/main.w");
    let relay = source("src/relay.w");
    let terminal = source("src/terminal.w");
    let decoy = source("src/decoy.w");
    let certified = "%%start\nu8(*u8) read = fn(view) { *view };\n%%end";
    let uncertified = certified.replace("{ *view }", "{ u8 local = *view; if (local == 0) { core.system_panic(); }; local }");
    let wrapper = "%%start\nend_reader = namespace package \"src/terminal.w\";\n\
        u8(*u8) read = fn(view) { end_reader.read(view) };\n%%end";
    let program = joined("parent = &!second;", true, "",
        "u8 observed = relay.read(child); first = 3;")
        .replace("%%start", "%%start\nrelay = namespace package \"src/relay.w\";")
        .replace("    seen\n", "    if (observed == seen && first == 3) { observed } else { 0 }\n");
    let declarations = |source: &SourceIdentity, text: &str| {
        let parsed = parse_source(source.clone(), text.to_owned(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        derive_scalar_declarations_from_cst(parsed.result.canonical_cst())
    };
    for (target, target_layout) in [("native64", ScalarTargetLayout::NATIVE64), ("wasm32", ScalarTargetLayout::WASM32)] {
        let prepare = |terminal_body: &str| {
            let root = declarations(&app, &program);
            let relay_module = declarations(&relay, wrapper);
            let ns = root.namespaces().next().unwrap();
            let root_bindings = vec![ScalarNamespaceBinding {
                binding: ns.binding.clone(), target: relay.clone(), span: ns.span,
            }];
            let ns = relay_module.namespaces().next().unwrap();
            let relay_bindings = vec![ScalarNamespaceBinding {
                binding: ns.binding.clone(), target: terminal.clone(), span: ns.span,
            }];
            prepare_scalar_project(vec![(root, root_bindings), (relay_module, relay_bindings),
                (declarations(&terminal, terminal_body), vec![]), (declarations(&decoy, certified), vec![])],
                vec![app.clone(), relay.clone(), terminal.clone(), decoy.clone()],
                ScalarPreparationInputs { target_layout }).unwrap()
        };
        let prepared = prepare(certified);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).expect("cross-module joined reader LLVM").to_text();
        if let Some(out) = std::env::var_os("WOSY_JOINED_MODULE_WRAPPER_IR_DIR") {
            std::fs::write(std::path::PathBuf::from(out).join(format!("{target}-project.ll")), ir).unwrap();
        }
        let prepared = prepare(&uncertified);
        let build = analyze_scalar_build(&prepared);
        let reborrow = program.find("&(*parent)").unwrap() as u32;
        assert!(build.diagnostics().iter().any(|d| d.code == "B0003"
            && d.message == "missing required dereference origin" && d.labels.first()
                .is_some_and(|label| label.span.range.start == reborrow)), "{target}: {:?}", build.diagnostics());
    }
}

#[test]
fn joined_nested_record_grants_disjoint_fixed_array_elements() {
    let program = r#"%%start
struct copy Coordinates { i32[2] values; }
struct copy Panel { Coordinates position; i32 kind; }
struct Record { Panel panel; i32 tag; }
i32(bool) inspect = fn(choose) {
    Coordinates first_point = { .values = [7, 1]; };
    Panel first_panel = { .position = first_point; .kind = 10; };
    Record first = { .panel = first_panel; .tag = 3; };
    Coordinates second_point = { .values = [9, 2]; };
    Panel second_panel = { .position = second_point; .kind = 11; };
    Record second = { .panel = second_panel; .tag = 4; };
    *!Record parent = null;
    if (choose) { parent = &!first; } else { parent = &!second; };
    *!Panel selected_panel = &!(*parent).panel;
    *!Coordinates group = &!(*selected_panel).position;
    *!i32 child_left = &!(*group).values[0];
    *!i32 right = &!(*group).values[1];
    *child_left = 15;
    i32 seen = *child_left + *right;
    *right = 8;
    seen = seen + *right;
    seen = seen + 1000 * first.panel.position.values[0] + 100 * first.panel.position.values[1] +
        10 * second.panel.position.values[0] + second.panel.position.values[1];
    seen
};
if (inspect(true) != 15916 || inspect(false) != 7283) { core.system_panic(); };
%%end"#;
    check_case(program, Expected::Valid, Some("WOSY_JOINED_NESTED_INDEX_IR_DIR"));
    let overlap = program.replace("&!(*group).values[1]", "&!(*group).values[0]");
    assert_ne!(overlap, program);
    check(&overlap, Expected::LiveSiblingIndexConflict);
}

#[test]
fn joined_independent_families_keep_their_live_selected_owners() {
    let program = r#"%%start
i32(bool) inspect = fn(choose) {
    i32 first_left = 7;
    i32 first_right = 9;
    i32 second_left = 11;
    i32 second_right = 13;
    *!i32 first = null;
    *!i32 second = null;
    if (choose) { first = &!first_left; } else { first = &!first_right; };
    if (choose) { second = &!second_right; } else { second = &!second_left; };
    *i32 child = &(*first);
    *i32 distinct = &(*second);
    i32 seen = *child + 10 * *distinct;
    first_left = 17;
    second_left = 19;
    seen
};
if (inspect(true) != 137 || inspect(false) != 119) { core.system_panic(); };
%%end"#;
    check_case(program, Expected::Valid, Some("WOSY_JOINED_INDEPENDENT_IR_DIR"));
    let overlap = program.replace("    i32 seen = *child + 10 * *distinct;
    first_left = 17;",
        "    first_left = 17;
    i32 seen = *child + 10 * *distinct;");
    assert_ne!(program, overlap);
    check(&overlap, Expected::LiveAcrossIndependentJoinedFamilies);
}


#[test]
fn releasing_one_joined_family_does_not_require_an_owning_second_family() {
    let program = r#"%%start
u8(*u8) observe = fn(view) { *view };
u8(u64,bool) selected = fn(count, choose) {
    u8[count] first_heap;
    u8[count] second_heap;
    first_heap[0] = 7;
    second_heap[0] = 9;
    u8 first_local = 11;
    u8 second_local = 13;
    *!u8 heap = null;
    *!u8 local = null;
    if (choose) { heap = &!first_heap[0]; } else { heap = &!second_heap[0]; };
    if (choose) { local = &!second_local; } else { local = &!first_local; };
    *u8 heap_child = &(*heap);
    *u8 local_child = &(*local);
    u8 first = observe(heap_child);
    unsafe { core.free(heap); };
    first + 10 * observe(local_child)
};
if (selected(2, true) != 137 || selected(2, false) != 119) { core.system_panic(); };
%%end"#;
    check_case(program, Expected::Valid, Some("WOSY_JOINED_INDEPENDENT_RELEASE_IR_DIR"));
    let live = program.replace(
        "    u8 first = observe(heap_child);\n    unsafe { core.free(heap); };",
        "    unsafe { core.free(heap); };\n    u8 first = observe(heap_child);",
    );
    assert_ne!(program, live);
    check(&live, Expected::Declined);
}


#[test]
fn checked_scalar_call_observes_each_independent_joined_family() {
    let program = r#"%%start
i32(*i32,*i32) combine = fn(lhs, rhs) { *lhs + 10 * *rhs };
i32(bool) inspect = fn(choose) {
    i32 first_left = 7;
    i32 first_right = 9;
    i32 second_left = 11;
    i32 second_right = 13;
    *!i32 first = null;
    *!i32 second = null;
    if (choose) { first = &!first_left; } else { first = &!first_right; };
    if (choose) { second = &!second_right; } else { second = &!second_left; };
    *i32 child = &(*first);
    *i32 distinct = &(*second);
    i32 seen = combine(child, distinct);
    first_left = 17;
    second_left = 19;
    seen
};
if (inspect(true) != 137 || inspect(false) != 119) { core.system_panic(); };
%%end"#;
    check_case(program, Expected::Valid, Some("WOSY_JOINED_PAIRED_READER_IR_DIR"));
    for (write, expected) in [
        ("first_left = 17;", Expected::LiveAcrossIndependentJoinedFamilies),
        ("second_left = 19;", Expected::LiveAcrossSecondJoinedFamily),
    ] {
        let overlap = program.replace(&format!("    {write}\n"), "").replace(
            "    i32 seen = combine(child, distinct);",
            &format!("    {write}\n    i32 seen = combine(child, distinct);"),
        );
        assert_ne!(program, overlap);
        check(&overlap, expected);
    }
}


#[test]
fn separate_joined_carriers_can_release_their_distinct_selected_allocations() {
    let program = r#"%%start
u8(*u8) observe = fn(view) { *view };
u8(u64,bool) selected = fn(count, choose) {
    u8[count] a;
    u8[count] b;
    u8[count] c;
    u8[count] d;
    a[0] = 7;
    b[0] = 9;
    c[0] = 11;
    d[0] = 13;
    *!u8 first = null;
    *!u8 second = null;
    if (choose) { first = &!a[0]; } else { first = &!b[0]; };
    if (choose) { second = &!d[0]; } else { second = &!c[0]; };
    *u8 first_child = &(*first);
    *u8 second_child = &(*second);
    u8 left = observe(first_child);
    unsafe { core.free(first); };
    u8 right = observe(second_child);
    unsafe { core.free(second); };
    left + 10 * right
};
if (selected(2, true) != 137 || selected(2, false) != 119) { core.system_panic(); };
%%end"#;
    check_case(program, Expected::Valid, Some("WOSY_JOINED_TWO_CARRIER_RELEASE_IR_DIR"));
    for (read, release) in [
        ("u8 left = observe(first_child);", "unsafe { core.free(first); };"),
        ("u8 right = observe(second_child);", "unsafe { core.free(second); };"),
    ] {
        let early = program.replace(&format!("    {read}\n    {release}"),
            &format!("    {release}\n    {read}"));
        assert_ne!(program, early);
        check(&early, Expected::Declined);
    }
    let duplicate = program.replace("unsafe { core.free(second); };", "unsafe { core.free(first); };");
    assert_ne!(program, duplicate);
    check(&duplicate, Expected::Declined);
}

#[test]
fn checked_reader_mixes_a_joined_and_a_direct_shared_argument_in_either_order() {
    let program = r#"%%start
i32(*i32,*i32) combine = fn(lhs, rhs) { *lhs + 10 * *rhs };
i32(bool) inspect = fn(choose) {
    i32 first_left = 7;
    i32 first_right = 9;
    i32 direct_owner = 13;
    *!i32 first = null;
    if (choose) { first = &!first_left; } else { first = &!first_right; };
    *i32 child = &(*first);
    *i32 direct = &direct_owner;
    i32 seen = combine(child, direct);
    first_left = 17;
    direct_owner = 19;
    seen
};
if (inspect(true) != 137 || inspect(false) != 139) { core.system_panic(); };
%%end"#;
    let reversed = program.replace("combine(child, direct)", "combine(direct, child)")
        .replace("!= 137", "!= 83").replace("!= 139", "!= 103");
    check_case(program, Expected::Valid, Some("WOSY_JOINED_MIXED_READER_IR_DIR"));
    check_case(&reversed, Expected::Valid, Some("WOSY_JOINED_REVERSED_MIXED_READER_IR_DIR"));
    for (program, invocation) in [(program, "combine(child, direct)"), (reversed.as_str(), "combine(direct, child)")] {
        for (write, expected) in [
            ("first_left = 17;", Expected::LiveAcrossIndependentJoinedFamilies),
            ("direct_owner = 19;", Expected::LiveAcrossDirectReaderArgument),
        ] {
            let overlap = program.replace(&format!("    {write}\n"), "").replace(
                &format!("    i32 seen = {invocation};"),
                &format!("    {write}\n    i32 seen = {invocation};"),
            );
            assert_ne!(program, overlap);
            check(&overlap, expected);
        }
    }
}

#[test]
fn shared_reader_checks_every_argument_in_a_mixed_three_input_call() {
    let program = r#"%%start
i32(*i32,*i32,*i32) combine = fn(lhs, rhs, factor) { *lhs + 10 * *rhs + 100 * *factor };
i32(bool) inspect = fn(choose) {
    i32 first_left = 7;
    i32 first_right = 9;
    i32 second_left = 11;
    i32 second_right = 13;
    i32 direct_owner = 3;
    *!i32 first = null;
    *!i32 second = null;
    if (choose) { first = &!first_left; } else { first = &!first_right; };
    if (choose) { second = &!second_right; } else { second = &!second_left; };
    *i32 child = &(*first);
    *i32 distinct = &(*second);
    *i32 direct = &direct_owner;
    i32 seen = combine(child, distinct, direct);
    first_left = 17;
    second_left = 19;
    direct_owner = 19;
    seen
};
if (inspect(true) != 437 || inspect(false) != 419) { core.system_panic(); };
%%end"#;
    let reordered = program.replace("combine(child, distinct, direct)", "combine(direct, child, distinct)")
        .replace("!= 437", "!= 1373").replace("!= 419", "!= 1193");
    check_case(program, Expected::Valid, Some("WOSY_JOINED_THREE_READER_IR_DIR"));
    check_case(&reordered, Expected::Valid, Some("WOSY_JOINED_REORDERED_THREE_READER_IR_DIR"));
    for (program, invocation) in [
        (program, "combine(child, distinct, direct)"),
        (reordered.as_str(), "combine(direct, child, distinct)"),
    ] {
        for (write, expected) in [
            ("first_left = 17;", Expected::LiveAcrossIndependentJoinedFamilies),
            ("second_left = 19;", Expected::LiveAcrossSecondJoinedFamily),
            ("direct_owner = 19;", Expected::LiveAcrossDirectReaderArgument),
        ] {
            let overlap = program.replace(&format!("    {write}\n"), "").replace(
                &format!("    i32 seen = {invocation};"),
                &format!("    {write}\n    i32 seen = {invocation};"),
            );
            assert_ne!(program, overlap);
            check(&overlap, expected);
        }
    }
}

#[test]
fn separate_shared_parent_roots_and_their_descendants_remain_distinct() {
    let program = r#"%%start
i32(bool) inspect = fn(choose) {
    i32 first_left = 7;
    i32 first_right = 9;
    i32 second_left = 11;
    i32 second_right = 13;
    *i32 first = null;
    *i32 second = null;
    if (choose) { first = &first_left; } else { first = &first_right; };
    if (choose) { second = &second_right; } else { second = &second_left; };
    *i32 child = &(*first);
    *i32 distinct = &(*second);
    *i32 descendant = &(*distinct);
    i32 seen = *child + 10 * *descendant;
    first_left = 17;
    second_left = 19;
    seen
};
if (inspect(true) != 137 || inspect(false) != 119) { core.system_panic(); };
%%end"#;
    check_case(program, Expected::Valid, Some("WOSY_JOINED_SHARED_PARENTS_IR_DIR"));
    for write in ["first_left = 17;", "second_left = 19;"] {
        let early = program.replace(&format!("    {write}\n"), "").replace(
            "    i32 seen = *child + 10 * *descendant;",
            &format!("    {write}\n    i32 seen = *child + 10 * *descendant;"),
        );
        assert_ne!(program, early);
        check(&early, Expected::Declined);
    }
}


#[test]
fn checked_release_can_read_the_selected_shared_carrier_without_moving_it() {
    let program = r#"%%start
u8(*u8) observe = fn(view) { *view };
u8(u64,bool) selected = fn(count, choose) {
    u8[count] first_heap;
    u8[count] second_heap;
    first_heap[0] = 7;
    second_heap[0] = 9;
    u8 first_local = 11;
    u8 second_local = 13;
    *u8 heap = null;
    *!u8 local = null;
    if (choose) { heap = &first_heap[0]; } else { heap = &second_heap[0]; };
    if (choose) { local = &!second_local; } else { local = &!first_local; };
    *u8 heap_view = &(*heap);
    *u8 local_view = &(*local);
    u8 first = observe(heap_view);
    unsafe { core.free(heap); };
    first + 10 * observe(local_view)
};
if (selected(2, true) != 137 || selected(2, false) != 119) { core.system_panic(); };
%%end"#;
    check_case(program, Expected::Valid, Some("WOSY_JOINED_SHARED_RELEASE_IR_DIR"));
    let early = program.replace(
        "    u8 first = observe(heap_view);\n    unsafe { core.free(heap); };",
        "    unsafe { core.free(heap); };\n    u8 first = observe(heap_view);",
    );
    let not_allocated = program
        .replace("    u8 first_local = 11;", "    u8 first_fake = 7;\n    u8 second_fake = 9;\n    u8 first_local = 11;")
        .replace("&first_heap[0]", "&first_fake").replace("&second_heap[0]", "&second_fake");
    assert_ne!(program, early);
    assert_ne!(program, not_allocated);
    check(&early, Expected::Declined);
    check(&not_allocated, Expected::Declined);
}


#[test]
fn shared_reader_checks_the_individual_types_of_heterogeneous_arguments() {
    let program = r#"%%start
u8(*i32,*u8,*bool) pick = fn(code, item, permitted) {
    if (*code > 0) { if (*permitted) { *item } else { 0 } } else { 0 }
};
u8(bool) inspect = fn(choose) {
    i32 first_left = 1;
    i32 first_right = -1;
    u8 second_left = 11;
    u8 second_right = 13;
    bool direct_owner = true;
    *!i32 first = null;
    *!u8 second = null;
    if (choose) { first = &!first_left; } else { first = &!first_right; };
    if (choose) { second = &!second_right; } else { second = &!second_left; };
    *i32 child = &(*first);
    *u8 distinct = &(*second);
    *bool direct = &direct_owner;
    u8 seen = pick(child, distinct, direct);
    first_left = 17;
    second_left = 19;
    direct_owner = false;
    seen
};
if (inspect(true) != 13 || inspect(false) != 0) { core.system_panic(); };
%%end"#;
    check_case(program, Expected::Valid, Some("WOSY_JOINED_HETEROGENEOUS_READER_IR_DIR"));
    for (write, expected) in [
        ("first_left = 17;", Expected::LiveAcrossIndependentJoinedFamilies),
        ("second_left = 19;", Expected::LiveAcrossSecondJoinedFamily),
        ("direct_owner = false;", Expected::LiveAcrossDirectReaderArgument),
    ] {
        let early = program.replace(&format!("    {write}\n"), "").replace(
            "    u8 seen = pick(child, distinct, direct);",
            &format!("    {write}\n    u8 seen = pick(child, distinct, direct);"),
        );
        assert_ne!(program, early);
        check(&early, expected);
    }
}


#[test]
fn imported_heterogeneous_reader_has_exact_callee_and_two_joined_origin_proofs() {
    let app = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    let imported = SourceIdentity::new("project".into(), "package".into(), "src/shared-reader.w".into(), "r1".into());
    let decoy = SourceIdentity::new("project".into(), "package".into(), "src/decoy.w".into(), "r1".into());
    let certified = r#"%%start
u8(*i32,*u8,*bool) pick = fn(code, item, permitted) {
    if (*code > 0) { if (*permitted) { *item } else { 0 } } else { 0 }
};
%%end"#;
    let opaque = certified.replace("if (*code > 0) { if", "if (*code > 0) { core.system_panic(); if");
    let program = r#"%%start
reader = namespace package "src/shared-reader.w";
u8(bool) inspect = fn(choose) {
    i32 first_left = 1;
    i32 first_right = -1;
    u8 second_left = 11;
    u8 second_right = 13;
    bool direct_owner = true;
    *!i32 first = null;
    *!u8 second = null;
    if (choose) { first = &!first_left; } else { first = &!first_right; };
    if (choose) { second = &!second_right; } else { second = &!second_left; };
    *i32 child = &(*first);
    *u8 distinct = &(*second);
    *bool direct = &direct_owner;
    u8 seen = reader.pick(child, distinct, direct);
    first_left = 17;
    second_left = 19;
    direct_owner = false;
    seen
};
if (inspect(true) != 13 || inspect(false) != 0) { core.system_panic(); };
%%end"#;
    assert_ne!(opaque, certified);
    let live = program.replace(
        "    u8 seen = reader.pick(child, distinct, direct);\n    first_left = 17;",
        "    first_left = 17;\n    u8 seen = reader.pick(child, distinct, direct);");
    assert_ne!(live, program);
    let declarations = |source: &SourceIdentity, text: &str| {
        let parsed = parse_source(source.clone(), text.to_owned(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        derive_scalar_declarations_from_cst(parsed.result.canonical_cst())
    };
    for (target, target_layout) in [("native64", ScalarTargetLayout::NATIVE64), ("wasm32", ScalarTargetLayout::WASM32)] {
        let prepare = |main: &str, chosen: &str| {
            let root = declarations(&app, main);
            let namespace = root.namespaces().next().unwrap();
            let bindings = vec![ScalarNamespaceBinding { binding: namespace.binding.clone(),
                target: imported.clone(), span: namespace.span }];
            prepare_scalar_project(vec![(root, bindings),
                (declarations(&imported, chosen), vec![]), (declarations(&decoy, certified), vec![])],
                vec![app.clone(), imported.clone(), decoy.clone()], ScalarPreparationInputs { target_layout }).unwrap()
        };
        let prepared = prepare(program, certified);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).expect("imported heterogeneous read LLVM").to_text();
        if let Some(out) = std::env::var_os("WOSY_JOINED_IMPORTED_HETEROGENEOUS_IR_DIR") {
            std::fs::write(std::path::PathBuf::from(out).join(format!("{target}-project.ll")), ir).unwrap();
        }

        let prepared = prepare(program, &opaque);
        let build = analyze_scalar_build(&prepared);
        let search = program.find("&(*first)").unwrap() as u32;
        assert!(build.diagnostics().iter().any(|d| d.code == "B0003" && d.labels.first()
            .is_some_and(|label| label.span.range.start == search)), "{target}: {:?}", build.diagnostics());

        let prepared = prepare(&live, certified);
        let build = analyze_scalar_build(&prepared);
        let write = live.find("first_left = 17").unwrap() as u32;
        let loan = live.find("&(*first)").unwrap() as u32;
        assert!(build.diagnostics().iter().any(|d| d.code == "B0003"
            && d.labels.first().is_some_and(|label| label.span.range.start == write)
            && d.labels.iter().skip(1).any(|label| label.span.range.start == loan)), "{target}: {:?}", build.diagnostics());
    }
}


#[test]
fn complete_shared_reader_checks_refs_around_exact_ordinary_value_arguments() {
    let program = r#"%%start
u8(bool,*i32,u8,*u8,u8) tune = fn(flag, code, gain, item, trim) {
    if (flag) { if (*code > 0) { gain + *item + trim } else { gain + trim } } else { gain + trim }
};
u8(bool) inspect = fn(choose) {
    i32 first_left = 1;
    i32 first_right = -1;
    u8 second_left = 11;
    u8 second_right = 13;
    u8 gain = 5;
    *!i32 first = null;
    *!u8 second = null;
    if (choose) { first = &!first_left; } else { first = &!first_right; };
    if (choose) { second = &!second_right; } else { second = &!second_left; };
    *i32 child = &(*first);
    *u8 distinct = &(*second);
    u8 seen = tune(true, child, gain, distinct, 2);
    first_left = 17;
    second_left = 19;
    seen
};
if (inspect(true) != 20 || inspect(false) != 7) { core.system_panic(); };
%%end"#;
    check_case(program, Expected::Valid, Some("WOSY_JOINED_MIXED_VALUE_READER_IR_DIR"));
    for (write, expected) in [
        ("first_left = 17;", Expected::LiveAcrossIndependentJoinedFamilies),
        ("second_left = 19;", Expected::LiveAcrossSecondJoinedFamily),
    ] {
        let early = program.replace(&format!("    {write}\n"), "").replace(
            "    u8 seen = tune(true, child, gain, distinct, 2);",
            &format!("    {write}\n    u8 seen = tune(true, child, gain, distinct, 2);"),
        );
        assert_ne!(program, early);
        check(&early, expected);
    }
}

#[test]
fn selected_exclusive_parent_moves_disjoint_noncopy_field() {
    const PROGRAM: &str = r#"%%start
struct Cell { i32 value; }
struct Board { i32 left; Cell right; }
i32(bool) inspect = fn(choose) {
    Cell right_one = { .value = 24; };
    Cell right_two = { .value = 15; };
    Board first = { .left = 7; .right = right_one; };
    Board second = { .left = 9; .right = right_two; };
    *!Board parent = null;
    if (choose) { parent = &!first; } else { parent = &!second; };
    *i32 child = &(*parent).left;
    Cell taken = (*parent).right;
    i32 seen = *child + 10 * taken.value;
    seen
};
if (inspect(true) != 247 || inspect(false) != 159) { core.system_panic(); };
%%end
"#;
    check_case(PROGRAM, Expected::Valid, Some("WOSY_JOINED_PARTIAL_MOVE_IR_DIR"));
    let overlapping = PROGRAM.replace("Cell taken = (*parent).right", "Board whole = *parent; Cell taken = whole.right");
    check(&overlapping, Expected::Declined);
    let unauthorized = PROGRAM.replace("Cell taken = (*parent).right", "Cell taken = first.right");
    check(&unauthorized, Expected::Declined);
    let repeated = PROGRAM.replace("    seen\n", "    Cell moved_again = (*parent).right; seen + moved_again.value\n");
    assert_ne!(repeated, PROGRAM);
    check(&repeated, Expected::Declined);
}

#[test]
fn selected_sibling_partial_move_tracks_exact_lexical_field_reinitialization() {
    let program = r#"%%start
struct Cell { i32 value; }
struct Board { i32 left; Cell right; }
i32(bool) inspect = fn(choose) {
    Cell right_one = { .value = 24; };
    Cell right_two = { .value = 15; };
    Board first = { .left = 7; .right = right_one; };
    Board second = { .left = 9; .right = right_two; };
    *!Board parent = null;
    if (choose) { parent = &!first; } else { parent = &!second; };
    *i32 child = &(*parent).left;
    Cell taken = (*parent).right;
    i32 seen = *child;
    Cell replacement_one = { .value = 31; };
    Cell replacement_two = { .value = 41; };
    first.right = replacement_one;
    second.right = replacement_two;
    Board rebuilt_first = first;
    Board rebuilt_second = second;
    10000 * seen + 100 * taken.value + rebuilt_first.right.value + rebuilt_second.right.value
};
if (inspect(true) != 72472 || inspect(false) != 91572) { core.system_panic(); };
%%end
"#;
    check_case(program, Expected::Valid, Some("WOSY_JOINED_PARTIAL_REINITIALIZE_IR_DIR"));
    for (assignment, keep_used) in [
        ("first.right = replacement_one;", "replacement_one.value;"),
        ("second.right = replacement_two;", "replacement_two.value;"),
    ] {
        let partial_reinitialization = program.replace(assignment, keep_used);
        assert_ne!(program, partial_reinitialization);
        check(&partial_reinitialization, Expected::Declined);
    }
    let owner_before_child_last_read = program.replace("    i32 seen = *child;\n", "").replace(
        "    Board rebuilt_first = first;",
        "    i32 seen = *child;\n    Board rebuilt_first = first;",
    );
    assert_ne!(program, owner_before_child_last_read);
    check(&owner_before_child_last_read, Expected::Declined);
}

#[test]
fn selected_allocation_release_sites_must_be_path_exclusive() {
    let program = r#"%%start
u8(*u8) read_selected = fn(view) { *view };
u8(u64, bool, bool) observe = fn(count, choose, branch) {
    u8[count] first;
    u8[count] second;
    first[0] = 7;
    second[0] = 9;
    *!u8 parent = null;
    if (choose) { parent = &!first[0]; } else { parent = &!second[0]; };
    *u8 child = &(*parent);
    u8 observed = read_selected(child);
    if (branch) { unsafe { core.free(parent); }; } else { unsafe { core.free(parent); }; };
    observed
};
if (observe(2, true, false) != 7 || observe(2, false, true) != 9) { core.system_panic(); };
%%end"#;
    check_case(program, Expected::Valid, Some("WOSY_JOINED_EXCLUSIVE_RELEASE_ARMS_IR_DIR"));
    let same_path = program.replace(
        "} else { unsafe { core.free(parent); }; };",
        "}; unsafe { core.free(parent); };",
    );
    assert_ne!(program, same_path);
    check(&same_path, Expected::Declined);
    let too_early = program.replace("    u8 observed = read_selected(child);\n", "")
        .replace("    observed\n", "    u8 observed = read_selected(child);\n    observed\n");
    assert_ne!(program, too_early);
    check(&too_early, Expected::Declined);
}


#[test]
fn joined_reader_uses_exact_lexical_scalar_bindings_in_distinct_scopes() {
    let program = r#"%%start
u8(bool,*u8,u8) read_selected = fn(adjust, value, offset) {
    u8 copied = *value;
    u8 first = copied ^ 0;
    u8 shifted = first << 1;
    u8 second = shifted / 2 + offset + 1;
    bool direct = !adjust;
    if (!direct && second > 5) {
        u8 selected = second + 2;
        selected
    } else {
        u8 selected = *value + 3;
        selected
    }
};
u8(bool) inspect = fn(choose) {
    u8 first = 7;
    u8 second = 9;
    *!u8 owner = null;
    if (choose) { owner = &!first; } else { owner = &!second; };
    *u8 child = &(*owner);
    u8 observed = read_selected(choose, child, 4);
    first = 22;
    if (first == 22) { observed } else { 0 }
};
if (inspect(true) != 14 || inspect(false) != 12) { core.system_panic(); };
%%end
"#;
    check_case(program, Expected::Valid, Some("WOSY_JOINED_EXACT_READER_LOCAL_SCALARS_IR_DIR"));
    let early_write = program.replace(
        "    u8 observed = read_selected(choose, child, 4);\n    first = 22;",
        "    first = 22;\n    u8 observed = read_selected(choose, child, 4);",
    );
    assert_ne!(program, early_write);
    check(&early_write, Expected::Declined);
}


#[test]
fn shared_reader_uses_exact_computed_actual_scalar_intervals() {
    let program = r#"%%start
u8(bool,*u8,u8) read_selected = fn(adjust, value, offset) {
    u8 observed = *value;
    if (adjust) { observed + offset } else { observed }
};
u8(bool) inspect = fn(choose) {
    u8 first = 7;
    u8 second = 9;
    u8 offset = 3;
    *!u8 owner = null;
    if (choose) { owner = &!first; } else { owner = &!second; };
    *u8 child = &(*owner);
    u8 observed = read_selected(choose && offset > 0, child, offset + 1);
    first = 22;
    if (first == 22) { observed } else { 0 }
};
if (inspect(true) != 11 || inspect(false) != 9) { core.system_panic(); };
%%end"#;
    check_case(program, Expected::Valid, Some("WOSY_JOINED_COMPUTED_SCALAR_ARGUMENTS_IR_DIR"));
    let mutation = program.replace(
        "    u8 observed = read_selected(choose && offset > 0, child, offset + 1);\n    first = 22;",
        "    first = 22;\n    u8 observed = read_selected(choose && offset > 0, child, offset + 1);",
    );
    assert_ne!(program, mutation);
    check(&mutation, Expected::Declined);
    let effectful = program.replace(
        "read_selected(choose && offset > 0, child, offset + 1)",
        "read_selected(choose && offset > 0, child, if (choose) { first = 22; offset + 1 } else { offset + 1 })",
    );
    assert_ne!(program, effectful);
    check(&effectful, Expected::Declined);
}

#[test]
fn shared_reader_can_assign_only_its_resolved_local_scalar_storage() {
    let program = r#"%%start
u8 global = 0;
u8(bool,*u8) read_selected = fn(adjust, value) {
    u8 scratch = *value;
    if (adjust) {
        u8 inner_scratch = 2;
        inner_scratch = inner_scratch + 3;
        inner_scratch
    } else {
        scratch = scratch + 1;
        scratch
    }
};
u8(bool) inspect = fn(choose) {
    u8 first = 7;
    u8 second = 9;
    *!u8 owner = null;
    if (choose) { owner = &!first; } else { owner = &!second; };
    *u8 child = &(*owner);
    u8 observed = read_selected(choose, child);
    first = 22;
    if (first == 22) { observed } else { 0 }
};
if (inspect(true) != 5 || inspect(false) != 10) { core.system_panic(); };
%%end"#;
    check_case(program, Expected::Valid, Some("WOSY_JOINED_LOCAL_WRITE_IR_DIR"));
    let effectful = program.replace("inner_scratch = inner_scratch + 3;", "global = inner_scratch + 3;");
    assert_ne!(program, effectful);
    check(&effectful, Expected::Declined);
}

#[test]
fn joined_reference_result_keeps_its_loan_through_an_independent_scalar_result() {
    let program = r#"%%start
(*u8, bool)(*u8, bool) pass = fn(view, flag) { view, flag };
u8(bool) inspect = fn(choose) {
    u8 first = 7;
    u8 second = 9;
    *!u8 parent = null;
    if (choose) { parent = &!first; } else { parent = &!second; };
    *u8 child = &(*parent);
    *u8 echoed, bool flag = pass(child, choose);
    u8 value = if (flag) { *echoed } else { *echoed + 1 };
    first = 3;
    if (first == 3) { value } else { 0 }
};
if (inspect(true) != 7 || inspect(false) != 10) { core.system_panic(); };
%%end"#;
    check_case(program, Expected::Valid, Some("WOSY_JOINED_MIXED_RETURN_IR_DIR"));
    let live = program.replace(
        "    u8 value = if (flag) { *echoed } else { *echoed + 1 };\n    first = 3;",
        "    first = 3;\n    u8 value = if (flag) { *echoed } else { *echoed + 1 };",
    );
    assert_ne!(live, program);
    check(&live, Expected::LiveConflict);

    let reversed = program.replace(
        "(*u8, bool)(*u8, bool) pass = fn(view, flag)",
        "(*u8, bool)(bool, *u8) pass = fn(flag, view)",
    ).replace("pass(child, choose)", "pass(choose, child)");
    check(&reversed, Expected::Valid);
}

#[test]
fn direct_shared_mixed_return_has_an_independent_scalar_control() {
    let program = r#"%%start
(*u8, bool)(*u8, bool) pass = fn(view, flag) { view, flag };
u8(bool) inspect = fn(choose) {
    u8 first = 7;
    u8 second = 9;
    *u8 child = if (choose) { &first } else { &second };
    *u8 echoed, bool flag = pass(child, choose);
    u8 value = if (flag) { *echoed } else { *echoed + 1 };
    first = 22;
    if (first == 22) { value } else { 0 }
};
if (inspect(true) != 7 || inspect(false) != 10) { core.system_panic(); };
%%end"#;
    check(program, Expected::Valid);
    let live = program.replace(
        "    u8 value = if (flag) { *echoed } else { *echoed + 1 };\n    first = 22;",
        "    first = 22;\n    u8 value = if (flag) { *echoed } else { *echoed + 1 };",
    );
    assert_ne!(live, program);
    check(&live, Expected::Declined);
}

#[test]
fn exact_projected_shared_reference_result_carries_only_its_own_loan() {
    let program = r#"%%start
(bool, *u8)(*u8, bool) pass = fn(view, enabled) { enabled, view };
u8(bool) inspect = fn(choose) {
    u8 first = 7;
    u8 second = 9;
    *!u8 parent = null;
    if (choose) { parent = &!first; } else { parent = &!second; };
    *u8 child = &(*parent);
    bool flag, *u8 echoed = pass(child, choose);
    u8 value = *echoed;
    first = 3;
    if (flag && first == 3) { value } else { value + 1 }
};
if (inspect(true) != 7 || inspect(false) != 10) { core.system_panic(); };
%%end"#;
    check_case(program, Expected::Valid, Some("WOSY_JOINED_PROJECTED_RETURN_IR_DIR"));
    for value in [program.to_owned(), program
        .replace("(bool, *u8)(*u8, bool) pass = fn(view, enabled) { enabled, view }",
            "(bool, u8, *u8)(*u8, bool, u8) pass = fn(view, enabled, n) { enabled, n, view }")
        .replace("bool flag, *u8 echoed = pass(child, choose);",
            "u8 delta = 1;\n    bool flag, u8 saved, *u8 echoed = pass(child, choose, delta);")
        .replace("else { value + 1 }", "else { value + saved }")
    ] {
        check(&value, Expected::Valid);
        let premature = value.replace("    u8 value = *echoed;\n    first = 3;",
            "    first = 3;\n    u8 value = *echoed;");
        assert_ne!(premature, value);
        check(&premature, Expected::LiveConflict);
    }
    let direct = program.replace(
        "    *!u8 parent = null;\n    if (choose) { parent = &!first; } else { parent = &!second; };\n    *u8 child = &(*parent);",
        "    *u8 child = if (choose) { &first } else { &second };",
    );
    assert_ne!(direct, program);
    check(&direct, Expected::Valid);
}

#[test]
fn imported_projected_return_uses_the_exact_declared_producer() {
    let app = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    let relay = SourceIdentity::new("project".into(), "package".into(), "src/relay.w".into(), "r1".into());
    let decoy = SourceIdentity::new("project".into(), "package".into(), "src/decoy.w".into(), "r1".into());
    let certified = "%%start\n(bool, *u8)(*u8, bool) pass = fn(view, enabled) { enabled, view };\n%%end";
    let uncertified = certified.replace("{ enabled, view }",
        "{ if (!enabled) { core.system_panic(); }; enabled, view }");
    let program = r#"%%start
relay = namespace package "src/relay.w";
u8(bool) inspect = fn(choose) {
    u8 first = 7;
    u8 second = 9;
    *!u8 parent = null;
    if (choose) { parent = &!first; } else { parent = &!second; };
    *u8 child = &(*parent);
    bool flag, *u8 echoed = relay.pass(child, choose);
    u8 value = *echoed;
    first = 3;
    if (flag && first == 3) { value } else { value + 1 }
};
if (inspect(true) != 7 || inspect(false) != 10) { core.system_panic(); };
%%end"#;
    let live = program.replace("    u8 value = *echoed;\n    first = 3;",
        "    first = 3;\n    u8 value = *echoed;");
    assert_ne!(live, program);
    let declarations = |source: &SourceIdentity, text: &str| {
        let parsed = parse_source(source.clone(), text.to_owned(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        derive_scalar_declarations_from_cst(parsed.result.canonical_cst())
    };
    for (target, target_layout) in [("native64", ScalarTargetLayout::NATIVE64), ("wasm32", ScalarTargetLayout::WASM32)] {
        let prepare = |main: &str, chosen: &str, unchosen: &str| {
            let root = declarations(&app, main);
            let namespace = root.namespaces().next().unwrap();
            let bindings = vec![ScalarNamespaceBinding { binding: namespace.binding.clone(),
                target: relay.clone(), span: namespace.span }];
            prepare_scalar_project(vec![(root, bindings),
                (declarations(&relay, chosen), vec![]), (declarations(&decoy, unchosen), vec![])],
                vec![app.clone(), relay.clone(), decoy.clone()], ScalarPreparationInputs { target_layout }).unwrap()
        };
        let prepared = prepare(program, certified, &uncertified);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).expect("imported projected reference LLVM").to_text();
        if let Some(out) = std::env::var_os("WOSY_JOINED_IMPORTED_PROJECTED_IR_DIR") {
            let path = std::path::PathBuf::from(out).join(format!("{target}-project.ll"));
            std::fs::write(path, ir).unwrap();
        }
        let prepared = prepare(program, &uncertified, certified);
        let build = analyze_scalar_build(&prepared);
        let reborrow = program.find("&(*parent)").unwrap() as u32;
        assert!(build.diagnostics().iter().any(|d| d.code == "B0003" && d.labels.first()
            .is_some_and(|label| label.span.range.start == reborrow)), "{target}: {:?}", build.diagnostics());
        let prepared = prepare(&live, certified, &uncertified);
        let build = analyze_scalar_build(&prepared);
        let write = live.find("first = 3").unwrap() as u32;
        assert!(build.diagnostics().iter().any(|d| d.code == "B0003"
            && d.labels.first().is_some_and(|label| label.span.range.start == write)
            && d.labels.iter().skip(1).any(|label| label.span.range.start == reborrow)),
            "{target}: {:?}", build.diagnostics());
    }
}

#[test]
fn projected_checked_return_preserves_the_selected_allocation_release_endpoint() {
    let program = r#"%%start
(bool, *u8)(*u8, bool) pass = fn(view, enabled) { enabled, view };
u8(u64, bool) observe = fn(count, choose) {
    u8[count] first;
    u8[count] second;
    first[0] = 7;
    second[0] = 9;
    *!u8 parent = null;
    if (choose) { parent = &!first[0]; } else { parent = &!second[0]; };
    *u8 child = &(*parent);
    bool flag, *u8 echoed = pass(child, choose);
    u8 observed = *echoed;
    unsafe { core.free(parent); };
    if (flag) { observed } else { observed + 1 }
};
if (observe(2, true) != 7 || observe(2, false) != 10) { core.system_panic(); };
%%end"#;
    check_case(program, Expected::Valid, Some("WOSY_JOINED_ALLOCATED_PROJECTED_IR_DIR"));
    let too_early = program.replace("    u8 observed = *echoed;\n    unsafe { core.free(parent); };",
        "    unsafe { core.free(parent); };\n    u8 observed = *echoed;");
    assert_ne!(program, too_early);
    check(&too_early, Expected::Declined);
}

#[test]
fn computed_independent_result_does_not_erase_the_projected_loan() {
    let valid = r#"%%start
(bool, *u8)(*u8, bool) describe = fn(view, enabled) { !enabled, view };
u8(bool) inspect = fn(choose) {
    u8 first = 7;
    u8 second = 9;
    *!u8 parent = null;
    if (choose) { parent = &!first; } else { parent = &!second; };
    *u8 child = &(*parent);
    bool inverted, *u8 echoed = describe(child, choose);
    u8 value = *echoed;
    first = 3;
    if (!inverted && first == 3) { value } else { value + 1 }
};
if (inspect(true) != 7 || inspect(false) != 10) { core.system_panic(); };
%%end"#;
    check_case(valid, Expected::Valid, Some("WOSY_JOINED_COMPUTED_PROJECTED_IR_DIR"));
    let exact_conflict = valid.replace(
        "    u8 value = *echoed;\n    first = 3;",
        "    first = 3;\n    u8 value = *echoed;",
    );
    assert_ne!(exact_conflict, valid);
    check(&exact_conflict, Expected::LiveConflict);
}

#[test]
fn identical_formal_from_each_projected_branch_keeps_the_loan_precise() {
    let valid = r#"%%start
(bool, *u8)(*u8, bool) describe = fn(view, enabled) {
    !enabled,
    if (enabled) { view } else { view }
};
u8(bool) inspect = fn(choose) {
    u8 first = 7;
    u8 second = 9;
    *!u8 parent = null;
    if (choose) { parent = &!first; } else { parent = &!second; };
    *u8 child = &(*parent);
    bool inverted, *u8 echoed = describe(child, choose);
    u8 value = *echoed;
    first = 3;
    if (!inverted && first == 3) { value } else { value + 1 }
};
if (inspect(true) != 7 || inspect(false) != 10) { core.system_panic(); };
%%end"#;
    check_case(valid, Expected::Valid, Some("WOSY_JOINED_BRANCH_PROJECTED_IR_DIR"));
    let live = valid.replace("    u8 value = *echoed;\n    first = 3;",
        "    first = 3;\n    u8 value = *echoed;");
    assert_ne!(live, valid);
    check(&live, Expected::LiveConflict);

    let aliases = valid.replace("    !enabled,\n    if (enabled) { view } else { view }",
        "    *u8 outer = view;\n    !enabled,\n    if (enabled) { *u8 path = outer; path } else { *u8 path = outer; *u8 copy = path; copy }");
    assert_ne!(aliases, valid);
    check_case(&aliases, Expected::Valid, Some("WOSY_JOINED_ALIAS_PROJECTED_IR_DIR"));
    let live_alias = aliases.replace("    u8 value = *echoed;\n    first = 3;",
        "    first = 3;\n    u8 value = *echoed;");
    assert_ne!(live_alias, aliases);
    check(&live_alias, Expected::LiveConflict);
}

#[test]
fn explicit_checked_release_does_not_require_a_raw_memory_context() {
    let valid = r#"%%start
u8(u64, bool) observe = fn(count, choose) {
    u8[count] first;
    u8[count] second;
    first[0] = 7;
    second[0] = 9;
    *!u8 selected = null;
    if (choose) { selected = &!first[0]; } else { selected = &!second[0]; };
    u8 observed = *selected;
    core.free(selected);
    observed
};
if (observe(2, true) != 7 || observe(2, false) != 9) { core.system_panic(); };
%%end"#;
    check_case(valid, Expected::Valid, Some("WOSY_SAFE_CHECKED_RELEASE_IR_DIR"));
    let invalid = valid.replace("    u8 observed = *selected;\n    core.free(selected);",
        "    core.free(selected);\n    u8 observed = *selected;");
    assert_ne!(invalid, valid);
    check(&invalid, Expected::Declined);
}


#[test]
fn checked_release_contract_crosses_a_direct_call_to_the_allocated_owner() {
    use wosy_compiler::emit_scalar_build_single_module_llvm;

    let valid = r#"%%start
unit(*!u8) dispose = fn(view) { core.free(view); };
unit(*!u8) forward = fn(view) { dispose(view); };
u8(u64) prepare_value = fn(count) {
    u8[count] bytes;
    bytes[0] = 7;
    *!u8 view = &!bytes[0];
    u8 value = *view;
    forward(view);
    value
};
if (prepare_value(2) != 7) { core.system_panic(); };
%%end"#;
    let copied = valid.replace(
        "unit(*!u8) dispose = fn(view) { core.free(view); };
unit(*!u8) forward = fn(view) { dispose(view); };",
        "unit(*!u8) dispose = fn(view) { *!u8 received = view; core.free(received); };
unit(*!u8) forward = fn(view) { *!u8 passed = view; dispose(passed); };",
    );
    assert_ne!(copied, valid);
    let reborrowed = valid.replace(
        "unit(*!u8) dispose = fn(view) { core.free(view); };
unit(*!u8) forward = fn(view) { dispose(view); };",
        "unit(*!u8) dispose = fn(view) { core.free(&(*view)); };
unit(*!u8) forward = fn(view) { *!u8 child = &!(*view); dispose(child); };",
    );
    assert_ne!(reborrowed, valid);
    let rebound = valid.replace(
        "u8(u64) prepare_value = fn(count) {",
        "unit(u64, *!u8) replace_view = fn(count, view) {
    *!u8 selected = view;
    u8[count] other;
    other[0] = 11;
    selected = &!other[0];
    core.free(selected);
};
u8(u64) prepare_value = fn(count) {",
    ).replace(
        "    forward(view);
    value",
        "    replace_view(count, view);
    value + bytes[0] - 7",
    );
    assert_ne!(rebound, valid);
    let non_owner = valid.replace(
        "    u8[count] bytes;
    bytes[0] = 7;
    *!u8 view = &!bytes[0];",
        "    if (count == 0) { core.system_panic(); };
    u8 byte = 7;
    *!u8 view = &!byte;",
    );
    assert_ne!(non_owner, valid);
    let live_owner = valid.replace("    forward(view);
    value", "    forward(view);
    value + bytes[0]");
    assert_ne!(live_owner, valid);
    for (target, layout) in [("native64", ScalarTargetLayout::NATIVE64), ("wasm32", ScalarTargetLayout::WASM32)] {
        let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
        let prepare = |text: &str| {
            let parsed = parse_source(source.clone(), text.to_owned(), &[]);
            assert!(parsed.diagnostics.is_empty(), "{target}: {:?}", parsed.diagnostics);
            let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
            prepare_scalar_project(vec![(declarations, vec![])], vec![source.clone()],
                ScalarPreparationInputs { target_layout: layout }).unwrap()
        };
        let prepared_copy = prepare(&copied);
        let checked_copy = analyze_scalar_build(&prepared_copy);
        assert!(checked_copy.diagnostics().is_empty(), "{target}: {:?}", checked_copy.diagnostics());
        emit_scalar_build_single_module_llvm(&checked_copy).expect("copied formal standalone");
        emit_scalar_build_project_llvm(&checked_copy).expect("copied formal project");
        let prepared_reborrowed = prepare(&reborrowed);
        let checked_reborrowed = analyze_scalar_build(&prepared_reborrowed);
        assert!(checked_reborrowed.diagnostics().is_empty(), "{target}: {:?}", checked_reborrowed.diagnostics());
        let reborrow_single = emit_scalar_build_single_module_llvm(&checked_reborrowed)
            .expect("reborrowed formal standalone").to_text();
        let reborrow_project = emit_scalar_build_project_llvm(&checked_reborrowed)
            .expect("reborrowed formal project").to_text();
        if let Some(out) = std::env::var_os("WOSY_CHECKED_REBORROWED_RELEASE_IR_DIR") {
            for (route, ir) in [("standalone", reborrow_single), ("project", reborrow_project)] {
                std::fs::write(std::path::PathBuf::from(&out).join(format!("{target}-{route}.ll")), ir).unwrap();
            }
        }
        let prepared_rebound = prepare(&rebound);
        let checked_rebound = analyze_scalar_build(&prepared_rebound);
        assert!(checked_rebound.diagnostics().is_empty(), "{target}: {:?}", checked_rebound.diagnostics());
        emit_scalar_build_single_module_llvm(&checked_rebound).expect("reassigned local standalone");
        emit_scalar_build_project_llvm(&checked_rebound).expect("reassigned local project");
        let prepared = prepare(valid);
        let result = analyze_scalar_build(&prepared);
        assert!(result.diagnostics().is_empty(), "{target}: {:?}", result.diagnostics());
        let single = emit_scalar_build_single_module_llvm(&result).expect("ordinary standalone retirement ABI").to_text();
        let project = emit_scalar_build_project_llvm(&result).expect("ordinary project retirement ABI").to_text();
        if let Some(out) = std::env::var_os("WOSY_CHECKED_RELEASE_CALL_IR_DIR") {
            for (route, ir) in [("standalone", single), ("project", project)] {
                std::fs::write(std::path::PathBuf::from(&out).join(format!("{target}-{route}.ll")), ir).unwrap();
            }
        }
        for bad in [&non_owner, &live_owner] {
            let prepared = prepare(bad);
            let result = analyze_scalar_build(&prepared);
            assert!(result.diagnostics().iter().any(|d| d.code == "B0003"),
                "{target}: {:?}", result.diagnostics());
        }
    }
}

#[test]
fn selected_conditional_owner_moves_its_exact_release_slot_into_the_callee() {
    use wosy_compiler::emit_scalar_build_single_module_llvm;

    let program = r#"%%start
unit(*!u8) dispose = fn(view) { core.free(view); };
u8(u64, bool) selected = fn(count, choose) {
    u8[count] first;
    u8[count] second;
    first[1] = 7;
    second[1] = 9;
    *!u8 view = if (choose) { &!first[1] } else { &!second[1] };
    u8 old = *view;
    dispose(view);
    old
};
if (selected(4,true) != 7 || selected(4,false) != 9) { core.system_panic(); };
%%end"#;
    let assigned = program.replace(
        "    *!u8 view = if (choose) { &!first[1] } else { &!second[1] };",
        "    *!u8 view = null;
    if (choose) { view = &!first[1]; } else { view = &!second[1]; };",
    );
    assert_ne!(assigned, program);
    for (target, layout) in [("native64", ScalarTargetLayout::NATIVE64), ("wasm32", ScalarTargetLayout::WASM32)] {
        let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
        for (text, transport, output) in [
            (program, "retire.selected_owner", "WOSY_CHECKED_SELECTED_RELEASE_IR_DIR"),
            (assigned.as_str(), "retire.lexical_owner", "WOSY_CHECKED_ASSIGNED_RELEASE_IR_DIR"),
        ] {
            let parsed = parse_source(source.clone(), text.to_owned(), &[]);
            assert!(parsed.diagnostics.is_empty(), "{target}: {:?}", parsed.diagnostics);
            let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
            let prepared = prepare_scalar_project(vec![(declarations, vec![])], vec![source.clone()],
                ScalarPreparationInputs { target_layout: layout }).unwrap();
            let result = analyze_scalar_build(&prepared);
            assert!(result.diagnostics().is_empty(), "{target}: {:?}", result.diagnostics());
            let single = emit_scalar_build_single_module_llvm(&result).expect("selected standalone retirement ABI").to_text();
            let project = emit_scalar_build_project_llvm(&result).expect("selected project retirement ABI").to_text();
            assert!(single.contains(transport), "{target} standalone missing {transport}");
            assert!(project.contains(transport), "{target} project missing {transport}");
            if let Some(out) = std::env::var_os(output) {
                for (route, ir) in [("standalone", single), ("project", project)] {
                    std::fs::write(std::path::PathBuf::from(&out).join(format!("{target}-{route}.ll")), ir).unwrap();
                }
            }
        }
    }
}

#[test]
fn recursive_release_uses_one_original_owner_across_every_prepared_call() {
    use wosy_compiler::emit_scalar_build_single_module_llvm;

    let program = r#"%%start
unit(*!u8, u8) release_recursively = fn(view, remaining) {
    if (remaining == 0) { core.free(view); }
    else { release_recursively(view, remaining - 1); };
};
u8(u64) prepare_value = fn(count) {
    u8[count] bytes;
    bytes[0] = 7;
    *!u8 view = &!bytes[0];
    u8 value = *view;
    release_recursively(view, 3);
    value
};
if (prepare_value(2) != 7) { core.system_panic(); };
%%end"#;
    for (target, layout) in [("native64", ScalarTargetLayout::NATIVE64), ("wasm32", ScalarTargetLayout::WASM32)] {
        let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), program.to_owned(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{target}: {:?}", parsed.diagnostics);
        let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        let prepared = prepare_scalar_project(vec![(declarations, vec![])], vec![source],
            ScalarPreparationInputs { target_layout: layout }).unwrap();
        let result = analyze_scalar_build(&prepared);
        assert!(result.diagnostics().is_empty(), "{target}: {:?}", result.diagnostics());
        let single = emit_scalar_build_single_module_llvm(&result).expect("recursive standalone retirement ABI").to_text();
        let project = emit_scalar_build_project_llvm(&result).expect("recursive project retirement ABI").to_text();
        if let Some(out) = std::env::var_os("WOSY_CHECKED_RECURSIVE_RELEASE_IR_DIR") {
            for (route, ir) in [("standalone", single), ("project", project)] {
                std::fs::write(std::path::PathBuf::from(&out).join(format!("{target}-{route}.ll")), ir).unwrap();
            }
        }
    }
}

#[test]
fn a_shared_peer_can_read_the_same_owner_only_before_release() {
    use wosy_compiler::emit_scalar_build_single_module_llvm;

    let valid = r#"%%start
u8(*u8, *u8) read_then_release = fn(releaser, reader) {
    u8 seen = *reader;
    core.free(releaser);
    seen
};
u8(u64) prepare_value = fn(count) {
    u8[count] bytes;
    bytes[0] = 7;
    *u8 view = &bytes[0];
    read_then_release(view, view)
};
if (prepare_value(2) != 7) { core.system_panic(); };
%%end"#;
    let forwarded = valid.replace(
        "u8(u64) prepare_value",
        r#"u8(*u8, *u8) forward_reversed = fn(reader, releaser) {
    read_then_release(releaser, reader)
};
u8(*u8, *u8) forward_again = fn(releaser, reader) {
    forward_reversed(reader, releaser)
};
u8(u64) prepare_value"#,
    ).replace("    read_then_release(view, view)", "    forward_again(view, view)");
    let forwarded_early = forwarded.replace(
        "    forward_reversed(reader, releaser)\n",
        "    u8 seen = *reader;\n    seen + forward_reversed(reader, releaser) - 7\n",
    );
    assert_ne!(forwarded_early, forwarded);
    let forwarded_late = forwarded.replace(
        "    forward_reversed(reader, releaser)
",
        "    u8 seen = forward_reversed(reader, releaser);
    seen + *reader - 7
",
    );
    assert_ne!(forwarded_late, forwarded);
    let branch = r#"%%start
u8(*u8, *u8, bool) read_or_release = fn(releaser, reader, choose) {
    if (choose) {
        core.free(releaser);
        19
    } else {
        *reader
    }
};
u8(u64, bool) prepare_value = fn(count, choose) {
    u8[count] bytes;
    bytes[0] = 7;
    *u8 view = &bytes[0];
    read_or_release(view, view, choose)
};
if (prepare_value(2,true) != 19 || prepare_value(2,false) != 7) { core.system_panic(); };
%%end"#;
    let wrong_branch = branch.replace("        19
    } else {", "        *reader
    } else {")
        .replace("prepare_value(2,true) != 19", "prepare_value(2,true) != 7");
    assert_ne!(wrong_branch, branch);
    let late = valid.replace(
        "    u8 seen = *reader;\n    core.free(releaser);",
        "    core.free(releaser);\n    u8 seen = *reader;",
    );
    assert_ne!(late, valid);
    for (target, layout) in [("native64", ScalarTargetLayout::NATIVE64), ("wasm32", ScalarTargetLayout::WASM32)] {
        let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
        let prepare = |text: &str| {
            let parsed = parse_source(source.clone(), text.to_owned(), &[]);
            assert!(parsed.diagnostics.is_empty(), "{target}: {:?}", parsed.diagnostics);
            let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
            prepare_scalar_project(vec![(declarations, vec![])], vec![source.clone()],
                ScalarPreparationInputs { target_layout: layout }).unwrap()
        };
        let early = prepare(valid);
        let result = analyze_scalar_build(&early);
        assert!(result.diagnostics().is_empty(), "{target}: {:?}", result.diagnostics());
        let single = emit_scalar_build_single_module_llvm(&result).expect("peer read standalone").to_text();
        let project = emit_scalar_build_project_llvm(&result).expect("peer read project").to_text();
        if let Some(out) = std::env::var_os("WOSY_CHECKED_PEER_RELEASE_IR_DIR") {
            for (route, ir) in [("standalone", single), ("project", project)] {
                std::fs::write(std::path::PathBuf::from(&out).join(format!("{target}-{route}.ll")), ir).unwrap();
            }
        }
        let forwarded = prepare(&forwarded);
        let result = analyze_scalar_build(&forwarded);
        assert!(result.diagnostics().is_empty(), "{target}: {:?}", result.diagnostics());
        let single = emit_scalar_build_single_module_llvm(&result).expect("forwarded shared peer standalone").to_text();
        let project = emit_scalar_build_project_llvm(&result).expect("forwarded shared peer project").to_text();
        if let Some(out) = std::env::var_os("WOSY_CHECKED_PEER_FORWARDED_RELEASE_IR_DIR") {
            for (route, ir) in [("standalone", single), ("project", project)] {
                std::fs::write(std::path::PathBuf::from(&out).join(format!("{target}-{route}.ll")), ir).unwrap();
            }
        }
        let forwarded_early = prepare(&forwarded_early);
        let result = analyze_scalar_build(&forwarded_early);
        assert!(result.diagnostics().is_empty(), "{target}: {:?}", result.diagnostics());
        let single = emit_scalar_build_single_module_llvm(&result).expect("early peer read through forwarder").to_text();
        let project = emit_scalar_build_project_llvm(&result).expect("early peer read through project forwarder").to_text();
        if let Some(out) = std::env::var_os("WOSY_CHECKED_EARLY_PEER_FORWARDED_RELEASE_IR_DIR") {
            for (route, ir) in [("standalone", single), ("project", project)] {
                std::fs::write(std::path::PathBuf::from(&out).join(format!("{target}-{route}.ll")), ir).unwrap();
            }
        }
        let forwarded_late = prepare(&forwarded_late);
        let rejected = analyze_scalar_build(&forwarded_late);
        assert!(rejected.diagnostics().iter().any(|d| d.code == "B0003"),
            "{target}: {:?}", rejected.diagnostics());
        let disjoint = prepare(branch);
        let result = analyze_scalar_build(&disjoint);
        assert!(result.diagnostics().is_empty(), "{target}: {:?}", result.diagnostics());
        let single = emit_scalar_build_single_module_llvm(&result).expect("exclusive peer standalone").to_text();
        let project = emit_scalar_build_project_llvm(&result).expect("exclusive peer project").to_text();
        if let Some(out) = std::env::var_os("WOSY_CHECKED_PEER_BRANCH_RELEASE_IR_DIR") {
            for (route, ir) in [("standalone", single), ("project", project)] {
                std::fs::write(std::path::PathBuf::from(&out).join(format!("{target}-{route}.ll")), ir).unwrap();
            }
        }
        let same = prepare(&wrong_branch);
        let rejected = analyze_scalar_build(&same);
        assert!(rejected.diagnostics().iter().any(|d| d.code == "B0003"),
            "{target}: {:?}", rejected.diagnostics());
        let late = prepare(&late);
        let rejected = analyze_scalar_build(&late);
        assert!(rejected.diagnostics().iter().any(|d| d.code == "B0003"),
            "{target}: {:?}", rejected.diagnostics());
    }
}

#[test]
fn imported_release_contract_cannot_cross_into_a_same_named_module_decoy() {
    let app = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    let chosen = SourceIdentity::new("project".into(), "package".into(), "src/dispose.w".into(), "r1".into());
    let decoy = SourceIdentity::new("project".into(), "package".into(), "src/decoy.w".into(), "r1".into());
    let release = "%%start\nunit(*u8) dispose = fn(view) { core.free(view); };\n%%end";
    let reader = "%%start\nunit(*u8) dispose = fn(view) { *view; };\n%%end";
    let program = r#"%%start
alias = namespace package "src/dispose.w";
u8(u64) prepare_value = fn(count) {
    u8[count] bytes;
    bytes[0] = 7;
    *u8 view = &bytes[0];
    u8 previous = *view;
    alias.dispose(view);
    previous
};
if (prepare_value(2) != 7) { core.system_panic(); };
%%end"#;
    let later = program.replace("    previous\n};", "    previous + bytes[0] - 7\n};");
    assert_ne!(program, later);
    let declarations = |source: &SourceIdentity, text: &str| {
        let parsed = parse_source(source.clone(), text.to_owned(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        derive_scalar_declarations_from_cst(parsed.result.canonical_cst())
    };
    for (target, target_layout) in [("native64", ScalarTargetLayout::NATIVE64), ("wasm32", ScalarTargetLayout::WASM32)] {
        let prepare = |main: &str, implementation: &str, other: &str| {
            let root = declarations(&app, main);
            let namespace = root.namespaces().next().unwrap();
            let bindings = vec![ScalarNamespaceBinding {
                binding: namespace.binding.clone(), target: chosen.clone(), span: namespace.span,
            }];
            prepare_scalar_project(vec![(root, bindings),
                (declarations(&chosen, implementation), vec![]), (declarations(&decoy, other), vec![])],
                vec![app.clone(), chosen.clone(), decoy.clone()], ScalarPreparationInputs { target_layout }).unwrap()
        };
        let valid = prepare(program, release, reader);
        let build = analyze_scalar_build(&valid);
        assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).expect("resolved imported owner transport").to_text();
        if let Some(out) = std::env::var_os("WOSY_CHECKED_IMPORTED_RELEASE_IR_DIR") {
            std::fs::write(std::path::PathBuf::from(out).join(format!("{target}-project.ll")), ir).unwrap();
        }
        let valid_with_reader = prepare(&later, reader, release);
        let build = analyze_scalar_build(&valid_with_reader);
        assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
        emit_scalar_build_project_llvm(&build).expect("a same-named unselected release cannot consume the owner");
        let invalid = prepare(&later, release, reader);
        let build = analyze_scalar_build(&invalid);
        assert!(build.diagnostics().iter().any(|d| d.code == "B0003"), "{target}: {:?}", build.diagnostics());
    }
}

#[test]
fn local_checked_release_reuses_the_exact_owner_selected_at_borrow() {
    use wosy_compiler::emit_scalar_build_single_module_llvm;

    let program = r#"%%start
u8(u64, bool) selected = fn(count, choose) {
    u8[count] first;
    u8[count] second;
    first[1] = 7;
    second[1] = 9;
    *!u8 view = if (choose) { &!first[1] } else { &!second[1] };
    u8 old = *view;
    core.free(view);
    old
};
if (selected(4,true) != 7 || selected(4,false) != 9) { core.system_panic(); };
%%end"#;
    let descendant = program.replace(
        "    *!u8 view = if (choose) { &!first[1] } else { &!second[1] };",
        "    *!u8 parent = null;
    if (choose) { parent = &!first[1]; } else { parent = &!second[1]; };
    *u8 view = &(*parent);",
    );
    let descendant_expression = program.replace("*!u8 view = if", "*!u8 parent = if")
        .replace("    u8 old = *view;", "    *u8 view = &(*parent);
    u8 old = *view;");
    assert_ne!(descendant_expression, program);
    let live_child = descendant.replace("    core.free(view);
    old", "    core.free(view);
    old + *view");
    assert_ne!(live_child, descendant);
    assert_ne!(descendant, program);
    for (target, layout) in [("native64", ScalarTargetLayout::NATIVE64), ("wasm32", ScalarTargetLayout::WASM32)] {
        let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
        for (text, transport, output) in [
            (program, "retire.selected_owner", "WOSY_CHECKED_LOCAL_RELEASE_IR_DIR"),
            (descendant.as_str(), "retire.lexical_owner", "WOSY_CHECKED_DESCENDANT_RELEASE_IR_DIR"),
            (descendant_expression.as_str(), "retire.selected_owner", "WOSY_CHECKED_DESCENDANT_EXPR_IR_DIR"),
        ] {
            let parsed = parse_source(source.clone(), text.to_owned(), &[]);
            assert!(parsed.diagnostics.is_empty(), "{target}: {:?}", parsed.diagnostics);
            let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
            let prepared = prepare_scalar_project(vec![(declarations, vec![])], vec![source.clone()],
                ScalarPreparationInputs { target_layout: layout }).unwrap();
            let result = analyze_scalar_build(&prepared);
            assert!(result.diagnostics().is_empty(), "{target}: {:?}", result.diagnostics());
            let single = emit_scalar_build_single_module_llvm(&result).expect("direct selected standalone").to_text();
            let project = emit_scalar_build_project_llvm(&result).expect("direct selected project").to_text();
            for (route, ir) in [("standalone", single), ("project", project)] {
                assert!(ir.contains(transport), "{target} {route}: {ir}");
                assert!(!ir.contains("core_effect_target"), "{target} {route} recomputed a checked projection");
                if let Some(out) = std::env::var_os(output) {
                    std::fs::write(std::path::PathBuf::from(&out).join(format!("{target}-{route}.ll")), ir).unwrap();
                }
            }
        }
        let parsed = parse_source(source.clone(), live_child.clone(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{target}: {:?}", parsed.diagnostics);
        let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        let prepared = prepare_scalar_project(vec![(declarations, vec![])], vec![source],
            ScalarPreparationInputs { target_layout: layout }).unwrap();
        let result = analyze_scalar_build(&prepared);
        assert!(result.diagnostics().iter().any(|d| d.code == "B0003"),
            "{target}: {:?}", result.diagnostics());
    }
}
#[test]
fn a_shared_peer_is_ordered_against_each_retirement_of_its_exact_owner() {
    let valid = r#"%%start
u8(*u8, *u8, *u8, *u8) read_and_dispose = fn(first, a, second, b) {
    u8 left = *a;
    core.free(first);
    u8 right = *b;
    core.free(second);
    left + right
};
u8(u64) prepare_value = fn(count) {
    u8[count] left;
    u8[count] right;
    left[0] = 7;
    right[0] = 12;
    *u8 a = &left[0];
    *u8 b = &right[0];
    read_and_dispose(a, a, b, b)
};
if (prepare_value(4) != 19) { core.system_panic(); };
%%end"#;
    let late = valid.replace("    left + right", "    left + right + *a - 7");
    let same = valid.replace("read_and_dispose(a, a, b, b)", "read_and_dispose(a, a, a, b)");
    let swapped = valid.replace("read_and_dispose(a, a, b, b)", "read_and_dispose(a, b, b, a)");
    let branched = valid.replace(
        "u8(*u8, *u8, *u8, *u8) read_and_dispose = fn(first, a, second, b) {",
        "u8(*u8, *u8, *u8, *u8, bool) read_and_dispose = fn(first, a, second, b, branch) {",
    ).replace("    core.free(first);", "    if (branch) { core.free(first); } else { core.free(first); };")
        .replace("read_and_dispose(a, a, b, b)", "read_and_dispose(a, a, b, b, count == 4)");
    for (layout, target) in [(ScalarTargetLayout::NATIVE64, "native64"), (ScalarTargetLayout::WASM32, "wasm32")] {
        let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
        let prepare = |program: &str| {
            let parsed = parse_source(source.clone(), program.into(), &[]);
            assert!(parsed.diagnostics.is_empty(), "{target}: {:?}", parsed.diagnostics);
            let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
            prepare_scalar_project(vec![(declarations, vec![])], vec![source.clone()],
                ScalarPreparationInputs { target_layout: layout }).unwrap()
        };
        for (name, program) in [("sequential", valid), ("conditional", branched.as_str())] {
            let prepared = prepare(program);
            let result = analyze_scalar_build(&prepared);
            assert!(result.diagnostics().is_empty(), "{target} {name}: {:?}", result.diagnostics());
            let single = wosy_compiler::emit_scalar_build_single_module_llvm(&result).expect("single multi-release").to_text();
            let project = emit_scalar_build_project_llvm(&result).expect("project multi-release").to_text();
            if let Some(out) = std::env::var_os("WOSY_CHECKED_MULTI_OWNER_RELEASE_IR_DIR") {
                for (route, ir) in [("standalone", single), ("project", project)] {
                    std::fs::write(std::path::PathBuf::from(&out).join(format!("{name}-{target}-{route}.ll")), ir).unwrap();
                }
            }
        }
        for bad in [&late, &same, &swapped] {
            let prepared = prepare(bad);
            let result = analyze_scalar_build(&prepared);
            assert!(result.diagnostics().iter().any(|d| d.code == "B0003"), "{target}: {:?}", result.diagnostics());
        }
    }
}

#[test]
fn shared_read_order_is_proven_at_either_conditional_or_recursive_call() {
    let wrapper = r#"%%start
u8(*u8, *u8) read_then_release = fn(releaser, reader) {
    u8 seen = *reader;
    core.free(releaser);
    seen
};
u8(*u8, *u8, u64) wrapped = fn(reader, releaser, remaining) {
    if (remaining == 0) {
        read_then_release(releaser, reader)
    } else {
        read_then_release(releaser, reader)
    }
};
u8(u64) prepare_value = fn(count) {
    u8[count] values;
    values[0] = 7;
    *u8 view = &values[0];
    wrapped(view, view, count)
};
if (prepare_value(2) != 7) { core.system_panic(); };
%%end"#;
    let recursive = wrapper.replace(
        "    } else {
        read_then_release(releaser, reader)
",
        "    } else {
        wrapped(reader, releaser, remaining - 1)
",
    );
    let late = recursive.replace(
        "        read_then_release(releaser, reader)
",
        "        u8 seen = read_then_release(releaser, reader);
        seen + *reader - 7
",
    );
    assert_ne!(recursive, wrapper);
    assert_ne!(late, recursive);
    for (layout, target) in [(ScalarTargetLayout::NATIVE64, "native64"), (ScalarTargetLayout::WASM32, "wasm32")] {
        let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
        let prepare = |program: &str| {
            let parsed = parse_source(source.clone(), program.into(), &[]);
            assert!(parsed.diagnostics.is_empty(), "{target}: {:?}", parsed.diagnostics);
            let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
            prepare_scalar_project(vec![(declarations, vec![])], vec![source.clone()],
                ScalarPreparationInputs { target_layout: layout }).unwrap()
        };
        for (name, program) in [("conditional", wrapper), ("recursive", recursive.as_str())] {
            let prepared = prepare(program);
            let checked = analyze_scalar_build(&prepared);
            assert!(checked.diagnostics().is_empty(), "{target} {name}: {:?}", checked.diagnostics());
            let single = wosy_compiler::emit_scalar_build_single_module_llvm(&checked).expect("single branch forwarded owner").to_text();
            let project = emit_scalar_build_project_llvm(&checked).expect("project branch forwarded owner").to_text();
            if let Some(out) = std::env::var_os("WOSY_CHECKED_BRANCHED_PEER_RELEASE_IR_DIR") {
                for (route, ir) in [("standalone", single), ("project", project)] {
                    std::fs::write(std::path::PathBuf::from(&out).join(format!("{name}-{target}-{route}.ll")), ir).unwrap();
                }
            }
        }
        let prepared = prepare(&late);
        let checked = analyze_scalar_build(&prepared);
        assert!(checked.diagnostics().iter().any(|d| d.code == "B0003"), "{target}: {:?}", checked.diagnostics());
    }
}

#[test]
fn shared_peer_read_proof_admits_exact_independent_local_scalar_assignment() {
    let wrapper = r#"%%start
u8(*u8, *u8) read_then_release = fn(releaser, reader) {
    u8 seen = 0;
    seen = *reader;
    core.free(releaser);
    seen
};
u8(*u8, *u8, u64) wrapped = fn(reader, releaser, remaining) {
    if (remaining == 0) {
        read_then_release(releaser, reader)
    } else {
        read_then_release(releaser, reader)
    }
};
u8(u64) prepare_value = fn(count) {
    u8[count] values;
    values[0] = 7;
    *u8 view = &values[0];
    wrapped(view, view, count)
};
if (prepare_value(2) != 7) { core.system_panic(); };
%%end"#;
    let recursive = wrapper.replace(
        "    } else {
        read_then_release(releaser, reader)
",
        "    } else {
        wrapped(reader, releaser, remaining - 1)
",
    );
    let late = recursive.replace(
        "    seen = *reader;\n    core.free(releaser);",
        "    core.free(releaser);\n    seen = *reader;",
    );
    assert_ne!(late, recursive);
    let separate_late = recursive.replace(
        "        read_then_release(releaser, reader)
",
        "        u8 seen = read_then_release(releaser, reader);
        seen + *reader - 7
",
    );
    assert_ne!(recursive, wrapper);
    assert_ne!(separate_late, recursive);
    for (layout, target) in [(ScalarTargetLayout::NATIVE64, "native64"), (ScalarTargetLayout::WASM32, "wasm32")] {
        let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
        let prepare = |program: &str| {
            let parsed = parse_source(source.clone(), program.into(), &[]);
            assert!(parsed.diagnostics.is_empty(), "{target}: {:?}", parsed.diagnostics);
            let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
            prepare_scalar_project(vec![(declarations, vec![])], vec![source.clone()],
                ScalarPreparationInputs { target_layout: layout }).unwrap()
        };
        for (name, program) in [("conditional", wrapper), ("recursive", recursive.as_str())] {
            let prepared = prepare(program);
            let checked = analyze_scalar_build(&prepared);
            assert!(checked.diagnostics().is_empty(), "{target} {name}: {:?}", checked.diagnostics());
            let single = wosy_compiler::emit_scalar_build_single_module_llvm(&checked).expect("single branch forwarded owner").to_text();
            let project = emit_scalar_build_project_llvm(&checked).expect("project branch forwarded owner").to_text();
            if let Some(out) = std::env::var_os("WOSY_CHECKED_LOCAL_ASSIGN_PEER_RELEASE_IR_DIR") {
                for (route, ir) in [("standalone", single), ("project", project)] {
                    std::fs::write(std::path::PathBuf::from(&out).join(format!("{name}-{target}-{route}.ll")), ir).unwrap();
                }
            }
        }
        for rejected in [&late, &separate_late] {
            let prepared = prepare(rejected);
            let checked = analyze_scalar_build(&prepared);
            assert!(checked.diagnostics().iter().any(|d| d.code == "B0003"), "{target}: {:?}", checked.diagnostics());
        }
    }
}
#[test]
fn exact_shared_owner_can_retire_on_either_mutually_exclusive_formal() {
    let program = r#"%%start
unit(*u8, *u8, bool) retire_once = fn(left, right, choose) {
    if (choose) {
        core.free(left);
    } else {
        core.free(right);
    };
};
unit(u64, bool) prepare_value = fn(count, choose) {
    u8[count] values;
    values[0] = 7;
    *u8 view = &values[0];
    retire_once(view, view, choose);
};
unit(*u8, *u8, bool, bool) retire_tree = fn(left, right, first, second) {
    if (first) {
        if (second) { core.free(left); } else { core.free(right); };
    } else {
        if (second) { core.free(right); } else { core.free(left); };
    };
};
unit(u64, bool, bool) prepare_tree = fn(count, first, second) {
    u8[count] values;
    values[0] = 7;
    *u8 view = &values[0];
    retire_tree(view, view, first, second);
};
prepare_value(2, true);
prepare_value(2, false);
prepare_tree(2, true, true);
prepare_tree(2, true, false);
prepare_tree(2, false, true);
prepare_tree(2, false, false);
unit(*u8, *u8) retire_by_read = fn(left, right) {
    if (*left == 7) { core.free(right); } else { core.free(left); };
};
unit(u64, u8) prepare_read = fn(count, value) {
    u8[count] values;
    values[0] = value;
    *u8 view = &values[0];
    retire_by_read(view, view);
};
prepare_read(2, 7);
prepare_read(2, 11);
unit(*u8, *u8, bool) retire_with_samples = fn(left, right, first) {
    u8 sample = *left;
    if (first) {
        u8 branch_sample = *right;
        if (sample == branch_sample) { core.free(right); } else { core.free(left); };
    } else {
        if (sample == 7) { core.free(left); } else { core.free(right); };
    };
};
unit(u64, u8, bool) prepare_samples = fn(count, value, first) {
    u8[count] values;
    values[0] = value;
    *u8 view = &values[0];
    retire_with_samples(view, view, first);
};
prepare_samples(2, 7, true);
prepare_samples(2, 7, false);
prepare_samples(2, 11, false);
%%end"#;
    for (target, target_layout) in [
        ("native64", ScalarTargetLayout::NATIVE64),
        ("wasm32", ScalarTargetLayout::WASM32),
    ] {
        let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), program.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{target}: {:?}", parsed.diagnostics);
        let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        let typed = prepare_scalar_project(vec![(declarations, vec![])], vec![source],
            ScalarPreparationInputs { target_layout }).expect("typed program");
        let result = analyze_scalar_build(&typed);
        assert!(result.diagnostics().is_empty(), "{target}: {:?}", result.diagnostics());
        let standalone = wosy_compiler::emit_scalar_build_single_module_llvm(&result)
            .expect("standalone retirement emission").to_text();
        let project = emit_scalar_build_project_llvm(&result)
            .expect("project retirement emission").to_text();
        if let Some(out) = std::env::var_os("WOSY_EXCLUSIVE_FORMAL_PAIR_IR_DIR") {
            for (route, ir) in [("standalone", standalone), ("project", project)] {
                std::fs::write(std::path::PathBuf::from(&out).join(format!("{target}-{route}.ll")), ir).unwrap();
            }
        }
    }
}

#[test]
fn imported_retirement_keeps_the_shared_owner_across_the_declared_boundary() {
    let source = |path: &str| SourceIdentity::new(
        "project".into(), "package".into(), path.into(), "r1".into(),
    );
    let app = source("src/main.w");
    let callee = source("src/retire.w");
    let library = r#"%%start
unit(*u8, *u8, bool) retire = fn(left, right, choose) {
    if (choose) { core.free(left); } else { core.free(right); };
};
%%end"#;
    let program = r#"%%start
selected = namespace package "src/retire.w";
unit(u64, bool) run = fn(count, choose) {
    u8[count] values;
    values[0] = 7;
    *u8 view = &values[0];
    selected.retire(view, view, choose);
};
run(2, true);
run(2, false);
%%end"#;
    let declarations = |identity: &SourceIdentity, text: &str| {
        let parsed = parse_source(identity.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{identity:?}: {:?}", parsed.diagnostics);
        derive_scalar_declarations_from_cst(parsed.result.canonical_cst())
    };
    for (target, target_layout) in [
        ("native64", ScalarTargetLayout::NATIVE64),
        ("wasm32", ScalarTargetLayout::WASM32),
    ] {
        let root = declarations(&app, program);
        let namespace = root.namespaces().next().expect("selected retirement provider");
        let bindings = vec![ScalarNamespaceBinding {
            binding: namespace.binding.clone(), target: callee.clone(), span: namespace.span,
        }];
        let typed = prepare_scalar_project(
            vec![(root, bindings), (declarations(&callee, library), vec![])],
            vec![app.clone(), callee.clone()], ScalarPreparationInputs { target_layout },
        ).expect("typed cross-module program");
        let build = analyze_scalar_build(&typed);
        assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).expect("imported choice retirement").to_text();
        if let Some(out) = std::env::var_os("WOSY_IMPORTED_FORMAL_PAIR_IR_DIR") {
            std::fs::write(std::path::PathBuf::from(out).join(format!("{target}-project.ll")), ir).unwrap();
        }
    }
}
