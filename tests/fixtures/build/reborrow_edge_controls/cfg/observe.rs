use std::{env, fs};
use wosy_compiler::{derive_scalar_program_with_layout, parse_source, ScalarItem, ScalarTargetLayout};
use wosy_syntax::SourceIdentity;

fn main() {
    let args: Vec<_> = env::args().collect();
    let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    let text = fs::read_to_string(&args[1]).unwrap();
    let parsed = parse_source(source, text, &[]);
    assert!(parsed.diagnostics.is_empty());
    let layout = match args[2].as_str() {
        "native" => ScalarTargetLayout::NATIVE64,
        "wasm" => ScalarTargetLayout::WASM32,
        _ => panic!("unknown target"),
    };
    let checked = derive_scalar_program_with_layout(&parsed.result, layout);
    let f = checked.program.items.iter().find_map(|i| match i {
        ScalarItem::Function(f) if f.name == "inspect" => Some(f),
        _ => None,
    }).expect("inspect function");
    println!("{}", serde_json::to_string(&serde_json::json!({
        "diagnostics": checked.diagnostics.iter().map(|x| (&x.code, &x.message)).collect::<Vec<_>>(),
        "cfg": f.reference_cfg,
    })).unwrap());
}
