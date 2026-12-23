use std::{env,fs};
use wosy_compiler::{parse_source,derive_scalar_declarations_from_cst,prepare_scalar_project,ScalarPreparationInputs,ScalarTargetLayout,analyze_scalar_build,emit_scalar_build_project_llvm};
use wosy_syntax::SourceIdentity;

// Observe public API boundaries from the ordinary Rust test-thread default. Never
// set stack size. Keep parse results out of scope before project preparation,
// as in the test's declarations() helper.
fn run() {
    let args:Vec<_>=env::args().collect();
    let text=fs::read_to_string(&args[1]).unwrap();
    let app=SourceIdentity::new("lab".into(),"workbench".into(),args[2].clone(),"sample-r1".into());
    let layout=if args[3]=="native"{ScalarTargetLayout::NATIVE64}else{assert_eq!(args[3],"wasm");ScalarTargetLayout::WASM32};
    let decl={
        eprintln!("enter parse");
        let parsed=parse_source(app.clone(),text,&[]);
        assert!(parsed.diagnostics.is_empty(),"{:?}",parsed.diagnostics);
        eprintln!("parsed; enter declarations");
        let decl=derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        eprintln!("derived; dispose parsed input");
        decl
    };
    eprintln!("enter prepare");
    let prepared=prepare_scalar_project(vec![(decl,Vec::new())],vec![app],ScalarPreparationInputs{target_layout:layout}).unwrap_or_else(|e|panic!("{:?}",e.diagnostics));
    eprintln!("enter analyze");
    let build=analyze_scalar_build(&prepared);
    assert!(build.diagnostics().is_empty(),"{:?}",build.diagnostics());
    eprintln!("enter emit");
    let module=emit_scalar_build_project_llvm(&build).unwrap();
    eprintln!("enter text");
    let ir=module.to_text();
    eprintln!("emitted {} bytes; dispose",ir.len());
}
fn main(){assert!(env::var_os("RUST_MIN_STACK").is_none());std::thread::spawn(run).join().unwrap();}
