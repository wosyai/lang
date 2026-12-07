#![cfg(all(target_os = "linux", feature = "internal-checker"))]

use std::fs;
use std::path::Path;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

const BIN: &str = env!("CARGO_BIN_EXE_wosy");

fn wosy(root: &Path, args: &[&str]) -> Output {
    let binary = std::env::var_os("WOSY_CHECK_FIXTURE_CLI").unwrap_or_else(|| BIN.into());
    Command::new(binary).current_dir(root).env("NO_COLOR", "1").args(args).output().unwrap()
}

#[test]
fn check_error_limit_policy_is_visible_and_exclusive() {
    let help = wosy(Path::new("."), &["check", "--help"]);
    assert!(help.status.success());
    let help = String::from_utf8_lossy(&help.stdout);
    assert!(help.contains("--max-errors") && help.contains("--all-errors") && help.contains("default: 1"));
    let conflict = wosy(Path::new("."), &["check", "--all-errors", "--max-errors", "1"]);
    assert_eq!(conflict.status.code(), Some(2));
    let diagnostic = String::from_utf8_lossy(&conflict.stderr);
    assert!(diagnostic.contains("--max-errors") && diagnostic.contains("--all-errors"));
}

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let dir = std::env::temp_dir().join(format!(
            "wosy-check-cap-{}-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed),
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos(),
        ));
        fs::create_dir(&dir).unwrap();
        Self(dir)
    }

    fn package(&self, relative: &str, layout: &str, profile: &str, extra: &str, source: &str) {
        let root = self.0.join(relative);
        let name = if relative.is_empty() { "app" } else { relative };
        fs::create_dir_all(root.join("src")).unwrap();
        fs::write(root.join("src/main.w"), source).unwrap();
        fs::write(root.join("wosy.toml"), format!(r#"
[package]
name = "{name}"
default_target = "app"
source_root = "src"
[comments]
categories = []
[builders]
[runners]
[targets.app]
root = "src/main.w"
default_profile = "{profile}"
[targets.app.artifacts.main]
artifact = "RuntimeStdio"
[targets.app.artifacts.main.profiles.{profile}]
backend = "llvm"
output = "{layout}"
builder = "never"
run_runner = "never"
[targets.app.profiles.{profile}]
main_artifact = "main"
{extra}
"#)).unwrap();
    }

    fn run(&self, flags: &[&str]) -> Output {
        let mut args = vec!["check"];
        args.extend_from_slice(flags);
        let result = wosy(&self.0, &args);
        assert!(!self.0.join(".wosy/artifacts").exists(), "Check must not build");
        result
    }

    fn output(&self) -> PathBuf { self.0.join(".wosy/outputs/check") }

    fn clear(&self) { fs::remove_dir_all(self.output()).unwrap(); }
}

impl Drop for Fixture {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

fn require(label: &str, code: u8, path: &str) -> String {
    format!(r#"core.require(false, {{ .stdout = "{label}"; .stderr = "[{label}]"; .code = {code}; .files = [{{ .path = "{path}"; .text = "{label}"; }}]; }});"#)
}

fn assert_terminal(output: &Output, code: i32, stdout: &[u8], stderr: &[u8]) {
    assert_eq!(output.status.code(), Some(code), "{output:?}");
    assert_eq!(output.stdout, stdout, "{output:?}");
    assert_eq!(output.stderr, stderr, "{output:?}");
}

#[test]
fn check_cap_process_publishes_only_selected_original_paths() {
    for layout in ["native", "wasm-wasip1"] {
        for scope in ["--main-flow-only", "--declared-package"] {
            let project = Fixture::new();
            let source = format!("%%start\n{}\n{}\n%%end", require("first", 0, "first.txt"), require("second", 19, "second.txt"));
            project.package("", layout, "dev", "", &source);

            for invalid in ["0", "99999999999999999999999999999999999999999"] {
                let output = project.run(&[scope, "--max-errors", invalid]);
                assert_eq!(output.status.code(), Some(2));
                assert!(output.stdout.is_empty() && !project.output().exists());
                assert!(String::from_utf8_lossy(&output.stderr).contains("invalid value"));
            }
            let incumbent = project.run(&[scope, "--all-errors"]);
            assert_terminal(&incumbent, 19, b"firstsecond", b"[first][second]");
            assert_eq!(fs::read(project.output().join("first.txt")).unwrap(), b"first");
            assert_eq!(fs::read(project.output().join("second.txt")).unwrap(), b"second");
            project.clear();

            let default = project.run(&[scope]);
            assert_terminal(&default, 0, b"first", b"[first]");
            assert_eq!(fs::read(project.output().join("first.txt")).unwrap(), b"first");
            assert!(!project.output().join("second.txt").exists());
            project.clear();

            let one = project.run(&[scope, "--max-errors", "1"]);
            assert_terminal(&one, 0, b"first", b"[first]");
            assert_eq!(fs::read(project.output().join("first.txt")).unwrap(), b"first");
            assert!(!project.output().join("second.txt").exists());
            project.clear();
            for cap in ["2", "3"] {
                assert_terminal(&project.run(&[scope, "--max-errors", cap]), 19, &incumbent.stdout, &incumbent.stderr);
                assert_eq!(fs::read(project.output().join("first.txt")).unwrap(), b"first");
                assert_eq!(fs::read(project.output().join("second.txt")).unwrap(), b"second");
                project.clear();
            }
        }
    }
}

#[test]
fn check_cap_process_preflights_later_packages_and_outputs_atomically() {
    for (layout, other) in [("native", "wasm-wasip1"), ("wasm-wasip1", "native")] {
        for scope in ["--main-flow-only", "--declared-package"] {
            let project = Fixture::new();
            project.package("", layout, "dev", "[dependencies.a]\npath = \"a\"\n[dependencies.b]\npath = \"b\"",
                "%%start core.require(true, { .stdout = \"\"; .stderr = \"\"; .code = 0; .files = []; }); %%end");
            project.package("a", other, "own", "", &format!("%%start {} %%end", require("a", 7, "same.txt")));
            project.package("b", layout, "own", "", &format!("%%start {} %%end", require("b", 8, "same.txt")));
            assert_terminal(&project.run(&[scope, "--max-errors", "2"]), 0, b"", b"");
            assert!(!project.output().exists());
            assert_terminal(&project.run(&[scope, "--dependencies", "--max-errors", "1"]), 7, b"a", b"[a]");
            assert_eq!(fs::read(project.output().join("same.txt")).unwrap(), b"a");
            project.clear();

            let conflict = project.run(&[scope, "--dependencies", "--max-errors", "2"]);
            assert_terminal(&conflict, 2, b"", b"wosy: check: result requires unsupported output; no result published\n");
            assert!(!project.output().exists());

            fs::write(project.0.join("b/src/main.w"), "%%start u8 bad = true; %%end").unwrap();
            let invalid = project.run(&[scope, "--dependencies", "--max-errors", "1"]);
            assert_eq!(invalid.status.code(), Some(2), "{invalid:?}");
            assert!(invalid.stdout.is_empty() && !project.output().exists());
            assert!(String::from_utf8_lossy(&invalid.stderr).contains("b::src/main.w"), "{invalid:?}");
        }
    }
}

#[test]
fn check_cap_process_keeps_late_formal_analysis_and_never_falls_back() {
    for layout in ["native", "wasm-wasip1"] {
        for scope in ["--main-flow-only", "--declared-package"] {
            let project = Fixture::new();
            let first = require("first", 0, "first.txt");
            let source = format!(r#"%%start
                unit(u8) consume = fn(charged) {{
                    if (charged == 1) {{ core.context.credit = core.context.credit - 1; }}
                    else {{ core.context.credit = core.context.credit - 1; }};
                }};
                unit() entry = fn {{
                    u8 core.context.credit = 3;
                    {first}
                    consume(1);
                }};
                proof debit for consume(cost) -> (null) where (cost <= 1)
                    ensures (core.context.credit == core.old(core.context.credit) - 1) {{}}
                entry();
            %%end"#);
            project.package("", layout, "dev", "", &source);
            assert_terminal(&project.run(&[scope, "--max-errors", "1"]), 0, b"first", b"[first]");
            assert_eq!(fs::read(project.output().join("first.txt")).unwrap(), b"first");
            project.clear();

            fs::write(project.0.join("src/main.w"), source.replace("credit = core.context.credit - 1", "credit = core.context.credit - 0")).unwrap();
            let refuted = project.run(&[scope, "--max-errors", "1"]);
            assert_eq!(refuted.status.code(), Some(1), "{refuted:?}");
            assert!(refuted.stdout.is_empty() && !project.output().exists());
            let diagnostic = String::from_utf8_lossy(&refuted.stderr);
            assert!(diagnostic.contains("proof obligation failed") && diagnostic.contains("explicit call entry: cost = 1")
                && diagnostic.contains("contextual value at entry: 3; at exit: 3") && !diagnostic.contains("[first]"), "{diagnostic}");

            // The completed call's exact Boolean selects only the reached
            // branch, and has not executed a call visitor for the RHS.
            let composed = format!(r#"%%start
                bool(bool, i8) choose = fn(flag, entry) {{
                    core.require(entry != 3, {{ .stdout = "producer"; .stderr = ""; .code = 0; .files = []; }});
                    if (flag) {{ true }} else {{ false }}
                }};
                bool initialized = true;
                bool ready = choose(initialized, 3);
                i8 status = if (ready || false) {{
                    core.require(false, {{ .stdout = "yes"; .stderr = ""; .code = 5; .files = []; }}); 7
                }} else {{
                    core.require(false, {{ .stdout = "no"; .stderr = ""; .code = 6; .files = []; }}); 8
                }};
                core.require(status < 7, {{ .stdout = "after"; .stderr = ""; .code = status; .files = []; }});
            %%end"#);
            fs::write(project.0.join("src/main.w"), &composed).unwrap();
            assert_terminal(&project.run(&[scope, "--max-errors", "8"]), 5, b"produceryesafter", b"");
            let opposite = composed.replace("bool initialized = true", "bool initialized = false");
            fs::write(project.0.join("src/main.w"), &opposite).unwrap();
            assert_terminal(&project.run(&[scope, "--max-errors", "8"]), 6, b"producernoafter", b"");
            let live = opposite.replace("ready || false", "ready || choose(false, 3)");
            fs::write(project.0.join("src/main.w"), live).unwrap();
            assert_terminal(&project.run(&[scope, "--max-errors", "8"]), 6, b"producerproducernoafter", b"");
            assert_terminal(&project.run(&[scope, "--all-errors"]), 6, b"producerproducernoafter", b"");
        }
    }
}

#[test]
fn check_cap_process_keeps_original_two_owner_contextual_proof_after_cutoff() {
    for layout in ["native", "wasm-wasip1"] {
        for scope in ["--main-flow-only", "--declared-package"] {
            let project = Fixture::new();
            let root = format!(
                r#"%%start
                    lib = namespace app "credit.w";
                    unit() entry = fn {{
                        u8 core.context.credit = 3;
                        {}
                        lib.relay();
                        {}
                    }};
                    entry();
                %%end"#,
                require("first", 0, "first.txt"),
                require("second", 76, "second.txt"),
            );
            let provider = r#"%%start
                unit() consume = fn { core.context.credit = core.context.credit - 1; };
                unit() relay = fn { consume(); };
                proof debit for consume() -> (null)
                    ensures (core.context.credit == core.old(core.context.credit) - 1) {}
            %%end"#;
            project.package("", layout, "dev", "", &root);
            let credit = project.0.join("src/credit.w");
            fs::write(&credit, provider).unwrap();
            let old = project.run(&[scope, "--all-errors"]);
            assert_terminal(&old, 76, b"firstsecond", b"[first][second]");
            let first = fs::read(project.output().join("first.txt")).unwrap();
            let second = fs::read(project.output().join("second.txt")).unwrap();
            project.clear();

            assert_terminal(&project.run(&[scope, "--max-errors", "1"]), 0, b"first", b"[first]");
            assert_eq!(fs::read(project.output().join("first.txt")).unwrap(), first);
            assert!(!project.output().join("second.txt").exists());
            project.clear();

            for cap in ["2", "3"] {
                assert_terminal(&project.run(&[scope, "--max-errors", cap]), 76, &old.stdout, &old.stderr);
                assert_eq!(fs::read(project.output().join("first.txt")).unwrap(), first);
                assert_eq!(fs::read(project.output().join("second.txt")).unwrap(), second);
                project.clear();
            }

            let wrong = provider.replace("credit = core.context.credit - 1", "credit = core.context.credit - 0");
            fs::write(&credit, wrong).unwrap();
            let old = project.run(&[scope, "--all-errors"]);
            let capped = project.run(&[scope, "--max-errors", "1"]);
            assert_terminal(&old, 1, b"", &capped.stderr);
            assert_terminal(&capped, 1, b"", &old.stderr);
            let diagnostic = String::from_utf8_lossy(&capped.stderr);
            assert!(diagnostic.contains("proof obligation failed") && diagnostic.contains("credit.w")
                && diagnostic.contains("lib.relay()") && diagnostic.contains("consume()"), "{diagnostic}");
            assert!(!project.output().exists());
        }
    }
}

#[test]
fn check_cap_process_finishes_independent_two_owner_contextual_dependency() {
    for (layout, other) in [("native", "wasm-wasip1"), ("wasm-wasip1", "native")] {
        for scope in ["--main-flow-only", "--declared-package"] {
            let project = Fixture::new();
            let root = format!("%%start {} %%end", require("app", 0, "app.txt"));
            project.package("", layout, "dev", "[dependencies.lib]\npath = \"lib\"", &root);
            let dependent = format!(
                r#"%%start
                    ledger = namespace lib "credit.w";
                    unit() entry = fn {{
                        u8 core.context.credit = 3;
                        {}
                        ledger.relay();
                        {}
                    }};
                    entry();
                %%end"#,
                require("one", 76, "one.txt"),
                require("two", 77, "two.txt"),
            );
            let provider = r#"%%start
                unit() consume = fn { core.context.credit = core.context.credit - 1; };
                unit() relay = fn { consume(); };
                proof debit for consume() -> (null)
                    ensures (core.context.credit == core.old(core.context.credit) - 1) {}
            %%end"#;
            project.package("lib", other, "own", "", &dependent);
            let credit = project.0.join("lib/src/credit.w");
            fs::write(&credit, provider).unwrap();
            let old = project.run(&[scope, "--dependencies", "--all-errors"]);
            assert_terminal(&old, 76, b"apponetwo", b"[app][one][two]");
            project.clear();
            for (cap, status, stdout, stderr, paths) in [
                ("1", 0, "app", "[app]", &["app"][..]),
                ("2", 76, "appone", "[app][one]", &["app", "one"][..]),
                ("4", 76, "apponetwo", "[app][one][two]", &["app", "one", "two"][..]),
            ] {
                let bounded = project.run(&[scope, "--dependencies", "--max-errors", cap]);
                assert_terminal(&bounded, status, stdout.as_bytes(), stderr.as_bytes());
                for name in ["app", "one", "two"] {
                    let file = project.output().join(format!("{name}.txt"));
                    if paths.contains(&name) {
                        assert_eq!(fs::read(file).unwrap(), name.as_bytes());
                    } else {
                        assert!(!file.exists(), "unselected output {name}");
                    }
                }
                assert!(!project.0.join("lib/.wosy/outputs/check").exists());
                project.clear();
            }

            // Proof refutation stays visible at zero dependency quota,
            // but must not erase the independent selected app path.
            let refuted_provider = provider.replace("credit = core.context.credit - 1", "credit = core.context.credit - 0");
            fs::write(&credit, refuted_provider).unwrap();
            let legacy_refuted = project.run(&[scope, "--dependencies", "--all-errors"]);
            assert_eq!(legacy_refuted.status.code(), Some(1), "{legacy_refuted:?}");
            assert_eq!(legacy_refuted.stdout, b"app");
            project.clear();
            for cap in ["1", "4"] {
                let bounded = project.run(&[scope, "--dependencies", "--max-errors", cap]);
                let expected_stderr = if cap == "1" { b"[app]".as_slice() } else { &legacy_refuted.stderr };
                assert_terminal(&bounded, 1, b"app", expected_stderr);
                let diagnostic = String::from_utf8_lossy(&legacy_refuted.stderr);
                assert!(diagnostic.contains("proof obligation failed") && diagnostic.contains("lib::src/credit.w")
                    && diagnostic.contains("ledger.relay()") && diagnostic.contains("consume()"), "{diagnostic}");
                assert_eq!(fs::read(project.output().join("app.txt")).unwrap(), b"app");
                assert!(!project.output().join("one.txt").exists() && !project.output().join("two.txt").exists());
                project.clear();
            }

            // Uncovered execution must veto the whole publication, not
            // disappear as a zero-budget dependency with no failures.
            fs::write(&credit, provider.replace("%%end", "relay(); %%end")).unwrap();
            let unsupported = project.run(&[scope, "--dependencies", "--max-errors", "1"]);
            assert_terminal(&unsupported, 2, b"", b"wosy: check: unsupported analysis; no result published\n");
            assert!(!project.output().exists());
        }
    }
}

#[test]
fn check_cap_process_keeps_mixed_contextual_header_encounter_order() {
    for layout in ["native", "wasm-wasip1"] {
        for scope in ["--main-flow-only", "--declared-package"] {
            for scalar_first in [false, true] {
                let project = Fixture::new();
                let calls = if scalar_first { "u8 scored = score(4); entry();" }
                    else { "entry(); u8 scored = score(4);" };
                let root = format!(r#"%%start
                    lib = namespace app "credit.w";
                    unit() entry = fn {{
                        u8 core.context.credit = 3;
                        lib.spend();
                    }};
                    u8(u8) score = fn(value) {{ value }};
                    proof scalar_value for score(input) -> (out) where (input == 4) ensures (out == 3) {{}}
                    {}
                    {calls}
                    core.require(scored == 3, {{ .stdout = "second"; .stderr = "[second]"; .code = 19;
                        .files = [{{ .path = "second.txt"; .text = "second"; }}]; }});
                    %%end"#, require("first", 0, "first.txt"));
                let provider = r#"%%start
                    unit() drain = fn { core.context.credit = core.context.credit - 1; };
                    unit() consume = fn { core.context.credit = core.context.credit - 1; };
                    unit() spend = fn { consume(); drain(); };
                    proof drain_goal for drain() -> (null)
                        ensures (core.context.credit == core.old(core.context.credit) - 0) {}
                    proof debit_goal for consume() -> (null)
                        ensures (core.context.credit == core.old(core.context.credit) - 0) {}
                %%end"#;
                project.package("", layout, "dev", "", &root);
                let credit = project.0.join("src/credit.w");
                fs::write(&credit, provider).unwrap();
                let old = project.run(&[scope, "--all-errors"]);
                assert_eq!(old.status.code(), Some(19), "{old:?}");
                assert_eq!(old.stdout, b"firstsecond");
                let first_file = fs::read(project.output().join("first.txt")).unwrap();
                let second_file = fs::read(project.output().join("second.txt")).unwrap();
                project.clear();

                let capped = project.run(&[scope, "--max-errors", "1"]);
                assert_eq!(capped.status.code(), Some(1), "{capped:?}");
                assert_eq!(capped.stdout, b"first");
                assert_eq!(capped.stderr, b"[first]");
                let diagnostic = String::from_utf8_lossy(&old.stderr);
                let first = diagnostic.find("contextual value at entry: 3; at exit: 2").unwrap();
                let second = diagnostic.find("contextual value at entry: 2; at exit: 1").unwrap();
                let scalar = diagnostic.find("call returned 4").unwrap();
                assert!(first < second && if scalar_first { scalar < first } else { second < scalar });
                assert_eq!(fs::read(project.output().join("first.txt")).unwrap(), first_file);
                assert!(!project.output().join("second.txt").exists());
                project.clear();

                assert_terminal(&project.run(&[scope, "--max-errors", "5"]), 19, &old.stdout, &old.stderr);
                assert_eq!(fs::read(project.output().join("first.txt")).unwrap(), first_file);
                assert_eq!(fs::read(project.output().join("second.txt")).unwrap(), second_file);
                project.clear();

                let proved = provider.replace("- 0) {}", "- 1) {}");
                assert_ne!(proved, provider);
                fs::write(&credit, proved).unwrap();
                let only_scalar = project.run(&[scope, "--max-errors", "3"]);
                assert_eq!(only_scalar.status.code(), Some(19), "{only_scalar:?}");
                assert_eq!(only_scalar.stdout, b"firstsecond");
                let scalar_diagnostic = String::from_utf8_lossy(&only_scalar.stderr);
                assert!(scalar_diagnostic.contains("call returned 4")
                    && !scalar_diagnostic.contains("contextual value at entry:"));
                project.clear();

                // Removing an edge cannot silently declare the second
                // requested theorem observed or substitute another call.
                fs::write(&credit, provider.replace("consume(); drain();", "consume(); consume();")).unwrap();
                assert_terminal(&project.run(&[scope, "--max-errors", "1"]), 2, b"",
                    b"wosy: check: unsupported analysis; no result published\n");
                assert!(!project.output().exists());
            }
        }
    }
}

#[test]
fn check_cap_process_preserves_exact_mixed_literal_inequality() {
    for layout in ["native", "wasm-wasip1"] {
        for scope in ["--main-flow-only", "--declared-package"] {
            for (predicate, refuted) in [("out > 3", false), ("out > 4", true), ("out != 4", true)] {
                let project = Fixture::new();
                let root = format!(r#"%%start
                    lib = namespace app "credit.w";
                    unit() entry = fn {{ u8 core.context.credit = 3; lib.spend(); }};
                    u8(u8) score = fn(value) {{ value }};
                    proof scalar_value for score(input) -> (out) where (input == 4) ensures ({predicate}) {{}}
                    {}
                    entry();
                    u8 scored = score(4);
                    core.require(scored == 5, {{ .stdout = "second"; .stderr = "[second]"; .code = 19;
                        .files = [{{ .path = "second.txt"; .text = "second"; }}]; }});
                %%end"#, require("first", 0, "first.txt"));
                let provider = r#"%%start
                    unit() consume = fn { core.context.credit = core.context.credit - 1; };
                    unit() spend = fn { consume(); };
                    proof debit_goal for consume() -> (null)
                        ensures (core.context.credit == core.old(core.context.credit) - 1) {}
                %%end"#;
                project.package("", layout, "dev", "", &root);
                fs::write(project.0.join("src/credit.w"), provider).unwrap();
                let old = project.run(&[scope, "--all-errors"]);
                assert_eq!(old.status.code(), Some(19), "{old:?}");
                assert_eq!(old.stdout, b"firstsecond");
                let expected = old.stderr.strip_prefix(b"[first][second]").unwrap();
                let text = String::from_utf8_lossy(expected);
                if refuted {
                    assert!(text.contains(predicate) && text.contains("call returned 4"), "{text}");
                } else {
                    assert!(text.is_empty());
                }
                project.clear();
                assert_terminal(&project.run(&[scope, "--max-errors", "1"]), i32::from(refuted), b"first", b"[first]");
                assert_eq!(fs::read(project.output().join("first.txt")).unwrap(), b"first");
                assert!(!project.output().join("second.txt").exists());
                project.clear();
                assert_terminal(&project.run(&[scope, "--max-errors", "3"]), 19, &old.stdout, &old.stderr);
                assert_eq!(fs::read(project.output().join("first.txt")).unwrap(), b"first");
                assert_eq!(fs::read(project.output().join("second.txt")).unwrap(), b"second");
            }
        }
    }
}

#[test]
fn check_cap_process_preserves_original_direct_qualified_contextual_leaf() {
    for layout in ["native", "wasm-wasip1"] {
        for scope in ["--main-flow-only", "--declared-package"] {
            let project = Fixture::new();
            let root = format!(r#"%%start
                lib = namespace app "credit.w";
                unit() entry = fn {{ u8 core.context.credit = 3; lib.consume(); }};
                u8(u8) score = fn(value) {{ value }};
                proof scalar_value for score(input) -> (out) where (input == 4) ensures (out > 3) {{}}
                {}
                entry();
                u8 scored = score(4);
                core.require(scored == 5, {{ .stdout = "second"; .stderr = "[second]"; .code = 19;
                    .files = [{{ .path = "second.txt"; .text = "second"; }}]; }});
                %%end"#, require("first", 0, "first.txt"));
            let provider = r#"%%start
                unit() consume = fn { core.context.credit = core.context.credit - 1; };
                proof debit_goal for consume() -> (null)
                    ensures (core.context.credit == core.old(core.context.credit) - 1) {}
            %%end"#;
            project.package("", layout, "dev", "", &root);
            let credit = project.0.join("src/credit.w");
            for refuted in [false, true] {
                let source = if refuted { provider.replace("- 1) {}", "- 0) {}") } else { provider.to_owned() };
                fs::write(&credit, source).unwrap();
                let old = project.run(&[scope, "--all-errors"]);
                assert_eq!(old.status.code(), Some(19), "{old:?}");
                assert_eq!(old.stdout, b"firstsecond");
                let expected_diagnostics = old.stderr.strip_prefix(b"[first][second]").unwrap();
                let diagnostic = String::from_utf8_lossy(expected_diagnostics);
                if refuted {
                    assert!(diagnostic.contains("src/credit.w") && diagnostic.contains("lib.consume()")
                        && diagnostic.contains("contextual value at entry: 3; at exit: 2"), "{diagnostic}");
                } else {
                    assert!(diagnostic.is_empty());
                }
                project.clear();

                assert_terminal(&project.run(&[scope, "--max-errors", "1"]), i32::from(refuted), b"first", b"[first]");
                assert_eq!(fs::read(project.output().join("first.txt")).unwrap(), b"first");
                assert!(!project.output().join("second.txt").exists());
                project.clear();

                assert_terminal(&project.run(&[scope, "--max-errors", "3"]), 19, &old.stdout, &old.stderr);
                assert_eq!(fs::read(project.output().join("second.txt")).unwrap(), b"second");
                project.clear();
            }
        }
    }
}

#[test]
fn check_cap_process_preserves_the_existing_binary_entry_comparison() {
    for layout in ["native", "wasm-wasip1"] {
        for scope in ["--main-flow-only", "--declared-package"] {
            for refuted in [false, true] {
                let project = Fixture::new();
                // This is the original signed binary Check proof from
                // check_main_flow.py, with an independent early authored path.
                let invocation = if refuted {
                    "i16 answer = choose(4, 8); i16 other = choose(3, 9);"
                } else { "i16 answer = choose(2, -3);" };
                let source = format!(r#"%%start
                    i16(i16, i16) choose = fn(left, right) {{ if (right < 0) {{ left }} else {{ right }} }};
                    proof identity for choose(entry, selector) -> (out)
                        where (entry >= -5) ensures (out == core.old(entry)) {{}}
                    {}
                    {invocation}
                    {}
                    %%end"#,
                    require("first", 0, "first.txt"),
                    require("second", 19, "second.txt"));
                project.package("", layout, "dev", "", &source);
                let old = project.run(&[scope, "--all-errors"]);
                assert_eq!(old.status.code(), Some(19), "{old:?}");
                assert_eq!(old.stdout, b"firstsecond");
                let original_diagnostics = old.stderr.strip_prefix(b"[first][second]").unwrap();
                let diagnostic = String::from_utf8_lossy(original_diagnostics);
                if refuted {
                    assert_eq!(diagnostic.matches("proof obligation failed").count(), 2);
                    assert!(diagnostic.contains("out == core.old(entry)")
                        && diagnostic.contains("choose(4, 8)") && diagnostic.contains("choose(3, 9)"));
                    assert!(diagnostic.find("call returned 8").unwrap() < diagnostic.find("call returned 9").unwrap());
                } else {
                    assert!(diagnostic.is_empty());
                }
                project.clear();

                assert_terminal(&project.run(&[scope, "--max-errors", "1"]), i32::from(refuted), b"first", b"[first]");
                assert_eq!(fs::read(project.output().join("first.txt")).unwrap(), b"first");
                assert!(!project.output().join("second.txt").exists());
                project.clear();

                let first_formal = diagnostic.match_indices("error: proof obligation failed").nth(1)
                    .map_or(original_diagnostics, |(second, _)| &original_diagnostics[..second]);
                let mut crossed = b"[first][second]".to_vec();
                crossed.extend(first_formal);
                assert_terminal(&project.run(&[scope, "--max-errors", "3"]), 19, &old.stdout, &crossed);
                assert_eq!(fs::read(project.output().join("second.txt")).unwrap(), b"second");
                project.clear();
                assert_terminal(&project.run(&[scope, "--max-errors", "4"]), 19, &old.stdout, &old.stderr);
                project.clear();

                let proof_only = source.replace(&require("first", 0, "first.txt"), "")
                    .replace(&require("second", 19, "second.txt"), "");
                fs::write(project.0.join("src/main.w"), proof_only).unwrap();
                let complete = project.run(&[scope, "--all-errors"]);
                assert_eq!(complete.status.code(), Some(i32::from(refuted)), "{complete:?}");
                assert_eq!(complete.stdout, b"");
                let proof_only_text = String::from_utf8_lossy(&complete.stderr);
                assert_eq!(proof_only_text.matches("error: proof obligation failed").count(), if refuted { 2 } else { 0 });
                let first = proof_only_text.match_indices("error: proof obligation failed").nth(1)
                    .map_or(complete.stderr.as_slice(), |(second, _)| &complete.stderr[..second]);
                assert_terminal(&project.run(&[scope]), i32::from(refuted), b"", first);
                assert_terminal(&project.run(&[scope, "--max-errors", "1"]), i32::from(refuted), b"", first);
                assert_terminal(&project.run(&[scope, "--max-errors", "2"]), i32::from(refuted), b"", &complete.stderr);
                assert!(!project.output().exists());
            }
        }
    }
}

#[test]
fn check_cap_process_preserves_the_existing_declared_dormant_fallback_proof() {
    for layout in ["native", "wasm-wasip1"] {
        for scope in ["--main-flow-only", "--declared-package"] {
            for proof in ["out != 7", "out >= 0"] {
                for early in [false, true] {
                    let project = Fixture::new();
                    let first = if early { require("first", 0, "first.txt") } else { String::new() };
                    let source = format!(r#"%%start
                        i16(i16, i16) choose = fn(left, right) {{ if (right < 0) {{ left }} else {{ right }} }};
                        proof identity for choose(entry, selector) -> (out)
                            where (entry >= -5) ensures (out == core.old(entry)) {{}}
                        {first}
                        i16 answer = choose(2, -3);
                        %%end"#);
                    let dormant = format!(r#"%%start
                        u8(u8) fallback = fn(value) {{ value }};
                        proof every_return for fallback(entry) -> (out) ensures ({proof}) {{}}
                        {}
                        %%end"#, require("must not emit", 71, "must-not-create.txt"));
                    project.package("", layout, "dev", "", &source);
                    let deferred_owner = project.0.join("src/fallback.w");
                    fs::write(&deferred_owner, &dormant).unwrap();
                    let old = project.run(&[scope, "--all-errors"]);
                    let refuted = scope == "--declared-package" && proof == "out != 7";
                    let expected = if early { b"first".as_slice() } else { b"".as_slice() };
                    assert_eq!(old.status.code(), Some(i32::from(refuted)), "{old:?}");
                    assert_eq!(old.stdout, expected);
                    let diagnostic = String::from_utf8_lossy(&old.stderr);
                    if refuted {
                        assert_eq!(diagnostic.matches("proof obligation failed").count(), 1);
                        for expected in ["src/fallback.w", "out != 7", "unused function checked symbolically", "symbolic call can return 7"] {
                            assert!(diagnostic.contains(expected), "{diagnostic}");
                        }
                    } else {
                        assert_eq!(old.stderr, if early { b"[first]".as_slice() } else { b"".as_slice() });
                    }
                    if early { project.clear(); }
                    let limited = project.run(&[scope, "--max-errors", "1"]);
                    let selected_stderr = if early { b"[first]".as_slice() } else { &old.stderr };
                    assert_terminal(&limited, i32::from(refuted), &old.stdout, selected_stderr);
                    if early {
                        assert_eq!(fs::read(project.output().join("first.txt")).unwrap(), b"first");
                        assert!(!project.output().join("must-not-create.txt").exists());
                    } else {
                        assert!(!project.output().exists());
                    }
                    if !early && refuted {
                        // A typed initializer in an inspected dormant
                        // source remains nonexecuting. Do not use its 8
                        // as the theorem witness instead of symbolic 7.
                        fs::write(&deferred_owner, dormant.replace("%%end", "u8 staged = fallback(8); %%end")).unwrap();
                        let old = project.run(&[scope, "--all-errors"]);
                        assert_eq!(old.status.code(), Some(1), "{old:?}");
                        assert!(String::from_utf8_lossy(&old.stderr).contains("symbolic call can return 7"));
                        assert_terminal(&project.run(&[scope, "--max-errors", "1"]), 1, b"", &old.stderr);
                        assert!(!project.output().exists());

                        // A lexical reference in the same inspected source
                        // does not execute without a selected caller root.
                        fs::write(&deferred_owner, dormant.replace("%%end", "u8() caller = fn { fallback(8) }; %%end")).unwrap();
                        let old = project.run(&[scope, "--all-errors"]);
                        assert_eq!(old.status.code(), Some(1), "{old:?}");
                        assert!(String::from_utf8_lossy(&old.stderr).contains("symbolic call can return 7"));
                        assert_terminal(&project.run(&[scope, "--max-errors", "1"]), 1, b"", &old.stderr);
                        assert_terminal(&project.run(&["--main-flow-only", "--max-errors", "1"]), 0, b"", b"");
                        assert!(!project.output().exists());

                        // A different dormant callable owns an authored
                        // directive and can reach the lexical caller.
                        // The inspection-only exception must now refuse.
                        let rooted = format!("u8() caller = fn {{ fallback(8) }}; u8() independent = fn {{ {} caller() }}; %%end",
                            require("independent", 73, "independent.txt"));
                        fs::write(&deferred_owner, dormant.replace("%%end", &rooted)).unwrap();
                        assert_terminal(&project.run(&[scope, "--max-errors", "1"]), 2, b"",
                            b"wosy: check: unsupported analysis; no result published
");
                        assert!(!project.output().exists());
                    }
                }
            }
        }
    }
}

#[test]
fn exact_integer_helper_uses_the_same_checker_with_or_without_reporting_cap() {
    let component = include_str!("../../../stdlib/src/checked_access.w");
    let helper = component.strip_suffix("%%end\n").expect("linked component fence");
    let direct_call = format!("{helper}check_index_in_extent(1, 3);\n%%end");
    // This negative is an ordinary arithmetic assertion, not a memory
    // access or an execution of either helper's runtime panic branch.
    let pure_refutation = r#"%%start
        unit(u64,u64) compare = fn(left,right) {
            bool less = left < right;
            core.require(!less, {.stdout="";.stderr="pure relation was refuted";.code=67;.files=[];});
        };
        compare(1,3);
    %%end"#;
    for layout in ["native", "wasm-wasip1"] {
        let valid = Fixture::new();
        valid.package("", layout, "dev", "", &direct_call);
        let refuted = Fixture::new();
        refuted.package("", layout, "dev", "", pure_refutation);
        for mode in [&["--main-flow-only"][..], &["--main-flow-only", "--all-errors"][..]] {
            assert_terminal(&valid.run(mode), 0, b"", b"");
            assert_terminal(&refuted.run(mode), 67, b"", b"pure relation was refuted");
        }
    }
}

#[test]
fn check_cap_stops_after_an_authored_path_before_a_real_qualified_call() {
    let main=r#"%%start
        core.require(false,{.stdout="";.stderr="early ordinary path";.code=82;.files=[];});
        library = namespace app "library.w";
        u8 observed = library.echo(3);
        core.require(observed==4,{.stdout="";.stderr="later actual return";.code=83;.files=[];});
    %%end"#;
    let source=r#"%%start
        u8(u8) echo=fn(value){if(value<4){value}else{7}};
        proof live for echo(entry) -> (out) where (entry==3) ensures (out==3) {}
    %%end"#;
    for layout in ["native","wasm-wasip1"] {
        let fixture=Fixture::new();
        fixture.package("",layout,"dev","",main);
        fs::write(fixture.0.join("src/library.w"),source).unwrap();
        for scope in ["--declared-package","--main-flow-only"] {
            assert_terminal(&fixture.run(&[scope]),82,b"",b"early ordinary path");
            assert_terminal(&fixture.run(&[scope,"--max-errors","2"]),82,b"",b"early ordinary pathlater actual return");
            assert_terminal(&fixture.run(&[scope,"--all-errors"]),82,b"",b"early ordinary pathlater actual return");
        }
    }
}


#[test]
fn check_exact_ranked_scalar_initializer_reports_both_reached_requirements() {
    let source=r#"%%start
        i32 keyboard=2048;
        i32(i32,i32) scan=fn(i,buttons){
            if(i<12){
                i32 a=if(i==10){core.require(i<11,{.stdout="";.stderr="ten";.code=71;.files=[];});2}else{0};
                i32 v=if((keyboard&(1<<i))!=0){core.require(i>=0&&i<12,{.stdout="";.stderr="eleven";.code=72;.files=[];});1}else{0};
                scan(i+1,buttons|a|v)
            }else{buttons}
        };
        i32() sample=fn{scan(0,0)};
        i32 observed=sample();
    %%end"#;
    let invalid=source.replace("core.require(i<11,","core.require(i<10,")
        .replace("core.require(i>=0&&i<12,","core.require(i>=0&&i<11,");
    for layout in ["native","wasm-wasip1"] {
        let fixture=Fixture::new();
        fixture.package("",layout,"dev","",source);
        for scope in ["--declared-package","--main-flow-only"] {
            for mode in [vec![scope],vec![scope,"--max-errors","2"],vec![scope,"--all-errors"]] {
                assert_terminal(&fixture.run(&mode),0,b"",b"");
            }
        }
        fixture.package("",layout,"dev","",&invalid);
        for scope in ["--declared-package","--main-flow-only"] {
            assert_terminal(&fixture.run(&[scope]),71,b"",b"ten");
            assert_terminal(&fixture.run(&[scope,"--max-errors","2"]),71,b"",b"teneleven");
            assert_terminal(&fixture.run(&[scope,"--all-errors"]),71,b"",b"teneleven");
        }
        // Two authored calls to the same declaration are two contexts,
        // not a merged receipt or an independent unused function.
        let repeated = invalid.replace("i32 observed=sample();",
            "i32 first=sample(); i32 observed=sample();");
        assert_ne!(repeated,invalid);
        fixture.package("",layout,"dev","",&repeated);
        for scope in ["--main-flow-only","--declared-package"] {
            assert_terminal(&fixture.run(&[scope]),71,b"",b"ten");
            assert_terminal(&fixture.run(&[scope,"--max-errors","3"]),71,b"",b"teneleventen");
            assert_terminal(&fixture.run(&[scope,"--all-errors"]),71,b"",b"teneleventeneleven");
        }
        let shared = invalid.replace("i32 observed=sample();",
            "i32() alternate=fn{scan(11,0)}; i32 first=sample(); i32 observed=alternate();");
        assert_ne!(shared,invalid);
        fixture.package("",layout,"dev","",&shared);
        for scope in ["--main-flow-only","--declared-package"] {
            assert_terminal(&fixture.run(&[scope]),71,b"",b"ten");
            assert_terminal(&fixture.run(&[scope,"--max-errors","2"]),71,b"",b"teneleven");
            assert_terminal(&fixture.run(&[scope,"--all-errors"]),71,b"",b"teneleveneleven");
        }
        let early = r#"core.require(false,{.stdout="";.stderr="early";.code=70;.files=[];});"#;
        let with_earlier = invalid.replace("i32 observed=sample();",
            &format!("{early}\ni32 observed=sample();"));
        fixture.package("",layout,"dev","",&with_earlier);
        for scope in ["--declared-package","--main-flow-only"] {
            assert_terminal(&fixture.run(&[scope]),70,b"",b"early");
            assert_terminal(&fixture.run(&[scope,"--max-errors","2"]),70,b"",b"earlyten");
            assert_terminal(&fixture.run(&[scope,"--all-errors"]),70,b"",b"earlyteneleven");
        }
        let detached = r#"
            unit(i32) detached=fn(input){
                core.require(input>=0,{.stdout="";.stderr="detached";.code=73;.files=[];});
            };"#;
        let with_dormant = invalid.replace("%%end",&format!("{detached}\n%%end"));
        let conditional = with_dormant.replace("i32() sample=fn{scan(0,0)};",
            "i32() sample=fn{if(false){detached(1);};scan(0,0)};");
        assert_ne!(conditional,with_dormant);
        fixture.package("",layout,"dev","",&conditional);
        assert_terminal(&fixture.run(&["--main-flow-only","--max-errors","3"]),71,b"",b"teneleven");
        assert_terminal(&fixture.run(&["--declared-package","--max-errors","3"]),71,b"",b"tenelevendetached");
        assert_terminal(&fixture.run(&["--declared-package","--all-errors"]),71,b"",b"tenelevendetached");
        fixture.package("",layout,"dev","",&with_dormant);
        for mode in [vec!["--all-errors"],vec!["--max-errors","3"]] {
            let mut main=vec!["--main-flow-only"]; main.extend(mode.iter().copied());
            let mut full=vec!["--declared-package"]; full.extend(mode.iter().copied());
            assert_terminal(&fixture.run(&main),71,b"",b"teneleven");
            assert_terminal(&fixture.run(&full),71,b"",b"tenelevendetached");
        }
    }
}

#[test]
fn check_ranked_actual_callback_keeps_typed_argument_and_selected_declaration() {
    let source=r#"%%start
        unit(i32) checked=fn(value){
            if(value<12){
                core.require(value>=0&&value<11,{.stdout="";.stderr="callback";.code=73;.files=[];});
                checked(value+1);
            };
        };
        unit(i32) sibling=fn(value){
            core.require(value<10,{.stdout="";.stderr="sibling";.code=74;.files=[];});
        };
        unit((unit(i32)),i32) relay=fn(op,value){op(value);};
        i32() sample=fn{relay(checked,10);7};
        i32 observed=sample();
        core.require(observed==7,{.stdout="";.stderr="return";.code=76;.files=[];});
    %%end"#;
    for layout in ["native","wasm-wasip1"] {
        let fixture=Fixture::new();
        for (text,code,diagnostic) in [
            (source.replace("value<11","value<12"),0,&b""[..]),
            (source.to_owned(),73,&b"callback"[..]),
            (source.replace("relay(checked,10)","relay(sibling,10);relay(checked,10)"),74,&b"siblingcallback"[..]),
        ] {
            fixture.package("",layout,"dev","",&text);
            assert_terminal(&fixture.run(&["--main-flow-only","--all-errors"]),code,b"",diagnostic);
        }
        // A real sibling call does not justify closing a dormant callback:
        // its declaration was not consumed at this initializer occurrence.
        let valid=source.replace("value<11","value<12");
        fixture.package("",layout,"dev","",&valid);
        assert_terminal(&fixture.run(&["--declared-package","--all-errors"]),74,b"",b"sibling");
        let complete=valid.replace("relay(checked,10)","relay(sibling,9);relay(checked,10)");
        fixture.package("",layout,"dev","",&complete);
        assert_terminal(&fixture.run(&["--declared-package"]),0,b"",b"");
        assert_terminal(&fixture.run(&["--declared-package","--all-errors"]),0,b"",b"");

        // An unconsumed value escape cannot borrow the initialized callback
        // input from the otherwise identical successful invocation.
        let escaped=complete.replace("i32 observed=sample();",
            "unit(i32) alias=checked; i32 observed=sample(); alias(-1);");
        fixture.package("",layout,"dev","",&escaped);
        assert!(!fixture.run(&["--declared-package","--all-errors"]).status.success());
    }
}

#[test]
fn check_ranked_initializer_ignores_no_independent_closed_relay_obligations() {
    let app=r#"%%start
        i32(i32) scan=fn(i){
            if(i<12){
                core.require(i>=0&&i<12,{.stdout="";.stderr="rank";.code=71;.files=[];});
                scan(i+1)
            }else{i}
        };
        i32() sample=fn{scan(0)};
        i32 observed=sample();
        core.require(observed==12,{.stdout="";.stderr="startup";.code=72;.files=[];});
        unit(i32) separate=fn(value){
            core.require(value<8,{.stdout="";.stderr="separate";.code=73;.files=[];});
        };
        unit((unit(i32)),i32) relay=fn(op,value){op(value);};
        unit() unrelated=fn{relay(separate,7);}; unrelated();
    %%end"#;
    for layout in ["native","wasm-wasip1"] {
        let fixture=Fixture::new();
        fixture.package("",layout,"dev","",app);
        assert_terminal(&fixture.run(&["--main-flow-only","--all-errors"]),0,b"",b"");
        assert_terminal(&fixture.run(&["--declared-package"]),0,b"",b"");
        assert_terminal(&fixture.run(&["--declared-package","--all-errors"]),0,b"",b"");

        let false_independent=app.replace("relay(separate,7)","relay(separate,8)");
        fixture.package("",layout,"dev","",&false_independent);
        assert_terminal(&fixture.run(&["--main-flow-only","--all-errors"]),73,b"",b"separate");
        assert_terminal(&fixture.run(&["--declared-package"]),73,b"",b"separate");
        assert_terminal(&fixture.run(&["--declared-package","--all-errors"]),73,b"",b"separate");

        if layout=="wasm-wasip1" {
            let manifest=format!("{DEV_EXPORTS}browser_entry = \"separate\"\n");
            fixture.package("",layout,"dev",&manifest,app);
            assert_terminal(&fixture.run(&["--main-flow-only","--all-errors"]),0,b"",b"");
            assert_terminal(&fixture.run(&["--declared-package","--all-errors"]),73,b"",b"separate");
        }

        let escaped=app.replace("%%end","unit(i32) alias=separate; alias(8); %%end");
        fixture.package("",layout,"dev","",&escaped);
        assert!(!fixture.run(&["--declared-package","--all-errors"]).status.success());
    }
}

#[test]
fn check_ranked_call_crosses_a_completed_source_namespace_not_a_host_boundary() {
    let app=r#"%%start
        library = namespace app "library.w";
        i32() sample=fn{library.run(0)};
        i32 observed=sample();
        core.require(observed==12,{.stdout="";.stderr="app";.code=72;.files=[];});
    %%end"#;
    let library=r#"%%start
        i32(i32) _walk=fn(i){
            if(i<12){
                core.require(i>=0&&i<12,{.stdout="";.stderr="library";.code=71;.files=[];});
                _walk(i+1)
            }else{i}
        };
        i32(i32) run=fn(i){_walk(i)};
    %%end"#;
    for layout in ["native","wasm-wasip1"] {
        let fixture=Fixture::new();
        fixture.package("",layout,"dev","",app);
        let file=fixture.0.join("src/library.w");
        fs::write(&file,library).unwrap();
        for scope in ["--main-flow-only","--declared-package"] {
            for mode in [vec![scope],vec![scope,"--all-errors"]] {
                assert_terminal(&fixture.run(&mode),0,b"",b"");
            }
        }
        let bad=library.replace("i>=0&&i<12","i>=0&&i<11");
        fs::write(&file,bad).unwrap();
        for scope in ["--main-flow-only","--declared-package"] {
            for mode in [vec![scope],vec![scope,"--all-errors"]] {
                assert_terminal(&fixture.run(&mode),71,b"",b"library");
            }
        }

        let independent=library.replace("%%end",r#"
            unit(i32) unused=fn(v){
                core.require(v<0,{.stdout="";.stderr="unused";.code=73;.files=[];});
            };
        %%end"#);
        fs::write(&file,independent).unwrap();
        assert_terminal(&fixture.run(&["--main-flow-only","--all-errors"]),0,b"",b"");
        assert_terminal(&fixture.run(&["--declared-package","--all-errors"]),73,b"",b"unused");
    }
}

#[test]
fn check_ranked_qualified_initializer_keeps_the_original_deep_source_authority() {
    let app=r#"%%start
        middle = namespace app "middle.w";
        i32 observed=middle.seed();
        core.require(observed==12,{.stdout="";.stderr="app";.code=72;.files=[];});
    %%end"#;
    let middle=r#"%%start
        deep = namespace app "deep.w";
        i32() seed=fn{deep.run(0)};
        i32(i32) passthrough=fn(input){deep.run(input)};
    %%end"#;
    let deep=r#"%%start
        i32(i32) _walk=fn(i){
            if(i<12){
                core.require(i>=0&&i<12,{.stdout="";.stderr="deep";.code=71;.files=[];});
                _walk(i+1)
            }else{i}
        };
        i32(i32) run=fn(i){_walk(i)};
    %%end"#;
    for layout in ["native","wasm-wasip1"] {
        let fixture=Fixture::new();
        fixture.package("",layout,"dev","",app);
        let file=fixture.0.join("src/deep.w");
        let middle_file=fixture.0.join("src/middle.w");
        let closed_middle=middle.replace("i32(i32) passthrough=fn(input){deep.run(input)};","");
        fs::write(&middle_file,&closed_middle).unwrap();
        fs::write(&file,deep).unwrap();
        for scope in ["--main-flow-only","--declared-package"] {
            assert_terminal(&fixture.run(&[scope]),0,b"",b"");
            assert_terminal(&fixture.run(&[scope,"--all-errors"]),0,b"",b"");
        }
        fs::write(&file,deep.replace("i>=0&&i<12","i>=0&&i<11")).unwrap();
        for scope in ["--main-flow-only","--declared-package"] {
            assert_terminal(&fixture.run(&[scope]),71,b"",b"deep");
            assert_terminal(&fixture.run(&[scope,"--all-errors"]),71,b"",b"deep");
        }
        if layout=="wasm-wasip1" {
            // The host can enter with values not supplied by seed().
            let extended=app.replace("%%end","i32(i32) exposed=fn(input){middle.passthrough(input)}; %%end");
            let manifest=format!("{DEV_EXPORTS}entry = \"exposed\"\n");
            fixture.package("",layout,"dev",&manifest,&extended);
            fs::write(&middle_file,middle).unwrap();
            fs::write(&file,deep).unwrap();
            assert_terminal(&fixture.run(&["--main-flow-only","--all-errors"]),0,b"",b"");
            assert_terminal(&fixture.run(&["--declared-package"]),71,b"",b"deep");
            for (floor,code,first,all) in [
                (-2,71,&b"deep"[..],&b"deepdeep"[..]),
                (-1,71,&b"deep"[..],&b"deep"[..]),
                (0,0,&b""[..],&b""[..]),
            ] {
                let guarded=extended.replace("middle.passthrough(input)",&format!(
                    "if(input>={floor}){{middle.passthrough(input)}}else{{input}}"));
                fixture.package("",layout,"dev",&manifest,&guarded);
                fs::write(&middle_file,middle).unwrap();
                fs::write(&file,deep).unwrap();
                assert_terminal(&fixture.run(&["--main-flow-only","--all-errors"]),0,b"",b"");
                assert_terminal(&fixture.run(&["--declared-package"]),code,b"",first);
                assert_terminal(&fixture.run(&["--declared-package","--max-errors","2"]),code,b"",all);
                assert_terminal(&fixture.run(&["--declared-package","--all-errors"]),code,b"",all);
            }
        }
    }
}

#[test]
fn check_ranked_initializer_and_independent_entry_keep_the_same_typed_nonunit_stride() {
    let app=r#"%%start
        middle = namespace app "middle.w";
        i32 observed=middle.seed();
        core.require(observed==12,{.stdout="";.stderr="app";.code=72;.files=[];});
    %%end"#;
    let middle=r#"%%start
        deep = namespace app "deep.w";
        i32() seed=fn{deep.run(0)};
        i32(i32) passthrough=fn(input){deep.run(input)};
    %%end"#;
    let deep=r#"%%start
        i32(i32) _walk=fn(i){
            if(i<12){
                core.require(i>=0&&i<12,{.stdout="";.stderr="deep";.code=71;.files=[];});
                _walk(i+1)
            }else{i}
        };
        i32(i32) run=fn(i){_walk(i)};
    %%end"#;
    for layout in ["native","wasm-wasip1"] {
        let fixture=Fixture::new();
        for step in [2,3,7] {
            let worker=deep.replace("_walk(i+1)",&format!("_walk(i+{step})"));
            for seed in [0,12] {
                let result=if seed==12 {seed} else {((12+step-1)/step)*step};
                let root=app.replace("observed==12",&format!("observed=={result}"));
                let middle=middle.replace("deep.run(0)",&format!("deep.run({seed})"));
                let closed=middle.replace("i32(i32) passthrough=fn(input){deep.run(input)};","");
                fixture.package("",layout,"dev","",&root);
                fs::write(fixture.0.join("src/middle.w"),&closed).unwrap();
                fs::write(fixture.0.join("src/deep.w"),&worker).unwrap();
                for scope in ["--main-flow-only","--declared-package"] {
                    assert_terminal(&fixture.run(&[scope]),0,b"",b"");
                    assert_terminal(&fixture.run(&[scope,"--all-errors"]),0,b"",b"");
                }
                let wrong=root.replace(&format!("observed=={result}"),&format!("observed=={}",result+1));
                fs::write(fixture.0.join("src/main.w"),wrong).unwrap();
                assert_terminal(&fixture.run(&["--main-flow-only"]),72,b"",b"app");

                if layout=="wasm-wasip1" {
                    let manifest=format!("{DEV_EXPORTS}entry = \"exposed\"\n");
                    for floor in [0,-8] {
                        let entry=format!("i32(i32) exposed=fn(input){{if(input>={floor}){{middle.passthrough(input)}}else{{12}}}};");
                        let exported=root.replace("%%end",&format!("{entry} %%end"));
                        fixture.package("",layout,"dev",&manifest,&exported);
                        fs::write(fixture.0.join("src/middle.w"),&middle).unwrap();
                        assert_terminal(&fixture.run(&["--main-flow-only","--all-errors"]),0,b"",b"");
                        let (code,first,count)=if floor==0 {(0,&b""[..],0)}
                            else {(71,&b"deep"[..],(1+7/step) as usize)};
                        assert_terminal(&fixture.run(&["--declared-package"]),code,b"",first);
                        assert_terminal(&fixture.run(&["--declared-package","--all-errors"]),code,b"",
                            &b"deep".repeat(count));
                    }
                }
            }
        }
    }
}

#[test]
fn check_source_only_ranked_scalar_root_is_arbitrary_without_a_host_export() {
    let app = r#"%%start
        library = namespace app "library.w";
        i32 observed=library.seed();
        core.require(observed==12,{.stdout="";.stderr="startup";.code=72;.files=[];});
        i32(i32) detached=fn(input){if(input>=-1){library.run(input)}else{input}};
    %%end"#;
    let library = r#"%%start
        i32(i32) _walk=fn(i){
            if(i<12){
                core.require(i>=0&&i<12,{.stdout="";.stderr="deep";.code=71;.files=[];});
                _walk(i+1)
            }else{i}
        };
        i32(i32) run=fn(i){_walk(i)};
        i32() seed=fn{run(0)};
    %%end"#;
    for layout in ["native","wasm-wasip1"] {
        let fixture=Fixture::new();
        for operator in ["+"," +@ "] {
          let worker=library.replace("i+1",&format!("i{operator}2"));
          for (lower,code,stderr) in [(-1,71,&b"deep"[..]),(0,0,&b""[..])] {
            let source=app.replace("input>=-1",&format!("input>={lower}"));
            fixture.package("",layout,"dev","",&source);
            fs::write(fixture.0.join("src/library.w"),&worker).unwrap();
            assert_terminal(&fixture.run(&["--main-flow-only","--all-errors"]),0,b"",b"");
            assert_terminal(&fixture.run(&["--declared-package"]),code,b"",stderr);
            assert_terminal(&fixture.run(&["--declared-package","--all-errors"]),code,b"",stderr);
          }
          // Once the same wrapper has a real source caller, analyze the
          // supplied entry, not an invented second arbitrary origin.
          let used=app.replace("%%end",r#"
            i32() attached=fn{detached(0)};
            i32 actual=attached();
            core.require(actual==12,{.stdout="";.stderr="actual";.code=73;.files=[];});
          %%end"#);
          fixture.package("",layout,"dev","",&used);
          fs::write(fixture.0.join("src/library.w"),&worker).unwrap();
          for scope in ["--main-flow-only","--declared-package"] {
              assert_terminal(&fixture.run(&[scope]),0,b"",b"");
              assert_terminal(&fixture.run(&[scope,"--all-errors"]),0,b"",b"");
          }
          let real_counterexample=used.replace("detached(0)","detached(-1)")
              .replace("actual==12","actual==13");
          fs::write(fixture.0.join("src/main.w"),real_counterexample).unwrap();
          for scope in ["--main-flow-only","--declared-package"] {
              assert_terminal(&fixture.run(&[scope]),71,b"",b"deep");
              assert_terminal(&fixture.run(&[scope,"--all-errors"]),71,b"",b"deep");
          }
        }
    }
}

#[test]
fn check_ranked_explicit_wrapping_add_uses_only_proven_nonwrapping_edges() {
    let app=r#"%%start
        library = namespace app "library.w";
        i32 observed=library.seed();
        core.require(observed==14,{.stdout="";.stderr="result";.code=72;.files=[];});
    %%end"#;
    let library=r#"%%start
        i32(i32) _walk=fn(i){
            if(i<12){
                core.require(i>=0&&i<12,{.stdout="";.stderr="rank";.code=71;.files=[];});
                _walk(i+@7)
            }else{i}
        };
        i32() seed=fn{_walk(0)};
        i32(i32) run=fn(i){_walk(i)};
    %%end"#;
    for layout in ["native","wasm-wasip1"] {
        let fixture=Fixture::new();
        let closed=library.replace("i32(i32) run=fn(i){_walk(i)};","");
        let file=fixture.0.join("src/library.w");
        fixture.package("",layout,"dev","",app);
        fs::write(&file,&closed).unwrap();
        for scope in ["--main-flow-only","--declared-package"] {
            assert_terminal(&fixture.run(&[scope]),0,b"",b"");
            assert_terminal(&fixture.run(&[scope,"--all-errors"]),0,b"",b"");
        }
        let unsafe_rank=closed.replace("if(i<12)","if(i>=0&&i<2147483647)")
            .replace("i>=0&&i<12","i>=0&&i<2147483647").replace("_walk(0)","_walk(2147483646)");
        fs::write(&file,&unsafe_rank).unwrap();
        for scope in ["--main-flow-only","--declared-package"] {
            assert_terminal(&fixture.run(&[scope]),72,b"",b"result");
            assert_terminal(&fixture.run(&[scope,"--all-errors"]),72,b"",b"result");
        }
        let actual=app.replace("observed==14","observed==-2147483643");
        fs::write(fixture.0.join("src/main.w"),actual).unwrap();
        for scope in ["--main-flow-only","--declared-package"] {
            assert_terminal(&fixture.run(&[scope]),0,b"",b"");
            assert_terminal(&fixture.run(&[scope,"--all-errors"]),0,b"",b"");
        }
        // A closed successor still executes its own original require.
        let wrapped_with_output=unsafe_rank.replace("}else{i}",r#"}else{
            core.require(i>=0,{.stdout="";.stderr="closed wrap";.code=74;.files=[];});
            i
        }"#);
        fs::write(&file,wrapped_with_output).unwrap();
        for scope in ["--main-flow-only","--declared-package"] {
            assert_terminal(&fixture.run(&[scope]),74,b"",b"closed wrap");
            assert_terminal(&fixture.run(&[scope,"--all-errors"]),74,b"",b"closed wrap");
        }
        if layout=="wasm-wasip1" {
            let manifest=format!("{DEV_EXPORTS}entry = \"exposed\"\n");
            let host=app.replace("%%end",
                "i32(i32) exposed=fn(input){if(input>=-8){library.run(input)}else{14}}; %%end");
            fixture.package("",layout,"dev",&manifest,&host);
            fs::write(&file,library).unwrap();
            assert_terminal(&fixture.run(&["--main-flow-only","--all-errors"]),0,b"",b"");
            assert_terminal(&fixture.run(&["--declared-package"]),71,b"",b"rank");
            assert_terminal(&fixture.run(&["--declared-package","--all-errors"]),71,b"",b"rankrank");
        }
    }
}

#[test]
fn check_ranked_unsigned_fixed_widths_are_not_target_pointer_widths() {
    let app=r#"%%start
        library = namespace app "library.w";
        u32 observed=library.seed();
        core.require(observed==15,{.stdout="";.stderr="typed result";.code=72;.files=[];});
    %%end"#;
    let library=r#"%%start
        u32(u32) _walk=fn(i){
            if(i<12){
                core.require(i>=1&&i<12,{.stdout="";.stderr="typed rank";.code=71;.files=[];});
                _walk(i+@7)
            }else{i}
        };
        u32() seed=fn{_walk(1)};
    %%end"#;
    for layout in ["native","wasm-wasip1"] {
        let fixture=Fixture::new();
        for (ty,maximum) in [("u32",u32::MAX as u128),("u64",u64::MAX as u128),("u128",u128::MAX)] {
            let root=app.replace("u32",ty);
            let lib=library.replace("u32",ty);
            let file=fixture.0.join("src/library.w");
            fixture.package("",layout,"dev","",&root);
            fs::write(&file,&lib).unwrap();
            for scope in ["--main-flow-only","--declared-package"] {
                assert_terminal(&fixture.run(&[scope]),0,b"",b"");
                assert_terminal(&fixture.run(&[scope,"--all-errors"]),0,b"",b"");
            }
            fs::write(&file,lib.replace("_walk(1)","_walk(0)")).unwrap();
            fs::write(fixture.0.join("src/main.w"),root.replace("observed==15","observed==14")).unwrap();
            for scope in ["--main-flow-only","--declared-package"] {
                assert_terminal(&fixture.run(&[scope]),71,b"",b"typed rank");
                assert_terminal(&fixture.run(&[scope,"--all-errors"]),71,b"",b"typed rank");
            }
            // The same downstream ranked body was previously reached
            // from seed(1). An uncalled source wrapper may still supply
            // zero; only the declared-package check sees that context.
            let detached_provider=lib.replace("%%end",&format!("{ty}({ty}) run=fn(i){{_walk(i)}}; %%end"));
            for (guard,code,stderr) in [("input<=1",71,&b"typed rank"[..]),("input>=1",0,&b""[..])] {
                let detached=root.replace("%%end",&format!(
                    "{ty}({ty}) detached=fn(input){{if({guard}){{library.run(input)}}else{{15}}}}; %%end"));
                fs::write(fixture.0.join("src/main.w"),detached).unwrap();
                fs::write(&file,&detached_provider).unwrap();
                assert_terminal(&fixture.run(&["--main-flow-only","--all-errors"]),0,b"",b"");
                assert_terminal(&fixture.run(&["--declared-package"]),code,b"",stderr);
                assert_terminal(&fixture.run(&["--declared-package","--all-errors"]),code,b"",stderr);
            }
            let wrapped=lib.replace("if(i<12)",&format!("if(i>100&&i<{maximum})"))
                .replace("i>=1&&i<12",&format!("i>100&&i<{maximum}"))
                .replace("_walk(1)",&format!("_walk({})",maximum-1));
            fs::write(&file,wrapped).unwrap();
            for (claim,code,stderr) in [(5,0,&b""[..]),(6,72,&b"typed result"[..])] {
                fs::write(fixture.0.join("src/main.w"),root.replace("observed==15",&format!("observed=={claim}"))).unwrap();
                for scope in ["--main-flow-only","--declared-package"] {
                    assert_terminal(&fixture.run(&[scope]),code,b"",stderr);
                    assert_terminal(&fixture.run(&[scope,"--all-errors"]),code,b"",stderr);
                }
            }
        }
    }
}

#[test]
fn check_ranked_descending_signed_domain_and_both_source_origins() {
    let app=r#"%%start
        library = namespace app "library.w";
        i32 observed=library.seed();
        core.require(observed==-14,{.stdout="";.stderr="descending result";.code=72;.files=[];});
    %%end"#;
    let library=r#"%%start
        i32(i32) _walk=fn(i){
            if(i>-12){
                core.require(i<=0&&i>-12,{.stdout="";.stderr="descending rank";.code=71;.files=[];});
                _walk(i-7)
            }else{i}
        };
        i32() seed=fn{_walk(0)};
    %%end"#;
    for layout in ["native","wasm-wasip1"] {
        let fixture=Fixture::new();
        for (ty,minimum,maximum) in [("i32",i32::MIN as i128,i32::MAX as i128),
            ("i64",i64::MIN as i128,i64::MAX as i128),("i128",i128::MIN,i128::MAX)] {
            let root=app.replace("i32",ty);
            let lib=library.replace("i32",ty);
            let file=fixture.0.join("src/library.w");
            fixture.package("",layout,"dev","",&root);
            fs::write(&file,&lib).unwrap();
            for scope in ["--main-flow-only","--declared-package"] {
                assert_terminal(&fixture.run(&[scope]),0,b"",b"");
                assert_terminal(&fixture.run(&[scope,"--all-errors"]),0,b"",b"");
            }
            let real_bad=lib.replace("_walk(0)","_walk(1)");
            fs::write(&file,real_bad).unwrap();
            fs::write(fixture.0.join("src/main.w"),root.replace("observed==-14","observed==-13")).unwrap();
            for scope in ["--main-flow-only","--declared-package"] {
                assert_terminal(&fixture.run(&[scope]),71,b"",b"descending rank");
                assert_terminal(&fixture.run(&[scope,"--all-errors"]),71,b"",b"descending rank");
            }
            let detached_lib=lib.replace("%%end",&format!("{ty}({ty}) run=fn(i){{_walk(i)}}; %%end"));
            for (ceiling,code,count) in [(0,0,0),(8,71,2)] {
                let source=root.replace("%%end",&format!(
                    "{ty}({ty}) detached=fn(input){{if(input<={ceiling}){{library.run(input)}}else{{-14}}}}; %%end"));
                fs::write(fixture.0.join("src/main.w"),source).unwrap();
                fs::write(&file,&detached_lib).unwrap();
                assert_terminal(&fixture.run(&["--main-flow-only","--all-errors"]),0,b"",b"");
                let first=if count==0 {&b""[..]} else {&b"descending rank"[..]};
                assert_terminal(&fixture.run(&["--declared-package"]),code,b"",first);
                assert_terminal(&fixture.run(&["--declared-package","--all-errors"]),code,b"",
                    &b"descending rank".repeat(count));
            }
            let wrapped=lib.replace("if(i>-12)",&format!("if(i<=0&&i>{minimum})"))
                .replace("i<=0&&i>-12",&format!("i<=0&&i>{minimum}"))
                .replace("_walk(i-7)","_walk(i +@ -7)")
                .replace("_walk(0)",&format!("_walk({})",minimum+1));
            fs::write(&file,wrapped).unwrap();
            for (claim,code,stderr) in [(maximum-5,0,&b""[..]),(maximum-4,72,&b"descending result"[..])] {
                fs::write(fixture.0.join("src/main.w"),root.replace("observed==-14",&format!("observed=={claim}"))).unwrap();
                for scope in ["--main-flow-only","--declared-package"] {
                    assert_terminal(&fixture.run(&[scope]),code,b"",stderr);
                    assert_terminal(&fixture.run(&[scope,"--all-errors"]),code,b"",stderr);
                }
            }
        }
    }
}

#[test]
fn check_ranked_returning_callback_selects_each_callers_typed_return() {
    let source=r#"%%start
        i32(i32) ranked=fn(value){
            if(value<12){
                core.require(value>=0&&value<12,{.stdout="";.stderr="rank";.code=73;.files=[];});
                ranked(value+1)
            }else{value}
        };
        i32(i32) other=fn(value){value+10};
        i32((i32(i32)),i32) terminal=fn(op,value){op(value)};
        i32((i32(i32)),i32) relay=fn(op,value){terminal(op,value)};
        i32() from_rank=fn{relay(ranked,10)};
        i32() from_other=fn{relay(other,7)};
        i32 left=from_rank();
        i32 right=from_other();
        core.require(left==12,{.stdout="";.stderr="left";.code=74;.files=[];});
        core.require(right==17,{.stdout="";.stderr="right";.code=75;.files=[];});
    %%end"#;
    for layout in ["native","wasm-wasip1"] {
        let fixture=Fixture::new();
        fixture.package("",layout,"dev","",source);
        for scope in ["--main-flow-only","--declared-package"] {
            assert_terminal(&fixture.run(&[scope]),0,b"",b"");
            assert_terminal(&fixture.run(&[scope,"--all-errors"]),0,b"",b"");
        }
        let branched=source
            .replace("i32() from_rank=fn{relay(ranked,10)};",
                "i32(i32) choose=fn(input){if(input==7){relay(other,input)}else{relay(ranked,input)}}; i32() from_rank=fn{choose(10)};")
            .replace("i32() from_other=fn{relay(other,7)};","i32() from_other=fn{choose(7)};");
        fixture.package("",layout,"dev","",&branched);
        for scope in ["--main-flow-only","--declared-package"] {
            assert_terminal(&fixture.run(&[scope,"--all-errors"]),0,b"",b"");
        }
        let reversed=branched.replace("from_other=fn{choose(7)}","from_other=fn{choose(10)}");
        fixture.package("",layout,"dev","",&reversed);
        for scope in ["--main-flow-only","--declared-package"] {
            assert_terminal(&fixture.run(&[scope,"--all-errors"]),75,b"",b"right");
        }
        let bad=source.replace("value<12,{","value<11,{").replace("relay(other,7)","relay(other,6)");
        fixture.package("",layout,"dev","",&bad);
        for scope in ["--main-flow-only","--declared-package"] {
            assert_terminal(&fixture.run(&[scope]),73,b"",b"rank");
            assert_terminal(&fixture.run(&[scope,"--all-errors"]),73,b"",b"rankright");
        }
    }
}

#[test]
fn check_nested_actual_callback_route_reuses_shape_not_lexical_values() {
    let app = |startup: &str| format!(r#"%%start
        unit(i32) _private = fn(value) {{
            core.require(value >= 6,
                {{.stdout = ""; .stderr = "current callback argument"; .code = 27; .files = [];}});
        }};
        unit((unit(i32)),i32) invoke = fn(callback,input) {{ callback(input); }};
        unit((unit(i32)),i32) dispatch = fn(callback,input) {{ invoke(callback,input); }};
        unit(i32) tick = fn(value) {{
            if (value >= 5) {{ dispatch(_private,value); }};
        }};
        {startup}
    %%end"#);
    for layout in ["native", "wasm-wasip1"] {
        let fixture = Fixture::new();
        for (startup, expected) in [
            ("tick(6); tick(4); tick(7);", 0),
            ("tick(5);", 27),
            ("tick(6); tick(4); tick(5);", 27),
        ] {
            fixture.package("", layout, "dev", "", &app(startup));
            for scope in ["--declared-package", "--main-flow-only"] {
                for flags in [
                    vec![scope],
                    vec![scope, "--max-errors", "2"],
                    vec![scope, "--all-errors"],
                ] {
                    let stderr: &[u8] = if expected == 0 { b"" } else { b"current callback argument" };
                    assert_terminal(&fixture.run(&flags), expected, b"", stderr);
                    assert!(!fixture.output().exists());
                }
            }
        }
    }
}

#[test]
fn check_cap_process_composes_more_than_four_qualified_return_occurrences() {
    for layout in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        project.package("", layout, "dev", "", r#"%%start
            joined = namespace app "compose.w";
            unit() run = fn() {
                u8 seen = joined.compose(7);
                core.require(seen == 24, { .stdout = ""; .stderr = "ordered import"; .code = 68; .files = []; });
            };
        %%end"#);
        let mut wrapper = String::from(r#"%%start
            provider = namespace app "provider.w";
            u8(u8) compose = fn(input) {
        "#);
        let mut previous = String::from("input");
        for step in 0..17 {
            let local = format!("value_{step}");
            wrapper.push_str(&format!("u8 {local}=provider.shift({previous});"));
            previous = local;
        }
        wrapper.push_str(&format!(
            "{previous} }}; proof composition for compose(input) -> (out) where (input <= 7) ensures (out == core.old(input) + 17) {{}} %%end"
        ));
        fs::write(project.0.join("src/provider.w"), r#"%%start
            u8(u8) shift = fn(input) { u8 next = input + 1; next };
            proof shifted for shift(input) -> (out) where (input <= 254) ensures (out == core.old(input) + 1) {}
        %%end"#).unwrap();
        let path = project.0.join("src/compose.w");
        for limit in [["--declared-package", "--all-errors"]] {
            fs::write(&path, &wrapper).unwrap();
            assert_terminal(&project.run(&limit), 0, b"", b"");
            fs::write(&path, wrapper.replace("core.old(input) + 17", "core.old(input) + 18")).unwrap();
            let error = project.run(&limit);
            assert_eq!(error.status.code(), Some(1), "{layout}: {error:?}");
            assert!(String::from_utf8_lossy(&error.stderr).contains("symbolic call can return 17"), "{layout}: {error:?}");
        }
    }
}

#[test]
fn check_cap_process_walks_actual_nested_unit_frames_in_prepared_owners() {
    let a = require("a", 5, "a.txt");
    let b = require("b", 7, "b.txt");
    let library = format!("%%start unit() leaf = fn {{ {a}{b} }}; unit() relay = fn {{ leaf(); }}; %%end");
    for (layout, other) in [("native", "wasm-wasip1"), ("wasm-wasip1", "native")] {
        for scope in ["--declared-package", "--main-flow-only"] {
            for topology in ["local", "qualified", "dependency"] {
                let project = Fixture::new();
                let qualified = |package| format!(r#"%%start provider = namespace {package} "relay.w"; provider.relay(); %%end"#);
                match topology {
                    "local" => project.package("", layout, "dev", "", &library.replace("%%end", "relay(); %%end")),
                    "qualified" => {
                        project.package("", layout, "dev", "", &qualified("app"));
                        fs::write(project.0.join("src/relay.w"), &library).unwrap();
                    }
                    "dependency" => {
                        project.package("", layout, "dev", "[dependencies.lib]\npath = \"lib\"", "%%start u8 placeholder = 0; %%end");
                        project.package("lib", other, "own", "", &qualified("lib"));
                        fs::write(project.0.join("lib/src/relay.w"), &library).unwrap();
                    }
                    _ => unreachable!(),
                }
                let run = |choice: &[&str]| {
                    let mut flags = vec![scope];
                    if topology == "dependency" { flags.push("--dependencies"); }
                    flags.extend(choice);
                    project.run(&flags)
                };
                for (limit, full) in [(&["--all-errors"][..], true), (&[][..], false),
                    (&["--max-errors","1"][..], false), (&["--max-errors","2"][..], true),
                    (&["--max-errors","3"][..], true)] {
                    assert_terminal(&run(limit), 5,
                        if full { b"ab" } else { b"a" },
                        if full { b"[a][b]" } else { b"[a]" });
                    assert_eq!(fs::read(project.output().join("a.txt")).unwrap(), b"a");
                    if full { assert_eq!(fs::read(project.output().join("b.txt")).unwrap(), b"b"); }
                    else { assert!(!project.output().join("b.txt").exists()); }
                    assert!(!project.0.join("lib/.wosy/outputs/check").exists());
                    project.clear();
                }
            }
        }
    }
}

#[test]
fn check_cap_process_shares_original_bare_calls_without_multiplying_authored_paths() {
    for layout in ["native", "wasm-wasip1"] {
        for scope in ["--declared-package", "--main-flow-only"] {
            for (goal_a, entry_b, goal_b, returns) in [
                (2, 3, 3, None),
                (4, 3, 5, Some((2, 3))),
                (4, 2, 5, Some((2, 2))),
            ] {
                let project = Fixture::new();
                let source = format!(r#"%%start
                    u8(u8) choose = fn(value) {{ value }};
                    proof first_case for choose(entry) -> (out) where (entry == 2) ensures (out == {goal_a}) {{}}
                    proof second_case for choose(entry) -> (out) where (entry == {entry_b}) ensures (out == {goal_b}) {{}}
                    u8 first = choose(2);
                    u8 second = choose(3);
                    if (first < second) {{ {}{} }};
                    %%end"#, require("a", 5, "a.txt"), require("b", 7, "b.txt"));
                project.package("", layout, "dev", "", &source);
                let full = project.run(&[scope, "--all-errors"]);
                assert_eq!(full.status.code(), Some(5), "{full:?}");
                assert_eq!(full.stdout, b"ab");
                assert!(full.stderr.starts_with(b"[a][b]"));
                if let Some((first, second)) = returns {
                    let text = String::from_utf8_lossy(&full.stderr);
                    let offsets = text.match_indices("error: proof obligation failed").map(|(offset, _)| offset).collect::<Vec<_>>();
                    assert_eq!(offsets.len(), 2);
                    assert!(text[offsets[0]..offsets[1]].contains(&format!("call returned {first}")), "{text}");
                    assert!(text[offsets[1]..].contains(&format!("call returned {second}")), "{text}");
                    assert!(text[offsets[0]..offsets[1]].contains("first_case"), "{text}");
                    assert!(text[offsets[1]..].contains("second_case"), "{text}");
                } else {
                    assert_eq!(full.stderr, b"[a][b]");
                }
                assert_eq!(fs::read(project.output().join("a.txt")).unwrap(), b"a");
                assert_eq!(fs::read(project.output().join("b.txt")).unwrap(), b"b");
                project.clear();
                assert_terminal(&project.run(&[scope]), 5, b"a", b"[a]");
                assert_eq!(fs::read(project.output().join("a.txt")).unwrap(), b"a");
                assert!(!project.output().join("b.txt").exists());
                project.clear();
                let second_diag = String::from_utf8_lossy(&full.stderr)
                    .match_indices("error: proof obligation failed").nth(1).map(|(offset, _)| offset).unwrap_or(full.stderr.len());
                for (limit, expected) in [("2", b"[a][b]".as_slice()), ("3", &full.stderr[..second_diag]), ("4", &full.stderr)] {
                    assert_terminal(&project.run(&[scope, "--max-errors", limit]), 5, b"ab", expected);
                    assert_eq!(fs::read(project.output().join("a.txt")).unwrap(), b"a");
                    assert_eq!(fs::read(project.output().join("b.txt")).unwrap(), b"b");
                    project.clear();
                }
            }
        }
    }
}

#[test]
fn check_cap_process_preserves_prepared_zero_obligations_without_skipping_selected_work() {
    for layout in ["native", "wasm-wasip1"] {
        for scope in ["--main-flow-only", "--declared-package"] {
            let project = Fixture::new();
            // A valid typed startup initializer that doesn't fit the
            // bounded integer startup evaluator. It is not an obligation.
            let original = "%%start f32 base = 1.5; %%end";
            project.package("", layout, "dev", "", original);
            for limit in [&["--all-errors"][..], &[][..], &["--max-errors", "1"][..]] {
                let mut flags = vec![scope];
                flags.extend(limit);
                assert_terminal(&project.run(&flags), 0, b"", b"");
                assert!(!project.output().exists());
            }

            let source = project.0.join("src/main.w");
            let authored = format!("%%start unit() report = fn {{ {} }}; report(); %%end",
                require("reached", 13, "reached.txt"));
            fs::write(&source, &authored).unwrap();
            assert_terminal(&project.run(&[scope]), 13, b"reached", b"[reached]");
            assert_eq!(fs::read(project.output().join("reached.txt")).unwrap(), b"reached");
            project.clear();

            fs::write(&source, "%%start u8 broken = true; %%end").unwrap();
            let incumbent = project.run(&[scope, "--all-errors"]);
            assert_eq!(incumbent.status.code(), Some(2));
            assert!(incumbent.stdout.is_empty() && String::from_utf8_lossy(&incumbent.stderr).contains("src/main.w"));
            assert_terminal(&project.run(&[scope]), 2, b"", &incumbent.stderr);
            assert!(!project.output().exists());
        }
    }
}

#[test]
fn check_cap_process_initializes_prepared_passive_float_array_but_refuses_unknown_consumers() {
    for layout in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        let mut literals = vec!["0.6205"; 113];
        literals[1] = "-0.0";
        literals[112] = "0.42";
        let binding = format!("f64[113] profile = [{}];", literals.join(", "));
        let authored = require("reachable", 13, "selected.txt");
        let program = format!("%%start {binding} {authored} %%end");
        project.package("", layout, "dev", "", &program);
        for scope in ["--main-flow-only", "--declared-package"] {
            for mode in [&[][..], &["--all-errors"][..]] {
                let mut flags = vec![scope];
                flags.extend(mode);
                assert_terminal(&project.run(&flags), 13, b"reachable", b"[reachable]");
                assert_eq!(fs::read(project.output().join("selected.txt")).unwrap(), b"reachable");
                project.clear();
            }
        }
        let source = project.0.join("src/main.w");
        for (change,passive) in [
            (format!("{binding} f64 sample = profile[0];"),true),
            (format!("{binding} f64[113] replica = profile;"),true),
            ("f64[2] profile = [0.5 + 0.25, 0.75];".to_owned(),true),
            ("f64[2] profile = [1.0 / 0.0, 0.75];".to_owned(),false),
        ] {
            fs::write(&source, format!("%%start {change} {authored} %%end")).unwrap();
            for mode in [&[][..], &["--all-errors"][..]] {
                let mut flags = vec!["--main-flow-only"];
                flags.extend(mode);
                if passive {
                    // Exact passive copies do not consume the initializers;
                    // check must still reach the following authored failure.
                    assert_terminal(&project.run(&flags),13,b"reachable",b"[reachable]");
                    assert_eq!(fs::read(project.output().join("selected.txt")).unwrap(),b"reachable");
                    project.clear();
                } else {
                    assert_terminal(&project.run(&flags),2,b"",
                        b"wosy: check: unsupported analysis; no result published\n");
                    assert!(!project.output().exists());
                }
            }
        }
    }
}

#[test]
fn check_cap_process_initializes_exact_passive_part_and_nested_literals() {
    let declaration = "struct copy Part { i32 section; i32 axis; i32 finish; f32 x; f32 y; f32 z; f32 l; f32 u; f32 v; f32 taper; }";
    let literal = "{.section=0;.axis=0;.finish=0;.x=0.0;.y=0.0;.z=0.0;.l=0.0;.u=0.0;.v=0.0;.taper=1.0;}";
    let authored = require("reachable", 13, "selected.txt");
    for layout in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        let row = vec!["empty"; 16].join(",");
        let parts = vec!["row"; 16].join(",");
        let bindings = format!("Part empty={literal}; Part[16] row=[{row}]; Part[16][16] parts=[{parts}]; Part[1][1] nested=[[{literal}]];");
        project.package("", layout, "dev", "", &format!("%%start {declaration} {bindings} {authored} %%end"));
        for scope in ["--main-flow-only", "--declared-package"] {
            for mode in [&[][..], &["--all-errors"][..]] {
                let mut flags = vec![scope];
                flags.extend(mode);
                assert_terminal(&project.run(&flags), 13, b"reachable", b"[reachable]");
                assert_eq!(fs::read(project.output().join("selected.txt")).unwrap(), b"reachable");
                project.clear();
            }
        }
        let source = project.0.join("src/main.w");
        for (change,passive) in [
            (format!("Part empty={literal}; Part replica=empty;"),true),
            (format!("Part empty={literal}; i32 barrier=0; Part[1] row=[empty];"),true),
            (format!("Part empty={literal}; core.require(true, {{ .stdout = \"\"; .stderr = \"\"; .code = 0; .files = []; }}); Part[1] row=[empty];"),true),
            (format!("Part empty={literal}; f32 sample=empty.x;"),true),
            (format!("Part empty={};", literal.replace(".taper=1.0;", ".taper=0.75+0.25;")),true),
        ] {
            fs::write(&source, format!("%%start {declaration} {change} {authored} %%end")).unwrap();
            for mode in [&[][..], &["--all-errors"][..]] {
                let mut flags = vec!["--main-flow-only"];
                flags.extend(mode);
                if passive {
                    // Exact passive copies do not consume the initializers;
                    // check must still reach the following authored failure.
                    assert_terminal(&project.run(&flags),13,b"reachable",b"[reachable]");
                    assert_eq!(fs::read(project.output().join("selected.txt")).unwrap(),b"reachable");
                    project.clear();
                } else {
                    assert_terminal(&project.run(&flags),2,b"",
                        b"wosy: check: unsupported analysis; no result published\n");
                    assert!(!project.output().exists());
                }
            }
        }
    }
}

const OPAQUE_CHECK_BUILDER: &str = r#"
[builders.never]
command = ["wosy-check-must-not-invoke-this-builder"]
args = []
toolchain_identity = "opaque-check-fixture"
"#;
const DEV_EXPORTS: &str = "[targets.app.artifacts.main.profiles.dev.exports]\n";

#[test]
fn configured_source_only_check_does_not_invent_an_external_builder() {
    let text=r#"%%start
        i32 fixed=7; i32 current=1;
        i32() assemble=fn {
            current=3;
            core.require(fixed+current==10,{.stdout="invalid";.stderr="";.code=27;.files=[];});
            current
        };
    %%end"#;
    for layout in ["native","wasm-wasip1"] {
        let fixture=Fixture::new();
        for (addition,expected) in [("",0),(OPAQUE_CHECK_BUILDER,2)] {
            fixture.package("",layout,"dev",addition,text);
            for choice in [vec!["--declared-package"],vec!["--declared-package","--all-errors"]] {
                let output=fixture.run(&choice);
                assert_eq!(output.status.code(),Some(expected),"{layout} {addition}: {output:?}");
                assert!(output.stdout.is_empty(),"{output:?}");
            }
        }
    }
}

#[test]
fn check_configured_opaque_builder_does_not_infer_no_escape_from_missing_exports() {
    let app = r#"%%start
        unit(i32) checked = fn(value) {
            core.require(value < 4, {.stdout="independent";.stderr="";.code=27;.files=[];});
        };
        i32(i32) fallback = fn(value) { value };
        unit((unit(i32)),i32) dispatch = fn(callback,input) { callback(input); };
        dispatch(checked,1);
    %%end"#;
    for (layout, selected_wrapper) in [
        ("native", None),
        ("wasm-wasip1", None),
        ("wasm-wasip1", Some("checked")),
        // Even a valid map that points elsewhere is not a complete roster.
        ("wasm-wasip1", Some("fallback")),
    ] {
        let fixture = Fixture::new();
        let mut manifest = OPAQUE_CHECK_BUILDER.to_owned();
        if let Some(wrapper) = selected_wrapper {
            manifest.push_str(DEV_EXPORTS);
            manifest.push_str(&format!("browser_entry = {wrapper:?}\n"));
        }
        fixture.package("",layout,"dev",&manifest,app);
        assert_terminal(&fixture.run(&["--main-flow-only"]),0,b"",b"");
        for quota in [vec!["--declared-package"],vec!["--declared-package","--all-errors"]] {
            assert_terminal(&fixture.run(&quota),27,b"independent",b"");
        }
        let universally_valid = app.replace("value < 4","value <= 2147483647");
        fixture.package("",layout,"dev",&manifest,&universally_valid);
        assert_terminal(&fixture.run(&["--declared-package","--all-errors"]),0,b"",b"");
    }
}

#[test]
fn check_declared_wasm_dispatch_keeps_exact_source_entries_without_a_builder() {
    let app = r#"%%start
        unit(i32) checked = fn(value) {
            core.require(value < 4, {.stdout="independent";.stderr="";.code=27;.files=[];});
        };
        i32(i32) fallback = fn(value) { value };
        unit((unit(i32)),i32) dispatch = fn(callback,input) { callback(input); };
        dispatch(checked,1);
    %%end"#;
    let fixture = Fixture::new();
    for (builder, wrapper, expected) in [
        ("", "fallback", 0),
        ("", "checked", 27),
        (OPAQUE_CHECK_BUILDER, "fallback", 27),
    ] {
        let manifest = format!("{builder}{DEV_EXPORTS}browser_entry = {wrapper:?}\n");
        fixture.package("", "wasm-wasip1", "dev", &manifest, app);
        assert_terminal(&fixture.run(&["--main-flow-only"]), 0, b"", b"");
        for flags in [vec!["--declared-package"], vec!["--declared-package","--all-errors"]] {
            let stdout: &[u8] = if expected == 0 { b"" } else { b"independent" };
            assert_terminal(&fixture.run(&flags), expected, stdout, b"");
        }
    }
}


#[test]
fn check_ranked_source_component_does_not_borrow_exported_entry_facts() {
    let app=r#"%%start
        unit(i32) exported=fn(value){
            core.require(value<4,{.stdout="";.stderr="export";.code=73;.files=[];});
        };
        i32(i32) scan=fn(i){
            if(i<12){
                core.require(i>=0&&i<11,{.stdout="";.stderr="rank";.code=71;.files=[];});
                scan(i+1)
            }else{i}
        };
        i32() sample=fn{scan(0)};
        i32 observed=sample();
    %%end"#;
    let fixture=Fixture::new();
    let closed=format!("{DEV_EXPORTS}browser_entry = \"exported\"\n");
    fixture.package("","wasm-wasip1","dev",&closed,app);
    assert_terminal(&fixture.run(&["--main-flow-only","--all-errors"]),71,b"",b"rank");
    assert_terminal(&fixture.run(&["--declared-package"]),71,b"",b"rank");
    assert_terminal(&fixture.run(&["--declared-package","--max-errors","2"]),71,b"",b"rankexport");
    assert_terminal(&fixture.run(&["--declared-package","--all-errors"]),71,b"",b"rankexport");

    let valid=app.replace("i>=0&&i<11","i>=0&&i<12");
    fixture.package("","wasm-wasip1","dev",&closed,&valid);
    assert_terminal(&fixture.run(&["--declared-package","--all-errors"]),73,b"",b"export");

    // Naming the reached producer itself as an outside root must not
    // make its arbitrary inputs inherit the initialized seed.
    let producer_export=format!("{DEV_EXPORTS}browser_entry = \"scan\"\n");
    fixture.package("","wasm-wasip1","dev",&producer_export,&valid);
    assert_terminal(&fixture.run(&["--main-flow-only","--all-errors"]),0,b"",b"");
    assert!(!fixture.run(&["--declared-package","--all-errors"]).status.success());
    fixture.package("","wasm-wasip1","dev",&format!("{OPAQUE_CHECK_BUILDER}{closed}"),&valid);
    assert!(!fixture.run(&["--declared-package","--all-errors"]).status.success());
}

#[test]
fn check_reproves_an_immediate_private_guard_after_opaque_code() {
    let app = |before: &str, inside: &str, bound: i32| format!(r#"%%start
        host = extern wasm "host" {{ unsafe unit() action; }};
        unit(i32) independent = fn(value) {{
            {before}
            if (value >= 6) {{
                {inside}
                core.require(value >= {bound},
                    {{.stdout=""; .stderr="fresh guarded observation"; .code=47; .files=[];}});
            }};
        }};
    %%end"#);
    let builder_and_ffi = format!(r#"{OPAQUE_CHECK_BUILDER}
[targets.app.ffi]
allow_extern = [{{ package = "src", namespaces = ["host"] }}]
allow_unsafe = ["src"]
"#);
    let host = "unsafe { host.action(); };";
    let fixture = Fixture::new();
    for (before, inside, bound, proved) in [(host,"",5,true), (host,"",7,false), ("",host,5,false)] {
        fixture.package("", "wasm-wasip1", "dev", &builder_and_ffi, &app(before,inside,bound));
        for flags in [vec!["--declared-package"], vec!["--declared-package", "--all-errors"]] {
            let output = fixture.run(&flags);
            if proved {
                assert_terminal(&output, 0, b"", b"");
            } else {
                assert_terminal(&output, 2, b"", b"wosy: check: unsupported analysis; no result published\n");
            }
            assert!(!fixture.output().exists());
        }
    }
}

#[test]
fn check_configured_opaque_builder_does_not_treat_invalid_exports_as_omitted() {
    let app = r#"%%start
        core.require(false, {.stdout="must not publish";.stderr="";.code=27;.files=[];});
    %%end"#;
    let fixture = Fixture::new();
    // Omission is legal, but the public profile grammar does not accept
    // a present empty table. With malformed input no authored effect runs.
    fixture.package("","wasm-wasip1","dev",
        &format!("{OPAQUE_CHECK_BUILDER}{DEV_EXPORTS}"),app);
    for scope in ["--main-flow-only","--declared-package"] {
        assert_terminal(&fixture.run(&[scope]),2,b"",
            b"wosy: check: invalid manifest: artifact profile exports must not be empty\n");
        assert!(!fixture.output().exists());
    }
    // A non-empty map is syntactically legal, but cannot grant authority
    // to a non-existent Wosy declaration for the selected artifact.
    fixture.package("","wasm-wasip1","dev",
        &format!("{OPAQUE_CHECK_BUILDER}{DEV_EXPORTS}browser_entry = \"not_a_root_function\"\n"),app);
    assert_terminal(&fixture.run(&["--declared-package","--all-errors"]),2,b"",
        b"wosy: check: unsupported analysis; no result published\n");
    assert!(!fixture.output().exists());
}

#[test]
#[ignore = "requires the authored four-game source checkout"]
fn pinned_ferry_cli_proves_and_refutes_the_actual_independent_route_query() {
    let path = PathBuf::from(std::env::var_os("WOSY_TEST_AUTHORED_GAME_PAIRS").unwrap())
        .join("authored/ferry/src/engine.w");
    let source = fs::read_to_string(path).unwrap();
    let route = "core.require(count>=2 && count<=10,";
    let message = b"guided route has fewer than two or more than ten points";
    assert_eq!(source.matches("core.require(").count(), 3);
    assert_eq!(source.matches(route).count(), 1);
    // Keep the complete game in this fixture. Only the two independently
    // tracked navigation obligations are neutralized; their code still types.
    let mut selected = source.clone();
    for nav in [
        "nav_count>=2 && nav_count<=96",
        "nav_count>=2 && nav_count<=96 && dx*dx+dz*dz<0.0004",
    ] {
        let from = format!("core.require({nav},");
        assert_eq!(selected.matches(&from).count(), 1);
        selected = selected.replace(&from, &format!("core.require(true || ({nav}),"));
    }
    for (program, valid) in [
        (selected.clone(), true),
        (selected.replace(route, "core.require(count>=3 && count<=10,"), false),
    ] {
        let fixture = Fixture::new();
        fixture.package("", "wasm-wasip1", "dev", OPAQUE_CHECK_BUILDER, &program);
        for args in [vec!["--declared-package"], vec!["--declared-package", "--all-errors"]] {
            let output = fixture.run(&args);
            assert_eq!(output.status.code(), Some(if valid {0} else {1}));
            assert!(output.stdout.is_empty());
            if valid {
                assert!(output.stderr.is_empty());
            } else {
                assert!(output.stderr.starts_with(message));
                if args.len()==1 { assert_eq!(output.stderr,message); }
            }
        }
    }
}

#[test]
fn check_cap_process_proves_and_refutes_projected_startup_float_values() {
    for layout in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        let bindings = r#"
            struct copy Sample { f32 reading; }
            Sample record = {.reading=0.5 + 0.25;};
            f32 field = record.reading;
            f64[2] readings = [0.5 + 0.25, -0.0];
            f64 sample = readings[0];
            f64 signed = readings[1];
        "#;
        let failure = require("float", 13, "float.txt");
        let program = |relation: &str| format!("%%start {bindings}\n{} %%end", failure.replacen("false", relation, 1));
        project.package("", layout, "dev", "", &program("sample == 0.75"));
        for (relation, good) in [
            ("sample == 0.75", true),
            ("sample < 0.75", false),
            ("field == 0.75", true),
            ("field != 0.75", false),
            ("signed == 0.0", true),
        ] {
            fs::write(project.0.join("src/main.w"), program(relation)).unwrap();
            for scope in ["--main-flow-only", "--declared-package"] {
                for mode in [&[][..], &["--all-errors"][..]] {
                    let mut flags = vec![scope];
                    flags.extend(mode);
                    let result = project.run(&flags);
                    assert_eq!(result.status.code(), Some(if good { 0 } else { 13 }),
                        "{layout} {scope} {relation}: {}", String::from_utf8_lossy(&result.stderr));
                    if good {
                        assert_terminal(&result, 0, b"", b"");
                        assert!(!project.output().exists());
                    } else {
                        assert_terminal(&result, 13, b"float", b"[float]");
                        assert_eq!(fs::read(project.output().join("float.txt")).unwrap(), b"float");
                        project.clear();
                    }
                }
            }
        }
    }
}

#[test]
fn check_cap_process_uses_the_reached_atoms_of_large_startup_predicates() {
    let mut layer = vec!["seed".to_owned(); 64];
    while layer.len() > 1 {
        layer = layer.chunks_exact(2).map(|pair| format!("({} && {})", pair[0], pair[1])).collect();
    }
    let failure = require("logic", 13, "logic.txt");
    for layout in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        let program = |last: &str, bind: bool| {
            let mut source = "%%start bool seed = true; bool(bool) identity = fn(value) { value }; ".to_owned();
            let condition = format!("{} && ({last})", layer[0]);
            if bind {
                source.push_str(&format!("bool known_state = {condition}; "));
            }
            let requirement = failure.replacen("false", if bind { "known_state" } else { &condition }, 1);
            source.push_str(&requirement);
            source.push_str(" %%end");
            source
        };
        project.package("", layout, "dev", "", &program("true || identity(seed)", false));
        for (last, expected, bind) in [
            ("true || identity(seed)", 0, false),
            ("false && identity(seed)", 13, false),
            ("false || identity(seed)", 0, false),
            ("identity(!seed)", 13, false),
            ("identity(seed && false)", 13, false),
            ("identity(seed || false)", 0, false),
            ("identity(identity(seed))", 0, false),
            ("identity(identity(false))", 13, false),
            ("true || identity(seed)", 0, true),
            ("false && identity(seed)", 13, true),
            ("false || identity(seed)", 0, true),
        ] {
            fs::write(project.0.join("src/main.w"), program(last, bind)).unwrap();
            for scope in ["--main-flow-only", "--declared-package"] {
                for mode in [&[][..], &["--all-errors"][..]] {
                    let mut flags = vec![scope];
                    flags.extend(mode);
                    let result = project.run(&flags);
                    assert_eq!(result.status.code(), Some(expected),
                        "{layout} {scope} {last}: {}", String::from_utf8_lossy(&result.stderr));
                    if expected == 13 {
                        assert_terminal(&result, 13, b"logic", b"[logic]");
                        assert_eq!(fs::read(project.output().join("logic.txt")).unwrap(), b"logic");
                        project.clear();
                    } else {
                        assert!(!project.output().exists());
                    }
                }
            }
        }
    }
}

#[test]
fn reached_hypothetical_floats_keep_the_original_ieee_width() {
    let failure = require("typed float", 57, "wide.txt");
    for layout in ["native", "wasm-wasip1"] {
        for (ty, value, operator, expected) in [
            ("f32", "0.75", ">=", 0), ("f32", "0.5", ">=", 0), ("f32", "0.25", ">=", 57),
            ("f64", "0.5000000000000001", ">", 0), ("f64", "0.5", ">", 57),
        ] {
            let fixture = Fixture::new();
            let obligation = failure.replacen("false", "false || threshold(current)", 1);
            let source = format!("%%start {ty} current={value}; bool({ty}) threshold=fn(input){{input {operator} 0.5}}; {obligation} %%end");
            fixture.package("", layout, "dev", "", &source);
            for scope in ["--main-flow-only", "--declared-package"] {
                for budget in ["--max-errors=1", "--all-errors"] {
                    let result = fixture.run(&[scope, budget]);
                    assert_eq!(result.status.code(), Some(expected), "{layout} {ty} {value} {scope} {budget}: {result:?}");
                    if expected == 57 {
                        assert_terminal(&result, 57, b"typed float", b"[typed float]");
                        assert_eq!(fs::read(fixture.output().join("wide.txt")).unwrap(), b"typed float");
                        fixture.clear();
                    } else {
                        assert!(!fixture.output().exists());
                    }
                }
            }
        }
    }
}

#[test]
fn hypothetical_requirements_see_writes_to_original_typed_module_cells() {
    let source = r#"%%start
        bool ready = true;
        i8 current = 1;
        i8 stride = 127;
        bool() active = fn { ready };
        bool(i8) nonnegative = fn(input) { input >= 0 };
        core.require(active(), {.stdout="";.stderr="initial state";.code=59;.files=[];});
        ready = false;
        current = current +@ stride;
        core.require(current == -128 && !active(), {.stdout="";.stderr="first write";.code=60;.files=[];});
        current = current +@ stride;
        PREDICATE
    %%end"#;
    let failure = require("integer write", 61, "write.txt");
    for layout in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        for (claim, expected) in [("!nonnegative(current)", 0), ("nonnegative(current)", 61)] {
            project.package("", layout, "dev", "", &source.replace("PREDICATE", &failure.replacen("false", claim, 1)));
            for scope in ["--main-flow-only", "--declared-package"] {
                for budget in ["--max-errors=1", "--all-errors"] {
                    let result = project.run(&[scope, budget]);
                    assert_eq!(result.status.code(), Some(expected), "{layout} {scope} {budget} {claim}: {result:?}");
                    if expected == 61 {
                        assert_terminal(&result, 61, b"integer write", b"[integer write]");
                        assert_eq!(fs::read(project.output().join("write.txt")).unwrap(), b"integer write");
                        project.clear();
                    } else {
                        assert!(!project.output().exists());
                    }
                }
            }
        }
    }
}

#[test]
fn hypothetical_call_reads_current_callable_without_changing_its_prior_copy() {
    let source = r#"%%start
        bool(i32) positive=fn(input){input>0};
        bool(i32) negative=fn(input){input<0};
        bool(i32) selected=positive;
        bool(i32) original=selected;
        core.require(selected(1),{.stdout="";.stderr="initial callable";.code=61;.files=[];});
        selected=negative;
        core.require(original(1),{.stdout="";.stderr="copied callable";.code=62;.files=[];});
        PREDICATE
    %%end"#;
    let failure=require("current callable",63,"selected.txt");
    for layout in ["native","wasm-wasip1"] {
        for (condition,status) in [("!selected(1)",0),("selected(1)",63)] {
            let project=Fixture::new();
            project.package("",layout,"dev","",&source.replace("PREDICATE",&failure.replacen("false",condition,1)));
            for scope in ["--main-flow-only","--declared-package"] {
                for budget in ["--max-errors=1","--all-errors"] {
                    let result=project.run(&[scope,budget]);
                    if status==63 {
                        assert_terminal(&result,63,b"current callable",b"[current callable]");
                        assert_eq!(fs::read(project.output().join("selected.txt")).unwrap(),b"current callable");
                        project.clear();
                    } else {
                        assert_terminal(&result,0,b"",b"");
                        assert!(!project.output().exists());
                    }
                }
            }
        }
    }
}

#[test]
fn actual_startup_calls_the_live_typed_callable_after_reassignment() {
    let source = r#"%%start
        i32(i32) inc=fn(input){input+1};
        i32(i32) dec=fn(input){input-1};
        i32(i32) selected=inc;
        i32 before=selected(4);
        selected=dec;
        i32 after=selected(4);
        core.require(before==5,{.stdout="";.stderr="original call";.code=61;.files=[];});
        PREDICATE
    %%end"#;
    for layout in ["native","wasm-wasip1"] {
        for (condition,status) in [("after==3",0),("after==5",62)] {
            let project=Fixture::new();
            let terminal=require("reassigned real call",62,"selected-actual.txt");
            project.package("",layout,"dev","",&source.replace("PREDICATE",&terminal.replacen("false",condition,1)));
            for scope in ["--main-flow-only","--declared-package"] {
                for budget in ["--max-errors=1","--all-errors"] {
                    let result=project.run(&[scope,budget]);
                    if status==0 {
                        assert_terminal(&result,0,b"",b"");
                        assert!(!project.output().exists());
                    } else {
                        assert_terminal(&result,62,b"reassigned real call",b"[reassigned real call]");
                        assert_eq!(fs::read(project.output().join("selected-actual.txt")).unwrap(),b"reassigned real call");
                        project.clear();
                    }
                }
            }
        }
    }
}

#[test]
fn exact_mutual_unit_reentry_keeps_complete_arguments_and_the_original_continuation() {
    let finite = r#"%%start
        unit(i8,i8) first=fn(a,b) {
            if (a > 0) { second(b,a); };
            CHECK
        };
        unit(i8,i8) second=fn(a,b) { first(b-1,a+1); };
        first(2,3);
    %%end"#;
    let looped = r#"%%start
        unit(i8,i8) first=fn(a,b) {
            if (a == 1) { CHECK };
            second(b,a);
            UNREACHABLE
        };
        unit(i8,i8) second=fn(a,b) { first(a,b); };
        first(1,2);
        UNREACHABLE
    %%end"#;
    for layout in ["native","wasm-wasip1"] {
        for (source,status,label) in [(finite,63,"terminating base"),(looped,64,"loop prefix")] {
            let project=Fixture::new();
            let check=require(label,status,"unit-reentry.txt");
            let authored=if status==63 { check.replacen("false","a!=0",1) } else { check };
            let source=source.replace("CHECK",&authored).replace("UNREACHABLE",&require("continuation not reachable",65,"unreachable.txt"));
            project.package("",layout,"dev","",&source);
            let marker=format!("[{label}]");
            for scope in ["--main-flow-only","--declared-package"] {
                for budget in ["--max-errors=1","--all-errors"] {
                    let result=project.run(&[scope,budget]);
                    assert_terminal(&result,i32::from(status),label.as_bytes(),marker.as_bytes());
                    assert_eq!(fs::read(project.output().join("unit-reentry.txt")).unwrap(),label.as_bytes());
                    assert!(!project.output().join("unreachable.txt").exists());
                    project.clear();
                }
            }
        }
    }
}

#[test]
fn reached_qualified_scalar_result_keeps_its_original_unit_continuation() {
    let source=r#"%%start
        lib=namespace app "library.w";
        unit(i8) visit=fn(entry){
            i8 returned=lib.walk(80);
            i8 shifted=returned+1;
            if (entry==2) { PREDICATE };
        };
        visit(1);
        visit(2);
    %%end"#;
    let owners=[
        r#"%%start i8(u8) walk=fn(n){ if (n<1) { 7 } else { 7 } }; %%end"#,
        r#"%%start i8(u8) walk=fn(n){ if (n<1) { 7 } else { walk(n-1) } }; %%end"#,
        r#"%%start i8(u8) walk=fn(n){ if (n<1) { 7 } else { i8 cached=walk(n-1); cached } }; %%end"#,
    ];
    for (layout,owner) in ["native","wasm-wasip1"].into_iter().flat_map(|layout|
        owners.into_iter().map(move |owner|(layout,owner))) {
        for (predicate,status) in [("shifted==8",0),("shifted==9",98)] {
            let fixture=Fixture::new();
            let terminal=require("qualified scalar",98,"qualified-scalar.txt").replacen("false",predicate,1);
            fixture.package("",layout,"dev","",&source.replace("PREDICATE",&terminal));
            fs::write(fixture.0.join("src/library.w"),owner).unwrap();
            for scope in ["--main-flow-only","--declared-package"] {
                for budget in ["--max-errors=1","--all-errors"] {
                    let result=fixture.run(&[scope,budget]);
                    if status==0 {
                        assert_terminal(&result,0,b"",b"");
                        assert!(!fixture.output().exists());
                    } else {
                        assert_terminal(&result,98,b"qualified scalar",b"[qualified scalar]");
                        assert_eq!(fs::read(fixture.output().join("qualified-scalar.txt")).unwrap(),b"qualified scalar");
                        fixture.clear();
                    }
                }
            }
        }
    }
}

#[test]
fn imported_package_initializes_once_at_first_reached_namespace_in_bounded_check() {
    let app = format!(r#"%%start
        first = namespace foreign "library.w";
        {}
        second = namespace foreign "library.w";
        {}
    %%end"#, require("app", 52, "app.txt"), require("after", 53, "after.txt"));
    for layout in ["native", "wasm-wasip1"] {
        for provider_passes in [false, true] {
            let project = Fixture::new();
            project.package("", layout, "dev", "[dependencies.foreign]\npath = \"foreign\"", &app);
            project.package("foreign", layout, "dev", "", "%%start\n%%end");
            let requirement = require("foreign", 51, "foreign.txt").replacen(
                "false", if provider_passes { "seed == 7" } else { "seed != 7" }, 1);
            let provider = format!("%%start\n i8 seed = 7; {requirement} \n%%end");
            fs::write(project.0.join("foreign/src/library.w"), provider).unwrap();
            for scope in ["--main-flow-only", "--declared-package"] {
                let (first, status) = if provider_passes { ("app", 52) } else { ("foreign", 51) };
                let result = project.run(&[scope, "--max-errors=1"]);
                assert_terminal(&result, status, first.as_bytes(), format!("[{first}]").as_bytes());
                assert_eq!(fs::read(project.output().join(format!("{first}.txt"))).unwrap(), first.as_bytes());
                assert!(!project.output().join("after.txt").exists());
                assert!(!project.output().join(if provider_passes { "foreign.txt" } else { "app.txt" }).exists());
                project.clear();
                let result = project.run(&[scope, "--all-errors"]);
                let (stdout, stderr) = if provider_passes { ("appafter", "[app][after]") }
                    else { ("foreignappafter", "[foreign][app][after]") };
                assert_terminal(&result, status, stdout.as_bytes(), stderr.as_bytes());
                assert_eq!(fs::read(project.output().join("app.txt")).unwrap(), b"app");
                assert_eq!(fs::read(project.output().join("after.txt")).unwrap(), b"after");
                assert_eq!(project.output().join("foreign.txt").exists(), !provider_passes);
                project.clear();
            }
        }
    }
}

#[test]
fn reached_integer_result_from_the_imported_package_resumes_the_selected_caller() {
    let source=r#"%%start
        lib=namespace foreign "library.w";
        unit(i8) visit=fn(entry){
            i8 returned=lib.walk(80);
            i8 shifted=returned+1;
            if (entry==2) { PREDICATE };
        };
        visit(1);
        visit(2);
    %%end"#;
    let actual=r#"%%start
        i8(u8) walk=fn(n){ if(n<1){7}else{i8 cached=walk(n-1);cached} };
    %%end"#;
    for layout in ["native","wasm-wasip1"] {
        for (predicate,status) in [("shifted==8",0),("shifted==9",97)] {
            let fixture=Fixture::new();
            let terminal=require("imported scalar",97,"imported-scalar.txt").replacen("false",predicate,1);
            fixture.package("",layout,"dev","\n[dependencies.foreign]\npath = \"foreign\"\n",
                &source.replace("PREDICATE",&terminal));
            fixture.package("foreign",layout,"dev","","%%start\n%%end");
            fs::write(fixture.0.join("foreign/src/library.w"),actual).unwrap();
            for scope in ["--main-flow-only","--declared-package"] {
                for budget in ["--max-errors=1","--all-errors"] {
                    let result=fixture.run(&[scope,budget]);
                    if status==0 {
                        assert_terminal(&result,0,b"",b"");
                        assert!(!fixture.output().exists());
                    } else {
                        assert_terminal(&result,97,b"imported scalar",b"[imported scalar]");
                        assert_eq!(fs::read(fixture.output().join("imported-scalar.txt")).unwrap(),b"imported scalar");
                        fixture.clear();
                    }
                }
            }
        }
    }
}

#[test]
fn imported_initializer_and_closed_recursive_return_share_one_ordered_check() {
    let source = format!(r#"%%start
        lib = namespace foreign "library.w";
        unit(i8) visit = fn(entry) {{
            i8 result = lib.walk(80);
            i8 shifted = result + 1;
            if (entry == 2) {{ {} }};
        }};
        visit(1);
        visit(2);
    %%end"#, require("caller", 96, "caller.txt").replacen("false", "shifted == 9", 1));
    for layout in ["native", "wasm-wasip1"] {
        for early_failure in [false, true] {
            let fixture = Fixture::new();
            fixture.package("", layout, "dev", "[dependencies.foreign]\npath = \"foreign\"", &source);
            fixture.package("foreign", layout, "dev", "", "%%start\n%%end");
            let requirement = require("provider", 95, "provider.txt").replacen(
                "false", if early_failure { "ready != 7" } else { "ready == 7" }, 1);
            let provider = format!(r#"%%start
                i8 ready = 7;
                {requirement}
                i8(u8) walk = fn(n) {{ if (n < 1) {{ 7 }} else {{ i8 cached = walk(n - 1); cached }} }};
            %%end"#);
            fs::write(fixture.0.join("foreign/src/library.w"), provider).unwrap();
            for scope in ["--main-flow-only", "--declared-package"] {
                for budget in ["--max-errors=1", "--max-errors=2", "--all-errors"] {
                    let observed = fixture.run(&[scope, budget]);
                    let includes_caller = !early_failure || budget != "--max-errors=1";
                    let (status, stdout, stderr) = match (early_failure, includes_caller) {
                        (true, true) => (95, "providercaller", "[provider][caller]"),
                        (true, false) => (95, "provider", "[provider]"),
                        (false, true) => (96, "caller", "[caller]"),
                        (false, false) => unreachable!(),
                    };
                    assert_terminal(&observed, status, stdout.as_bytes(), stderr.as_bytes());
                    assert_eq!(fixture.output().join("provider.txt").exists(), early_failure);
                    assert_eq!(fixture.output().join("caller.txt").exists(), includes_caller);
                    if includes_caller {
                        assert_eq!(fs::read(fixture.output().join("caller.txt")).unwrap(), b"caller");
                    }
                    fixture.clear();
                }
            }
        }
    }
}

#[test]
fn qualified_integer_reads_use_exact_initialized_owner_and_last_write() {
    let app = format!(r#"%%start
        first = namespace foreign "left.w";
        second = namespace foreign "right.w";
        i8 copied = first.value;
        i8 other = second.value;
        {}
        {}
    %%end"#,
        require("first", 48, "first.txt").replacen("false", "copied == 7", 1),
        require("second", 49, "second.txt").replacen("false", "other == 7", 1));
    for layout in ["native", "wasm-wasip1"] {
        for (getter, updated) in [(false, false), (false, true), (true, false), (true, true)] {
            let project = Fixture::new();
            let caller=if getter { app.replace("first.value", "first.read()").replace("second.value", "second.read()") }
                else { app.clone() };
            project.package("", layout, "dev", "[dependencies.foreign]\npath = \"foreign\"", &caller);
            project.package("foreign", layout, "dev", "", "%%start\n%%end");
            let root = project.0.join("foreign/src");
            let read=if getter { "i8() read = fn { value };" } else { "" };
            let write=if updated { "value = 7;" } else { "" };
            fs::write(root.join("left.w"), format!("%%start i8 value = 2; {write} {read} %%end")).unwrap();
            fs::write(root.join("right.w"), format!("%%start i8 value = 3; {read} %%end")).unwrap();
            for scope in ["--main-flow-only", "--declared-package"] {
                let first = project.run(&[scope, "--max-errors=1"]);
                if updated {
                    assert_terminal(&first, 49, b"second", b"[second]");
                    assert!(!project.output().join("first.txt").exists());
                    assert_eq!(fs::read(project.output().join("second.txt")).unwrap(), b"second");
                } else {
                    assert_terminal(&first, 48, b"first", b"[first]");
                    assert_eq!(fs::read(project.output().join("first.txt")).unwrap(), b"first");
                    assert!(!project.output().join("second.txt").exists());
                }
                project.clear();
                let whole = project.run(&[scope, "--all-errors"]);
                if updated {
                    assert_terminal(&whole, 49, b"second", b"[second]");
                    assert!(!project.output().join("first.txt").exists());
                } else {
                    assert_terminal(&whole, 48, b"firstsecond", b"[first][second]");
                    assert_eq!(fs::read(project.output().join("first.txt")).unwrap(), b"first");
                }
                assert_eq!(fs::read(project.output().join("second.txt")).unwrap(), b"second");
                project.clear();
            }
        }
    }
}

#[test]
fn qualified_scalar_replacement_updates_the_completed_owner_without_reinitializing_or_aliasing() {
    let checks = [
        require("before", 46, "before.txt").replacen("false", "prior == 2", 1),
        require("after", 47, "after.txt").replacen("false", "later == 7", 1),
        require("certain", 48, "certain.txt"),
    ];
    for layout in ["native", "wasm-wasip1"] {
        for replacement in ["7", "8"] {
            let app=format!(r#"%%start
                first = namespace foreign "source.w";
                i8 prior = first.value;
                first.value = {replacement};
                second = namespace foreign "source.w";
                i8 later = second.read();
                {}
                {}
                {}
            %%end"#,checks[0],checks[1],checks[2]);
            let project=Fixture::new();
            project.package("",layout,"dev","[dependencies.foreign]\npath = \"foreign\"",&app);
            project.package("foreign",layout,"dev","","%%start\n%%end");
            fs::write(project.0.join("foreign/src/source.w"),"%%start i8 value=2; i8() read=fn{value}; %%end").unwrap();
            for scope in ["--main-flow-only","--declared-package"] {
                for (budget,exhaustive) in [("--max-errors=1",false),("--all-errors",true)] {
                    let result=project.run(&[scope,budget]);
                    let (status,out,err) = match (replacement,exhaustive) {
                        ("7",_) => (48,"certain","[certain]"),
                        (_,true) => (47,"aftercertain","[after][certain]"),
                        (_,false) => (47,"after","[after]"),
                    };
                    assert_terminal(&result,status,out.as_bytes(),err.as_bytes());
                    assert!(!project.output().join("before.txt").exists());
                    assert_eq!(project.output().join("after.txt").exists(),replacement=="8");
                    assert_eq!(project.output().join("certain.txt").exists(),exhaustive||replacement=="7");
                    project.clear();
                }
            }
        }
    }
}

#[test]
fn qualified_boolean_state_keeps_the_actual_value_and_branch_after_assignment() {
    let check_old=require("old",41,"old.txt").replacen("false","!old",1);
    let check_current=require("current",42,"current.txt").replacen("false","current",1);
    let check_unconditional=require("last",43,"last.txt");
    for layout in ["native","wasm-wasip1"] {
        for flag in ["true","false"] {
            let app=format!(r#"%%start
                first=namespace foreign "source.w";
                bool old=first.value;
                first.value = {flag};
                second=namespace foreign "source.w";
                bool current=second.read();
                {check_old}
                {check_current}
                {check_unconditional}
            %%end"#);
            let project=Fixture::new();
            project.package("",layout,"dev","[dependencies.foreign]\npath = \"foreign\"",&app);
            project.package("foreign",layout,"dev","","%%start\n%%end");
            fs::write(project.0.join("foreign/src/source.w"),"%%start bool value=false; bool() read=fn{value}; %%end").unwrap();
            for scope in ["--main-flow-only","--declared-package"] {
                for (budget,all) in [("--max-errors=1",false),("--all-errors",true)] {
                    let observed=project.run(&[scope,budget]);
                    let (status,out,err)=match (flag,all) {
                        ("true",_) => (43,"last","[last]"),
                        (_,true) => (42,"currentlast","[current][last]"),
                        (_,false) => (42,"current","[current]"),
                    };
                    assert_terminal(&observed,status,out.as_bytes(),err.as_bytes());
                    assert!(!project.output().join("old.txt").exists());
                    assert_eq!(project.output().join("current.txt").exists(),flag=="false");
                    assert_eq!(project.output().join("last.txt").exists(),all||flag=="true");
                    project.clear();
                }
            }
        }
    }
}

#[test]
fn qualified_float_state_reads_both_exact_widths_after_actual_replacement() {
    let check_old=require("old",41,"old.txt").replacen("false","old == 0.25",1);
    let check_current=require("current",42,"current.txt").replacen("false","current == 0.75",1);
    let check_unconditional=require("last",43,"last.txt");
    for layout in ["native","wasm-wasip1"] {
        for ty in ["f32","f64"] {
            for (getter, value) in [
                (false,"0.25 + 0.5"),(false,"0.5 + 0.5"),(true,"0.25 + 0.5"),(true,"0.5 + 0.5"),
            ] {
                let cell=if getter { "read()" } else { "value" };
                let app=format!(r#"%%start
                    first=namespace foreign "source.w";
                    {ty} old=first.{cell};
                    first.value = {value};
                    second=namespace foreign "source.w";
                    {ty} current=second.{cell};
                    {check_old}
                    {check_current}
                    {check_unconditional}
                %%end"#);
                let exact=value=="0.25 + 0.5";
                let project=Fixture::new();
                project.package("",layout,"dev","[dependencies.foreign]\npath = \"foreign\"",&app);
                project.package("foreign",layout,"dev","","%%start\n%%end");
                let provider=if getter { format!("%%start {ty} value=0.25; {ty}() read=fn{{value}}; %%end") }
                    else { format!("%%start {ty} value=0.25; %%end") };
                fs::write(project.0.join("foreign/src/source.w"),provider).unwrap();
                for scope in ["--main-flow-only","--declared-package"] {
                    for (budget,all) in [("--max-errors=1",false),("--all-errors",true)] {
                        let observed=project.run(&[scope,budget]);
                        let (status,out,err)=match (exact,all) {
                            (true,_) => (43,"last","[last]"),
                            (false,true) => (42,"currentlast","[current][last]"),
                            (false,false) => (42,"current","[current]"),
                        };
                        assert_terminal(&observed,status,out.as_bytes(),err.as_bytes());
                        assert!(!project.output().join("old.txt").exists());
                        assert_eq!(project.output().join("current.txt").exists(),!exact);
                        assert_eq!(project.output().join("last.txt").exists(),all||exact);
                        project.clear();
                    }
                }
            }
        }
    }
}

#[test]
fn qualified_reads_observe_local_float_replacement_and_rounding_in_original_width() {
    let current=require("wide",45,"wide.txt").replacen("false","actual == 1.0",1);
    let later=require("last",46,"last.txt");
    for layout in ["native","wasm-wasip1"] {
        for (width,alias) in [("f32",false),("f32",true),("f64",false),("f64",true)] {
            let project=Fixture::new();
            let copy=if alias { format!("{width} next = 1.0 + 0.000000059604644775390625; value = next;") }
                else { "value = 1.0 + 0.000000059604644775390625;".into() };
            let provider=format!("%%start {width} value=0.25; {copy} {width}() read=fn{{value}}; %%end");
            let root=format!(r#"%%start
                provider=namespace foreign "source.w";
                {width} actual=provider.read();
                {current}
                {later}
            %%end"#);
            project.package("",layout,"dev","[dependencies.foreign]\npath = \"foreign\"",&root);
            project.package("foreign",layout,"dev","","%%start\n%%end");
            fs::write(project.0.join("foreign/src/source.w"),provider).unwrap();
            for scope in ["--main-flow-only","--declared-package"] {
                for (budget,all) in [("--max-errors=1",false),("--all-errors",true)] {
                    let observed=project.run(&[scope,budget]);
                    let wide=width=="f64";
                    let (status,out,err)=match(wide,all) {
                        (false,_) => (46,"last","[last]"),
                        (true,false) => (45,"wide","[wide]"),
                        (true,true) => (45,"widelast","[wide][last]"),
                    };
                    assert_terminal(&observed,status,out.as_bytes(),err.as_bytes());
                    assert_eq!(project.output().join("wide.txt").exists(),wide);
                    assert_eq!(project.output().join("last.txt").exists(),all||!wide);
                    project.clear();
                }
            }
        }
    }
}

#[test]
fn direct_qualified_atoms_keep_typed_owners_and_reached_short_circuit_conditions() {
    let guard=require("first",46,"first.txt").replacen("false",
        "left.flag && (right.count == 7 && left.sample == 0.75)",1);
    let tail=require("last",47,"last.txt");
    let app=format!(r#"%%start
        left=namespace foreign "left.w";
        right=namespace foreign "right.w";
        {guard}
        {tail}
    %%end"#);
    for layout in ["native","wasm-wasip1"] {
        for (flag,count,sample) in [(true,7,"0.75"),(false,7,"0.75"),(true,5,"0.75"),(true,7,"0.5")] {
            let project=Fixture::new();
            project.package("",layout,"dev","[dependencies.foreign]\npath = \"foreign\"",&app);
            project.package("foreign",layout,"dev","","%%start\n%%end");
            let provider=project.0.join("foreign/src");
            fs::write(provider.join("left.w"),format!(
                "%%start bool flag={flag}; i8 count=1; f64 sample=0.5; sample={sample}; %%end")).unwrap();
            fs::write(provider.join("right.w"),format!("%%start i8 count={count}; %%end")).unwrap();
            let passes=flag&&count==7&&sample=="0.75";
            for scope in ["--main-flow-only","--declared-package"] {
                for (budget,all) in [("--max-errors=1",false),("--all-errors",true)] {
                    let observed=project.run(&[scope,budget]);
                    let (status,out,err)=match(passes,all) {
                        (true,_) => (47,"last","[last]"),
                        (false,true) => (46,"firstlast","[first][last]"),
                        (false,false) => (46,"first","[first]"),
                    };
                    assert_terminal(&observed,status,out.as_bytes(),err.as_bytes());
                    assert_eq!(project.output().join("first.txt").exists(),!passes);
                    assert_eq!(project.output().join("last.txt").exists(),all||passes);
                    project.clear();
                }
            }
        }
    }
}

#[test]
fn qualified_startup_condition_selects_only_the_actual_branch_and_preserves_read_state() {
    let app=format!(r#"%%start
        lib=namespace foreign "source.w";
        if (lib.flag) {{ {} }} else {{ {} }};
        {}
    %%end"#,require("yes",51,"yes.txt"),require("no",52,"no.txt"),
        require("later",53,"later.txt").replacen("false","lib.count == 7",1));
    for layout in ["native","wasm-wasip1"] {
        for (flag,branch,status) in [(true,"yes",51),(false,"no",52)] {
            let project=Fixture::new();
            project.package("",layout,"dev","[dependencies.foreign]\npath = \"foreign\"",&app);
            project.package("foreign",layout,"dev","","%%start\n%%end");
            fs::write(project.0.join("foreign/src/source.w"),format!(
                "%%start bool flag={flag}; i8 count=7; count=6; %%end")).unwrap();
            for scope in ["--main-flow-only","--declared-package"] {
                for (budget,all) in [("--max-errors=1",false),("--all-errors",true)] {
                    let observed=project.run(&[scope,budget]);
                    let stdout=format!("{branch}{}",if all {"later"}else{""});
                    let stderr=format!("[{branch}]{}",if all {"[later]"}else{""});
                    assert_terminal(&observed,status,stdout.as_bytes(),stderr.as_bytes());
                    assert_eq!(project.output().join("yes.txt").exists(),flag);
                    assert_eq!(project.output().join("no.txt").exists(),!flag);
                    assert_eq!(project.output().join("later.txt").exists(),all);
                    project.clear();
                }
            }
        }
    }
}

#[test]
fn qualified_startup_value_uses_the_original_selected_arm_and_current_owner() {
    let app=format!(r#"%%start
        lib=namespace foreign "source.w";
        i8 selected=if (lib.flag) {{ {} lib.value }} else {{ 3 }};
        {}
        {}
    %%end"#,require("branch",51,"branch.txt"),
        require("selected",52,"selected.txt").replacen("false","selected == 7",1),
        require("later",53,"later.txt").replacen("false","lib.value == 6",1));
    for layout in ["native","wasm-wasip1"] {
        for flag in [false,true] {
            let project=Fixture::new();
            project.package("",layout,"dev","[dependencies.foreign]\npath = \"foreign\"",&app);
            project.package("foreign",layout,"dev","","%%start\n%%end");
            fs::write(project.0.join("foreign/src/source.w"),format!(
                "%%start bool flag={flag}; i8 value=2; value=7; %%end")).unwrap();
            let selected=if flag {"branch"} else {"selected"};
            let status=if flag {51} else {52};
            for scope in ["--main-flow-only","--declared-package"] {
                for (budget,all) in [("--max-errors=1",false),("--all-errors",true)] {
                    let observed=project.run(&[scope,budget]);
                    let stdout=format!("{selected}{}",if all {"later"}else{""});
                    let stderr=format!("[{selected}]{}",if all {"[later]"}else{""});
                    assert_terminal(&observed,status,stdout.as_bytes(),stderr.as_bytes());
                    assert_eq!(project.output().join("branch.txt").exists(),flag);
                    assert_eq!(project.output().join("selected.txt").exists(),!flag);
                    assert_eq!(project.output().join("later.txt").exists(),all);
                    project.clear();
                }
            }
        }
    }
}

#[test]
fn qualified_startup_branch_yields_the_original_width_and_selected_float_state() {
    let checked=require("value",61,"value.txt").replacen("false","selected == 1.0",1);
    let rest=require("last",62,"last.txt");
    for layout in ["native","wasm-wasip1"] {
        for width in ["f32","f64"] {
            for (getter,flag) in [(false,true),(false,false),(true,true),(true,false)] {
                let selected=if getter {"lib.read()"} else {"lib.value"};
                let app=format!(r#"%%start
                    lib=namespace foreign "source.w";
                    {width} selected=if (lib.flag) {{ {selected} }} else {{ 0.25 + 0.25 }};
                    {checked}
                    {rest}
                %%end"#);
                let project=Fixture::new();
                project.package("",layout,"dev","[dependencies.foreign]\npath = \"foreign\"",&app);
                project.package("foreign",layout,"dev","","%%start\n%%end");
                let read=if getter {format!("{width}() read=fn{{value}};")} else {String::new()};
                fs::write(project.0.join("foreign/src/source.w"),format!(
                    "%%start bool flag={flag}; {width} value=0.25; value=1.0+0.000000059604644775390625; {read} %%end")).unwrap();
                let passes=width=="f32"&&flag;
                for scope in ["--main-flow-only","--declared-package"] {
                    for (budget,all) in [("--max-errors=1",false),("--all-errors",true)] {
                        let observed=project.run(&[scope,budget]);
                        let (status,out,err)=match (passes,all) {
                            (true,_) => (62,"last","[last]"),
                            (false,true) => (61,"valuelast","[value][last]"),
                            (false,false) => (61,"value","[value]"),
                        };
                        assert_terminal(&observed,status,out.as_bytes(),err.as_bytes());
                        assert_eq!(project.output().join("value.txt").exists(),!passes);
                        assert_eq!(project.output().join("last.txt").exists(),all||passes);
                        project.clear();
                    }
                }
            }
        }
    }
}

#[test]
fn qualified_startup_integer_operands_read_real_prior_writes_from_distinct_owners() {
    let checked=require("state",61,"state.txt").replacen("false",
        "prior == 2 && first.value == 7 && second.value == 8",1);
    let rest=require("last",62,"last.txt");
    let app=format!(r#"%%start
        first=namespace foreign "left.w";
        second=namespace foreign "right.w";
        i8 prior=first.value;
        first.value = second.value + 1;
        second.value = first.value + 1;
        {checked}
        {rest}
    %%end"#);
    for layout in ["native","wasm-wasip1"] {
        for input in [6,5] {
            let project=Fixture::new();
            project.package("",layout,"dev","[dependencies.foreign]\npath = \"foreign\"",&app);
            project.package("foreign",layout,"dev","","%%start\n%%end");
            fs::write(project.0.join("foreign/src/left.w"),"%%start i8 value=2; %%end").unwrap();
            fs::write(project.0.join("foreign/src/right.w"),format!("%%start i8 value={input}; %%end")).unwrap();
            let passes=input==6;
            for scope in ["--main-flow-only","--declared-package"] {
                for (budget,all) in [("--max-errors=1",false),("--all-errors",true)] {
                    let observed=project.run(&[scope,budget]);
                    let (status,out,err)=match(passes,all) {
                        (true,_) => (62,"last","[last]"),
                        (false,true) => (61,"statelast","[state][last]"),
                        (false,false) => (61,"state","[state]"),
                    };
                    assert_terminal(&observed,status,out.as_bytes(),err.as_bytes());
                    assert_eq!(project.output().join("state.txt").exists(),!passes);
                    assert_eq!(project.output().join("last.txt").exists(),all||passes);
                    project.clear();
                }
            }
        }
    }
}

#[test]
fn qualified_float_operands_use_the_typed_read_from_the_original_predecessor_assignment() {
    let checked=require("state",63,"state.txt").replacen("false",
        "prior == 0.125 && first.value == 0.75 && second.value == 1.0",1);
    let rest=require("last",64,"last.txt");
    for layout in ["native","wasm-wasip1"] {
        for width in ["f32","f64"] {
            for input in ["0.5","0.25"] {
                let app=format!(r#"%%start
                    first=namespace foreign "left.w";
                    second=namespace foreign "right.w";
                    {width} prior=first.value;
                    first.value = second.value + 0.25;
                    second.value = first.value + 0.25;
                    {checked}
                    {rest}
                %%end"#);
                let project=Fixture::new();
                project.package("",layout,"dev","[dependencies.foreign]\npath = \"foreign\"",&app);
                project.package("foreign",layout,"dev","","%%start\n%%end");
                fs::write(project.0.join("foreign/src/left.w"),format!("%%start {width} value=0.125; %%end")).unwrap();
                fs::write(project.0.join("foreign/src/right.w"),format!("%%start {width} value={input}; %%end")).unwrap();
                let passes=input=="0.5";
                for scope in ["--main-flow-only","--declared-package"] {
                    for (budget,all) in [("--max-errors=1",false),("--all-errors",true)] {
                        let observed=project.run(&[scope,budget]);
                        let (status,out,err)=match(passes,all) {
                            (true,_) => (64,"last","[last]"),
                            (false,true) => (63,"statelast","[state][last]"),
                            (false,false) => (63,"state","[state]"),
                        };
                        assert_terminal(&observed,status,out.as_bytes(),err.as_bytes());
                        assert_eq!(project.output().join("state.txt").exists(),!passes);
                        assert_eq!(project.output().join("last.txt").exists(),all||passes);
                        project.clear();
                    }
                }
            }
        }
    }
}

#[test]
fn computed_bindings_and_assignments_share_the_real_qualified_numeric_values() {
    let rest=require("last",62,"last.txt");
    for layout in ["native","wasm-wasip1"] {
        for (ty,initial,input,increment,expect) in [
            ("i8","2","6","1","7"),("i8","2","5","1","7"),
            ("f32","0.25","0.5","0.25","0.75"),("f32","0.25","0.25","0.25","0.75"),
            ("f64","0.25","0.5","0.25","0.75"),("f64","0.25","0.25","0.25","0.75"),
        ] {
            let predicate=format!("computed == {expect} && lib.target == {expect}");
            let checked=require("value",61,"value.txt").replacen("false",&predicate,1);
            let app=format!(r#"%%start
                lib=namespace foreign "source.w";
                {ty} computed=lib.input+{increment};
                lib.target=lib.input+{increment};
                {checked}
                {rest}
            %%end"#);
            let project=Fixture::new();
            project.package("",layout,"dev","[dependencies.foreign]\npath = \"foreign\"",&app);
            project.package("foreign",layout,"dev","","%%start\n%%end");
            fs::write(project.0.join("foreign/src/source.w"),format!(
                "%%start {ty} target={initial}; {ty} input={input}; %%end")).unwrap();
            let passes=matches!(input,"6"|"0.5");
            for scope in ["--main-flow-only","--declared-package"] {
                for (budget,all) in [("--max-errors=1",false),("--all-errors",true)] {
                    let observed=project.run(&[scope,budget]);
                    let (status,out,err)=match(passes,all) {
                        (true,_) => (62,"last","[last]"),
                        (false,true) => (61,"valuelast","[value][last]"),
                        (false,false) => (61,"value","[value]"),
                    };
                    assert_terminal(&observed,status,out.as_bytes(),err.as_bytes());
                    assert_eq!(project.output().join("value.txt").exists(),!passes);
                    assert_eq!(project.output().join("last.txt").exists(),all||passes);
                    project.clear();
                }
            }
        }
    }
}

#[test]
fn startup_call_evaluates_qualified_integer_arguments_before_the_real_call() {
    let first=require("argument",48,"argument.txt").replacen("false","data == 7",1);
    let last=require("last",49,"last.txt");
    for layout in ["native","wasm-wasip1"] {
        for (initial,write,passes) in [("6","",true),("2","",false),
            ("2","lib.value=6;",true),("6","lib.value=2;",false)] {
            let app=format!(r#"%%start
                lib=namespace foreign "source.w";
                unit(i8) observe=fn(data) {{ {first} }};
                {write}
                observe(lib.value+1);
                {last}
            %%end"#);
            let project=Fixture::new();
            project.package("",layout,"dev","[dependencies.foreign]\npath = \"foreign\"",&app);
            project.package("foreign",layout,"dev","","%%start\n%%end");
            fs::write(project.0.join("foreign/src/source.w"),
                format!("%%start i8 value={initial}; %%end")).unwrap();
            for scope in ["--main-flow-only","--declared-package"] {
                for (budget,all) in [("--max-errors=1",false),("--all-errors",true)] {
                    let observed=project.run(&[scope,budget]);
                    let (status,out,err)=match(passes,all) {
                        (true,_) => (49,"last","[last]"),
                        (false,true) => (48,"argumentlast","[argument][last]"),
                        (false,false) => (48,"argument","[argument]"),
                    };
                    assert_terminal(&observed,status,out.as_bytes(),err.as_bytes());
                    assert_eq!(project.output().join("argument.txt").exists(),!passes);
                    assert_eq!(project.output().join("last.txt").exists(),all||passes);
                    project.clear();
                }
            }
        }
    }
}

#[test]
fn startup_binding_receives_the_result_of_a_qualified_integer_argument() {
    let first=require("result",52,"result.txt").replacen("false","selected == 7",1);
    let last=require("last",53,"last.txt");
    for layout in ["native","wasm-wasip1"] {
        for (input,passes) in [("6",true),("2",false)] {
            let app=format!(r#"%%start
                lib=namespace foreign "source.w";
                i8(i8) echo=fn(data) {{ data }};
                i8 selected=echo(lib.value+1);
                {first}
                {last}
            %%end"#);
            let project=Fixture::new();
            project.package("",layout,"dev","[dependencies.foreign]\npath = \"foreign\"",&app);
            project.package("foreign",layout,"dev","","%%start\n%%end");
            fs::write(project.0.join("foreign/src/source.w"),
                format!("%%start i8 value={input}; %%end")).unwrap();
            for scope in ["--main-flow-only","--declared-package"] {
                for (budget,all) in [("--max-errors=1",false),("--all-errors",true)] {
                    let observed=project.run(&[scope,budget]);
                    let (status,out,err)=match(passes,all) {
                        (true,_) => (53,"last","[last]"),
                        (false,true) => (52,"resultlast","[result][last]"),
                        (false,false) => (52,"result","[result]"),
                    };
                    assert_terminal(&observed,status,out.as_bytes(),err.as_bytes());
                    assert_eq!(project.output().join("result.txt").exists(),!passes);
                    assert_eq!(project.output().join("last.txt").exists(),all||passes);
                    project.clear();
                }
            }
        }
    }
}

#[test]
fn startup_boolean_argument_uses_direct_and_composed_qualified_values() {
    let first=require("result",52,"result.txt").replacen("false","selected",1);
    let last=require("last",53,"last.txt");
    for layout in ["native","wasm-wasip1"] {
        for (argument,input,passes) in [
            ("lib.flag",true,true),("lib.flag",false,false),
            ("!lib.flag",true,false),("!lib.flag",false,true),
            ("lib.flag || lib.other",true,true),("lib.flag || lib.other",false,false),
        ] {
            let app=format!(r#"%%start
                lib=namespace foreign "source.w";
                bool(bool) identity=fn(data) {{ data }};
                bool selected=identity({argument});
                {first}
                {last}
            %%end"#);
            let project=Fixture::new();
            project.package("",layout,"dev","[dependencies.foreign]\npath = \"foreign\"",&app);
            project.package("foreign",layout,"dev","","%%start\n%%end");
            fs::write(project.0.join("foreign/src/source.w"),
                format!("%%start bool flag={input}; bool other=false; %%end")).unwrap();
            for scope in ["--main-flow-only","--declared-package"] {
                for (budget,all) in [("--max-errors=1",false),("--all-errors",true)] {
                    let observed=project.run(&[scope,budget]);
                    let (status,out,err)=match(passes,all) {
                        (true,_) => (53,"last","[last]"),
                        (false,true) => (52,"resultlast","[result][last]"),
                        (false,false) => (52,"result","[result]"),
                    };
                    assert_terminal(&observed,status,out.as_bytes(),err.as_bytes());
                    assert_eq!(project.output().join("result.txt").exists(),!passes);
                    assert_eq!(project.output().join("last.txt").exists(),all||passes);
                    project.clear();
                }
            }
        }
    }
}

#[test]
fn startup_binding_evaluates_real_qualified_arguments_only_in_the_selected_arm() {
    let predicate=require("selected",56,"selected.txt").replacen("false","selected == 7",1);
    let terminal=require("last",57,"last.txt");
    for layout in ["native","wasm-wasip1"] {
        for (flag,input,passes) in [(true,"6",true),(true,"2",false),(false,"2",true)] {
            let app=format!(r#"%%start
                lib=namespace foreign "source.w";
                i8(i8) echo=fn(data) {{ data }};
                i8 selected=if (lib.flag) {{ echo(lib.value+1) }} else {{ echo(7) }};
                {predicate}
                {terminal}
            %%end"#);
            let project=Fixture::new();
            project.package("",layout,"dev","[dependencies.foreign]\npath = \"foreign\"",&app);
            project.package("foreign",layout,"dev","","%%start\n%%end");
            fs::write(project.0.join("foreign/src/source.w"),
                format!("%%start bool flag={flag}; i8 value={input}; %%end")).unwrap();
            for scope in ["--main-flow-only","--declared-package"] {
                for (budget,all) in [("--max-errors=1",false),("--all-errors",true)] {
                    let observed=project.run(&[scope,budget]);
                    let (status,out,err)=match(passes,all) {
                        (true,_) => (57,"last","[last]"),
                        (false,true) => (56,"selectedlast","[selected][last]"),
                        (false,false) => (56,"selected","[selected]"),
                    };
                    assert_terminal(&observed,status,out.as_bytes(),err.as_bytes());
                    assert_eq!(project.output().join("selected.txt").exists(),!passes);
                    assert_eq!(project.output().join("last.txt").exists(),all||passes);
                    project.clear();
                }
            }
        }
    }
}

#[test]
fn startup_branch_uses_the_actual_boolean_return_and_original_qualified_input() {
    let selected=require("taken",58,"taken.txt");
    let other=require("other",59,"other.txt");
    let last=require("last",60,"last.txt");
    for layout in ["native","wasm-wasip1"] {
        for (argument,input,taken) in [
            ("7","2",true),("3","6",false),("lib.value+1","6",true),("lib.value+1","2",false),
        ] {
            let app=format!(r#"%%start
                lib=namespace foreign "source.w";
                bool(i8) ready=fn(data) {{ data==7 }};
                if (ready({argument})) {{ {selected} }} else {{ {other} }};
                {last}
            %%end"#);
            let project=Fixture::new();
            project.package("",layout,"dev","[dependencies.foreign]\npath = \"foreign\"",&app);
            project.package("foreign",layout,"dev","","%%start\n%%end");
            fs::write(project.0.join("foreign/src/source.w"),
                format!("%%start i8 value={input}; %%end")).unwrap();
            for scope in ["--main-flow-only","--declared-package"] {
                for (budget,all) in [("--max-errors=1",false),("--all-errors",true)] {
                    let observed=project.run(&[scope,budget]);
                    let (status,out,err)=match(taken,all) {
                        (true,true) => (58,"takenlast","[taken][last]"),
                        (true,false) => (58,"taken","[taken]"),
                        (false,true) => (59,"otherlast","[other][last]"),
                        (false,false) => (59,"other","[other]"),
                    };
                    assert_terminal(&observed,status,out.as_bytes(),err.as_bytes());
                    assert_eq!(project.output().join("taken.txt").exists(),taken);
                    assert_eq!(project.output().join("other.txt").exists(),!taken);
                    assert_eq!(project.output().join("last.txt").exists(),all);
                    project.clear();
                }
            }
        }
    }
}

#[test]
fn startup_unit_with_real_boolean_arguments_preserves_authored_failure_prefix() {
    let predicate=require("argument",63,"argument.txt").replacen("false","accepted",1);
    let terminal=require("last",64,"last.txt");
    for layout in ["native","wasm-wasip1"] {
        for (argument,input,passes) in [
            ("true",false,true),("false",true,false),
            ("lib.flag",true,true),("lib.flag",false,false),
        ] {
            let app=format!(r#"%%start
                lib=namespace foreign "source.w";
                unit(bool) observe=fn(accepted) {{ {predicate} }};
                observe({argument});
                {terminal}
            %%end"#);
            let project=Fixture::new();
            project.package("",layout,"dev","[dependencies.foreign]\npath = \"foreign\"",&app);
            project.package("foreign",layout,"dev","","%%start\n%%end");
            fs::write(project.0.join("foreign/src/source.w"),
                format!("%%start bool flag={input}; %%end")).unwrap();
            for scope in ["--main-flow-only","--declared-package"] {
                for (budget,all) in [("--max-errors=1",false),("--all-errors",true)] {
                    let observed=project.run(&[scope,budget]);
                    let (status,out,err)=match(passes,all) {
                        (true,_) => (64,"last","[last]"),
                        (false,true) => (63,"argumentlast","[argument][last]"),
                        (false,false) => (63,"argument","[argument]"),
                    };
                    assert_terminal(&observed,status,out.as_bytes(),err.as_bytes());
                    assert_eq!(project.output().join("argument.txt").exists(),!passes);
                    assert_eq!(project.output().join("last.txt").exists(),all||passes);
                    project.clear();
                }
            }
        }
    }
}

#[test]
fn startup_qualified_float_call_preserves_caller_and_selected_owner() {
    let first=require("first",71,"first.txt").replacen("false","input==2.0",1);
    let second=require("second",72,"second.txt");
    let last=require("last",73,"last.txt");
    for output in ["native","wasm-wasip1"] {
        for ty in ["f32","f64"] {
            let project=Fixture::new();
            let source=format!(r#"%%start
                selected=namespace foreign "selected.w";
                other=namespace foreign "other.w";
                selected.observe(1.0);
                {last}
            %%end"#);
            project.package("",output,"dev","[dependencies.foreign]\npath = \"foreign\"",&source);
            project.package("foreign",output,"dev","","%%start %%end");
            fs::write(project.0.join("foreign/src/selected.w"),format!(
                "%%start unit({ty}) observe=fn(input){{ {first} {second} }}; %%end"
            )).unwrap();
            fs::write(project.0.join("foreign/src/other.w"),format!(
                "%%start unit({ty}) observe=fn(input){{ {} }}; %%end",require("wrong",74,"wrong.txt").replacen("false","input==3.0",1)
            )).unwrap();
            for scope in ["--main-flow-only","--declared-package"] {
                for (budget,out,err) in [
                    ("--max-errors=1","first","[first]"),
                    ("--max-errors=2","firstsecond","[first][second]"),
                    ("--all-errors","firstsecondlast","[first][second][last]"),
                ] {
                    let got=project.run(&[scope,budget]);
                    assert_terminal(&got,71,out.as_bytes(),err.as_bytes());
                    assert!(!project.output().join("wrong.txt").exists());
                    assert_eq!(project.output().join("second.txt").exists(),budget!="--max-errors=1");
                    assert_eq!(project.output().join("last.txt").exists(),budget=="--all-errors");
                    project.clear();
                }
            }
        }
    }
}

#[test]
fn startup_float_arguments_preserve_real_ieee_width_and_authored_cap() {
    let predicate=require("width",65,"width.txt")
        .replacen("false","input+0.000000059604644775390625 == 1.0",1);
    let terminal=require("last",66,"last.txt");
    for layout in ["native","wasm-wasip1"] {
        for (ty, argument, input, passes) in [
            ("f32","1.0","0.75",true),("f64","1.0","0.75",false),
            ("f32","lib.value+0.25","0.75",true),("f64","lib.value+0.25","0.75",false),
            ("f32","lib.value","0.5",false),("f64","lib.value","0.5",false),
        ] {
            let app=format!(r#"%%start
                lib=namespace foreign "source.w";
                unit({ty}) observe=fn(input) {{ {predicate} }};
                observe({argument});
                {terminal}
            %%end"#);
            let project=Fixture::new();
            project.package("",layout,"dev","[dependencies.foreign]\npath = \"foreign\"",&app);
            project.package("foreign",layout,"dev","","%%start\n%%end");
            fs::write(project.0.join("foreign/src/source.w"),
                format!("%%start {ty} value={input}; %%end")).unwrap();
            for scope in ["--main-flow-only","--declared-package"] {
                for (budget,all) in [("--max-errors=1",false),("--all-errors",true)] {
                    let observed=project.run(&[scope,budget]);
                    let (status,out,err)=match(passes,all) {
                        (true,_) => (66,"last","[last]"),
                        (false,true) => (65,"widthlast","[width][last]"),
                        (false,false) => (65,"width","[width]"),
                    };
                    assert_terminal(&observed,status,out.as_bytes(),err.as_bytes());
                    assert_eq!(project.output().join("width.txt").exists(),!passes);
                    assert_eq!(project.output().join("last.txt").exists(),all||passes);
                    project.clear();
                }
            }
        }
    }
}

#[test]
fn check_cap_process_preserves_exact_values_beyond_former_passive_nesting_ceiling() {
    let layers = 20;
    let ty = format!("f32{}", "[1]".repeat(layers));
    let read = format!("clone_value{}", "[0]".repeat(layers));
    let obligation = require("deep array", 13, "array.txt").replacen("false", "sample == 0.75", 1);
    for layout in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        let program = |value| format!("%%start {ty} original = {}{value}{}; {ty} clone_value = original; f32 sample = {read}; {obligation} %%end",
            "[".repeat(layers), "]".repeat(layers));
        project.package("", layout, "dev", "", &program("0.75"));
        for (source, expected) in [(program("0.75"), 0), (program("0.5"), 13)] {
            fs::write(project.0.join("src/main.w"), source).unwrap();
            for scope in ["--main-flow-only", "--declared-package"] {
                for mode in [&[][..], &["--all-errors"][..]] {
                    let mut flags = vec![scope];
                    flags.extend(mode);
                    let result = project.run(&flags);
                    assert_eq!(result.status.code(), Some(expected),
                        "{layout} {scope}: {}", String::from_utf8_lossy(&result.stderr));
                    if expected == 13 {
                        assert_terminal(&result, 13, b"deep array", b"[deep array]");
                        assert_eq!(fs::read(project.output().join("array.txt")).unwrap(), b"deep array");
                        project.clear();
                    } else {
                        assert!(!project.output().exists());
                    }
                }
            }
        }
    }
}

#[test]
fn check_cap_process_continues_across_more_than_sixty_four_exact_call_frames() {
    let exact = require("frame", 13, "frame.txt");
    let render = |condition: &str, wrappers: usize| {
        let mut text = format!("%%start\nunit(u8) descend = fn(n) {{ if (n == 1) {{ descend(0); }}; {} }};\n",
            exact.replacen("false", condition, 1));
        for index in 0..wrappers {
            let call = if index == 0 { "descend(1);".to_owned() } else { format!("wrapper{}();", index - 1) };
            text.push_str(&format!("unit() wrapper{index} = fn {{ {call} }};\n"));
        }
        text.push_str(&format!("wrapper{}();\n%%end", wrappers - 1));
        text
    };
    for layout in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        project.package("", layout, "dev", "", &render("n <= 1", 72));
        for (condition, expected) in [("n <= 1", 0), ("n != 0", 13)] {
            fs::write(project.0.join("src/main.w"), render(condition, 72)).unwrap();
            for mode in [&[][..], &["--all-errors"][..]] {
                let mut flags = vec!["--main-flow-only"];
                flags.extend(mode);
                let result = project.run(&flags);
                assert_eq!(result.status.code(), Some(expected),
                    "{layout} {condition}: {}", String::from_utf8_lossy(&result.stderr));
                if expected == 13 {
                    assert_terminal(&result, 13, b"frame", b"[frame]");
                    assert_eq!(fs::read(project.output().join("frame.txt")).unwrap(), b"frame");
                    project.clear();
                } else {
                    assert!(!project.output().exists());
                }
            }
        }
        // These wrappers have no exported entry and descend is called in
        // both of its observed contexts. Package scope adds roots for truly
        // unused or independently callable code, not for an imagined second
        // invocation of an already reached private function.
        for wrappers in [2, 72] {
            for (condition,status) in [("n <= 1",0),("n != 0",13)] {
                fs::write(project.0.join("src/main.w"), render(condition, wrappers)).unwrap();
                for flags in [vec!["--declared-package"],vec!["--declared-package","--all-errors"]] {
                    let report=project.run(&flags);
                    if status==0 {
                        assert_terminal(&report,0,b"",b"");
                        assert!(!project.output().exists());
                    } else {
                        assert_terminal(&report,13,b"frame",b"[frame]");
                        assert_eq!(fs::read(project.output().join("frame.txt")).unwrap(),b"frame");
                        project.clear();
                    }
                }
            }
        }
        if layout=="wasm-wasip1" {
            let export=format!("{DEV_EXPORTS}browser_entry = \"descend\"\n");
            let exported_recursion=render("n <= 1",2).replace("unit(u8) descend","unit(i32) descend");
            project.package("",layout,"dev",&export,&exported_recursion);
            // Wasm exports require an i32/i64/f32/f64 ABI type. This is a
            // genuine independent entry, not an invalid wrapper silently
            // rejected before checking the outside argument domain.
            assert!(!project.run(&["--declared-package","--all-errors"]).status.success());

            // Use the very same exported callable with a good concrete
            // startup argument and a separate arbitrary host argument.
            let independent=require("independent entry",14,"independent-entry.txt")
                .replacen("false","n<=1",1);
            let host_program=render("n <= 1",2).replace("%%end",&format!(
                "unit(i32) host_entry=fn(n) {{ {independent} }};\nhost_entry(1);\n%%end"));
            let wrapper=format!("{DEV_EXPORTS}browser_entry = \"host_entry\"\n");
            project.package("",layout,"dev",&wrapper,&host_program);
            assert_terminal(&project.run(&["--main-flow-only"]),0,b"",b"");
            for flags in [vec!["--declared-package"],vec!["--declared-package","--all-errors"]] {
                assert_terminal(&project.run(&flags),14,b"independent entry",b"[independent entry]");
                assert_eq!(fs::read(project.output().join("independent-entry.txt")).unwrap(),
                    b"independent entry");
                project.clear();
            }
        }
    }
}

#[test]
fn check_cap_process_pointer_proof_does_not_depend_on_unrelated_module_size() {
    let failure = require("wrong epoch", 13, "epoch.txt");
    let harmless = (0..34).map(|index| {
        let bindings = (1..=20).map(|local| format!("u32 n{local} = n{} +@ 1;", local - 1))
            .collect::<Vec<_>>().join(" ");
        format!("u32(u32) unused{index}=fn(n0){{ {bindings} n20 }};")
    }).collect::<Vec<_>>().join("\n");
    let program = format!(r#"%%start
        {harmless}
        struct copy Unrelated {{ u8 count; }}
        enum Status {{ waiting; ready; }}
        unit(*!u32) advance = fn(cell) {{ *cell = *cell +@ 1; }};
        proof epoch for advance(p) -> () ensures (*p == core.old(*p) +@ 1) {{}}
        unit() start = fn {{
            u32 local = 4294967295;
            advance(&!local);
            advance(&!local);
            {}
        }};
        start();
    %%end"#, failure.replacen("false", "local == 1", 1));
    for layout in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        project.package("", layout, "dev", "", &program);
        for scope in ["--main-flow-only", "--declared-package"] {
            assert_terminal(&project.run(&[scope]), 0, b"", b"");
            assert!(!project.output().exists());
        }
        let refuted = program.replace("local == 1", "local == 0");
        fs::write(project.0.join("src/main.w"), &refuted).unwrap();
        for scope in ["--main-flow-only", "--declared-package"] {
            assert_terminal(&project.run(&[scope]), 13, b"wrong epoch", b"[wrong epoch]");
            assert_eq!(fs::read(project.output().join("epoch.txt")).unwrap(), b"wrong epoch");
            project.clear();
        }
        // A false theorem lends no authority to publish the requirement.
        let wrong = refuted.replace("core.old(*p) +@ 1", "core.old(*p) +@ 2");
        fs::write(project.0.join("src/main.w"), wrong).unwrap();
        for scope in ["--main-flow-only", "--declared-package"] {
            assert_terminal(&project.run(&[scope]), 2, b"",
                b"wosy: check: unsupported analysis; no result published\n");
            assert!(!project.output().exists());
        }
    }
}

#[test]
fn check_cap_process_reaches_ranked_initializer_with_six_typed_arguments() {
    let requirement = require("six axes", 13, "six.txt");
    let program = format!(r#"%%start
        u8(u8,u8,u8,u8,u8,u8) descend = fn(n, a, b, c, d, e) {{
            if (n > 0) {{ descend(n-1,a,b,c,d,e) }} else {{ 7 }}
        }};
        proof rank for descend(n,a,b,c,d,e) -> (out)
            where (n<=3 && a==1 && b==2 && c==3 && d==4 && e==5)
            ensures (out==7) decreases (a,b,c,d,e,n) {{
            if (n>0) {{ core.use(rank(n-1,a,b,c,d,e)); }} else {{ core.show(out==7); }}
        }}
        u8 last=5;
        u8 sample=descend(3,1,2,3,4,last);
        {}
    %%end"#, requirement.replacen("false", "sample==7", 1));
    for layout in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        project.package("", layout, "dev", "", &program);
        for (source, expected) in [
            (program.clone(), 0),
            (program.replace("sample==7", "sample==8"), 13),
            (program.replace("descend(3,1,2,3,4,last)", "descend(3,1,2,3,4,6)"), 2),
        ] {
            fs::write(project.0.join("src/main.w"), source).unwrap();
            for scope in ["--main-flow-only", "--declared-package"] {
                for mode in [&[][..], &["--all-errors"][..]] {
                    let mut flags = vec![scope];
                    flags.extend(mode);
                    let result = project.run(&flags);
                    assert_eq!(result.status.code(), Some(expected),
                        "{layout} {scope}: {}", String::from_utf8_lossy(&result.stderr));
                    if expected == 13 {
                        assert_terminal(&result, 13, b"six axes", b"[six axes]");
                        assert_eq!(fs::read(project.output().join("six.txt")).unwrap(), b"six axes");
                        project.clear();
                    } else {
                        assert!(result.stdout.is_empty() && !project.output().exists());
                    }
                }
            }
        }
    }
}

#[test]
fn check_cap_process_finds_exact_wide_pair_boundary() {
    let text = r#"%%start
        (u64, u64)(u64, u64, i32, i32, u64, i64) duo = fn(a, b, c, d, e, f) { c; d; e; f; a, b };
        proof cmp for duo(entry_left, entry_right, c0, d0, e0, f0) -> (first, second)
            where ((entry_left <= 281474976710656 && entry_right >= 281474976710656)
                && ((c0 == 7 && d0 == -3) && (e0 == 11 && f0 == -23)))
            ensures (first <= second) {}
    %%end"#;
    for layout in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        project.package("", layout, "dev", "", text);
        let modes = [&["--declared-package"][..], &["--declared-package", "--all-errors"][..]];
        for flags in modes {
            assert_terminal(&project.run(flags), 0, b"", b"");
            assert!(!project.output().exists());
        }
        let changed = text.replace("first <= second", "first < second");
        fs::write(project.0.join("src/main.w"), changed).unwrap();
        assert_terminal(&project.run(&["--main-flow-only"]), 0, b"", b"");
        for flags in modes {
            let result = project.run(flags);
            let stderr = String::from_utf8_lossy(&result.stderr);
            assert_eq!(result.status.code(), Some(1), "{layout}: {stderr}");
            assert!(stderr.contains("a = 281474976710656, b = 281474976710656, c = 7, d = -3, e = 11, f = -23"),
                "{layout}: {stderr}");
            assert!(result.stdout.is_empty() && !project.output().exists());
        }
        let authored = text.replace("%%end", &format!("{}\n{}\n%%end",
            require("original", 13, "original.txt"), require("later", 17, "later.txt")));
        fs::write(project.0.join("src/main.w"), &authored).unwrap();
        assert_terminal(&project.run(&["--declared-package"]), 13, b"original", b"[original]");
        assert_eq!(fs::read(project.output().join("original.txt")).unwrap(), b"original");
        assert!(!project.output().join("later.txt").exists());
        project.clear();
        assert_terminal(&project.run(&["--declared-package", "--max-errors", "2"]), 13,
            b"originallater", b"[original][later]");
        assert_eq!(fs::read(project.output().join("later.txt")).unwrap(), b"later");
        project.clear();
        fs::write(project.0.join("src/main.w"), authored.replace("first <= second", "first < second")).unwrap();
        for flags in [&["--declared-package", "--max-errors", "3"][..],
                      &["--declared-package", "--all-errors"][..]] {
            let result = project.run(flags);
            assert_eq!(result.status.code(), Some(13), "{result:?}");
            assert_eq!(result.stdout, b"originallater");
            let stderr = String::from_utf8_lossy(&result.stderr);
            assert!(stderr.starts_with("[original][later]")
                && stderr.contains("a = 281474976710656, b = 281474976710656"), "{layout}: {stderr}");
            assert_eq!(fs::read(project.output().join("later.txt")).unwrap(), b"later");
            project.clear();
        }
    }
}

#[test]
fn check_cap_process_proves_sparse_radix_preimage_without_enumerating_the_interval() {
    let guard = require("radix failure", 13, "radix.txt").replacen("false", "key != -20", 1);
    let program = format!(r#"%%start
        f32(i32, i32, i32) query = fn(key, row, column) {{
            i32 route = key / 16;
            i32 leg = key % 16;
            if (row == -1 && column == 0) {{
                if (route < 0 && leg == -3) {{ {guard} 1.0 }} else {{ 0.0 }}
            }} else {{ 0.0 }}
        }};
    %%end"#);
    for layout in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        project.package("", layout, "dev", "", &program);
        let checks = [&["--declared-package"][..], &["--declared-package", "--all-errors"][..]];
        for flags in checks {
            assert_terminal(&project.run(flags), 0, b"", b"");
            assert!(!project.output().exists());
        }
        fs::write(project.0.join("src/main.w"), program.replace("key != -20", "key != -19")).unwrap();
        for flags in checks {
            assert_terminal(&project.run(flags), 13, b"radix failure", b"[radix failure]");
            assert_eq!(fs::read(project.output().join("radix.txt")).unwrap(), b"radix failure");
            project.clear();
        }
        let selected = program.replace("core.require(key != -20", "core.narrow(key == -19")
            .replace("1.0 } else", &format!("{} 1.0 }} else",
                require("later", 17, "later.txt").replacen("false", "key == -19", 1)));
        fs::write(project.0.join("src/main.w"), &selected).unwrap();
        for flags in checks {
            assert_terminal(&project.run(flags), 0, b"", b"");
            assert!(!project.output().exists());
        }
        let impossible = selected.replace("core.narrow(key == -19", "core.narrow(key == -20");
        fs::write(project.0.join("src/main.w"), impossible).unwrap();
        for flags in checks {
            assert_terminal(&project.run(flags), 13, b"radix failure", b"[radix failure]");
            assert!(!project.output().join("later.txt").exists());
            project.clear();
        }
        let compound = program.replace("key != -20", "key != -20 && (route >= 0 || leg == -3)");
        fs::write(project.0.join("src/main.w"), &compound).unwrap();
        for flags in checks {
            assert_terminal(&project.run(flags), 0, b"", b"");
            assert!(!project.output().exists());
        }
        let compound = compound.replace("key != -20", "key != -19");
        fs::write(project.0.join("src/main.w"), compound).unwrap();
        for flags in checks {
            assert_terminal(&project.run(flags), 13, b"radix failure", b"[radix failure]");
            project.clear();
        }
        let narrow_compound = selected.replace("core.narrow(key == -19",
            "core.narrow((key == -19 && route < 0)");
        fs::write(project.0.join("src/main.w"), &narrow_compound).unwrap();
        for flags in checks {
            assert_terminal(&project.run(flags), 0, b"", b"");
            assert!(!project.output().exists());
        }
        let impossible = narrow_compound.replace("key == -19 && route < 0", "key == -20 && route < 0");
        fs::write(project.0.join("src/main.w"), impossible).unwrap();
        for flags in checks {
            assert_terminal(&project.run(flags), 13, b"radix failure", b"[radix failure]");
            assert!(!project.output().join("later.txt").exists());
            project.clear();
        }
        assert_terminal(&project.run(&["--main-flow-only"]), 0, b"", b"");
        assert!(!project.output().exists());
    }
}

#[test]
fn check_cap_process_keeps_required_paths_before_exact_finite_float_tails() {
    fn balanced_sum(level: usize) -> String {
        if level == 0 { return "-(0.5-0.75)".into(); }
        let subtree = balanced_sum(level - 1);
        format!("({subtree}+{subtree})")
    }
    let requirement = require("finite tail", 13, "finite-tail.txt").replacen("false", "key != 19", 1);
    let tail = balanced_sum(7);
    let program = format!(r#"%%start
        f32(i32, i32) exact = fn(key, row) {{
            if (key == 19 && row == -1) {{ {requirement} {tail} }} else {{ 0.0 }}
        }};
    %%end"#);
    for (layout, float) in [("native", "f32"), ("native", "f64"), ("wasm-wasip1", "f32"), ("wasm-wasip1", "f64")] {
        let program = program.replace("f32", float);
        let project = Fixture::new();
        project.package("", layout, "dev", "", &program);
        let checks = [&["--declared-package"][..], &["--declared-package", "--all-errors"][..]];
        for flags in checks {
            assert_terminal(&project.run(flags), 13, b"finite tail", b"[finite tail]");
            assert_eq!(fs::read(project.output().join("finite-tail.txt")).unwrap(), b"finite tail");
            project.clear();
        }
        fs::write(project.0.join("src/main.w"), program.replace(&tail, "1.0 / 0.0")).unwrap();
        for flags in checks {
            assert_eq!(project.run(flags).status.code(), Some(2));
            assert!(!project.output().exists());
        }
    }
}

#[test]
fn check_cap_process_walks_wide_typed_relational_require_without_full_partition() {
    let anchor = 281474976710656u64;
    let requirement = require("ordered pair", 13, "ordered.txt").replacen("false", "a <= b", 1);
    let program = format!(r#"%%start
        f32(u64, u64) threshold = fn(a, b) {{
            if (a <= {anchor} && b >= {anchor}) {{ {requirement} 1.0 }} else {{ 0.0 }}
        }};
    %%end"#);
    for layout in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        project.package("", layout, "dev", "", &program);
        let checks = [&["--declared-package"][..], &["--declared-package", "--all-errors"][..]];
        for flags in checks {
            assert_terminal(&project.run(flags), 0, b"", b"");
            assert!(!project.output().exists());
        }
        fs::write(project.0.join("src/main.w"), program.replace("a <= b", "a < b")).unwrap();
        for flags in checks {
            assert_terminal(&project.run(flags), 13, b"ordered pair", b"[ordered pair]");
            assert_eq!(fs::read(project.output().join("ordered.txt")).unwrap(), b"ordered pair");
            project.clear();
        }
        fs::write(project.0.join("src/main.w"), program.replace("a <= b", "!(a > b)")).unwrap();
        for flags in checks {
            assert_terminal(&project.run(flags), 0, b"", b"");
            assert!(!project.output().exists());
        }
        fs::write(project.0.join("src/main.w"), program.replace("a <= b", "!(a >= b)")).unwrap();
        for flags in checks {
            assert_terminal(&project.run(flags), 13, b"ordered pair", b"[ordered pair]");
            project.clear();
        }
        assert_terminal(&project.run(&["--main-flow-only"]), 0, b"", b"");
        assert!(!project.output().exists());
    }
}

#[test]
fn dormant_float_relational_requirement_keeps_exact_typed_boundary_witness() {
    use wosy_compiler::{
        derive_scalar_declarations_from_cst, parse_source, prepare_loaded_scalar_ordered_local_proof_contexts,
        ScalarCheckerScope, ScalarPreparationInputs, ScalarTargetLayout,
    };
    let owner = wosy_syntax::SourceIdentity::new("local".into(), "demo".into(), "src/main.w".into(),
        "dormant-relational-wide".into());
    let edge = 281474976710656u64;
    let edge_text = edge.to_string();
    const OUTPUT: &str = r#"{ .stdout = ""; .stderr = "unexpected state"; .code = 1; .files = []; }"#;
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for (claim, expected) in [("a <= b", false), ("!(a > b)", false), ("a < b", true), ("!(a >= b)", true)] {
            let text = format!(r#"%%start
                f32(u64, u64) threshold = fn(a, b) {{
                    if (a <= {edge} && b >= {edge}) {{
                        core.require({claim}, {OUTPUT}); 1.0
                    }} else {{ 0.0 }}
                }};
            %%end"#);
            let prepare = || {
                let parsed = parse_source(owner.clone(), text.clone(), &[]);
                assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
                prepare_loaded_scalar_ordered_local_proof_contexts(
                    vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
                    [], vec![owner.clone()], ScalarPreparationInputs { target_layout: layout },
                    ScalarCheckerScope::CurrentPackage, Vec::new(),
                ).unwrap()
            };
            let capped = prepare().run_private_authored_root(std::num::NonZeroUsize::MIN).unwrap().0;
            let full = prepare().run().unwrap();
            assert!(capped.active && full.active);
            assert_eq!(capped.directives, full.directives);
            assert_eq!(full.directives.len(), usize::from(expected));
            if let [failure] = full.directives.as_slice() {
                assert_eq!(failure.witness.row_count(), 1);
                for axis in 0..2 {
                    assert!(failure.witness.intervals_at(0, axis).unwrap()
                        .map(|(lo, hi)| (lo.to_string(), hi.to_string()))
                        .eq([(edge_text.clone(), edge_text.clone())]));
                }
            }
        }
    }
}

#[test]
fn check_cap_process_keeps_short_circuit_order_through_nested_typed_continuations() {
    // Alternate AND/OR levels with contradictory left operands on OR and
    // exhaustive ones on AND. Mutate the required terminal bound.
    fn chain(limit: &str) -> String {
        (0..36).fold(format!("a {limit} 255"), |line, at| {
            if at % 2 == 0 {
                format!("((a < 255 || a == 255) && {line})")
            } else {
                format!("((a < 255 && a == 255) || {line})")
            }
        })
    }
    for layout in ["native", "wasm-wasip1"] {
        let fixture = Fixture::new();
        let failure = r#"core.require(false, {.stdout = "ordered terminal"; .stderr = "[ordered terminal]"; .code = 13; .files = [];});"#;
        let program = |limit| format!(r#"%%start
            f32(u8) threshold = fn(a) {{
                if (a == 255 || (a <= 10 && a >= 0)) {{
                    {} 1.0
                }} else {{0.0}}
            }};
        %%end"#, failure.replacen("false", &chain(limit), 1));
        for (relation, code) in [("<=", 0), ("<", 13)] {
            fixture.package("", layout, "dev", "", &program(relation));
            for args in [vec!["--declared-package"], vec!["--declared-package", "--all-errors"]] {
                let out = fixture.run(&args);
                let (stdout, stderr) = if code == 0 { (&b""[..], &b""[..]) }
                    else { (&b"ordered terminal"[..], &b"[ordered terminal]"[..]) };
                assert_terminal(&out, code, stdout, stderr);
            }
        }
    }
}

#[test]
fn wide_authored_array_witness_tree_keeps_its_deepest_real_cell_diagnostic() {
    use wosy_compiler::{
        check_loaded_scalar_ordered_local_proof_contexts, parse_proof_source,
        ScalarCheckerScope, ScalarPreparationInputs, ScalarTargetLayout,
    };
    let owner = wosy_syntax::SourceIdentity::new("local".into(), "app".into(), "src/main.w".into(),
        "wide-authored-array-witness-tree".into());
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for scope in [ScalarCheckerScope::CurrentPackage, ScalarCheckerScope::MainFlowOnly] {
            for index in [0, 1] {
                let depth = 26;
                let tree = (0..depth).rev().fold(format!("core.witness({index});"), |tail, entry| {
                    format!("if (entry == {entry}) {{ core.witness(0); }} else {{ {tail} }}")
                });
                let invocation = if scope == ScalarCheckerScope::MainFlowOnly {
                    "u8[2] result = make(26);"
                } else { "" };
                let text = format!(r#"%%start
                    u8[2](u8) make = fn(value) {{ if (value <= 26) {{ [7, 0] }} else {{ [0, 0] }} }};
                    proof cells for make(entry) -> (items)
                        where (entry <= 26)
                        ensures (exists (u64 i where i < 2) {{ items[i] == 7 }})
                    {{ {tree} }}
                    {invocation}
                %%end"#);
                let (_, catalog) = parse_proof_source(owner.clone(), text.clone(), &[]).ok().unwrap();
                let report = check_loaded_scalar_ordered_local_proof_contexts(
                    Vec::new(), [(catalog, Vec::new())], vec![owner.clone()],
                    ScalarPreparationInputs { target_layout: layout }, scope, Vec::new(),
                ).unwrap();
                assert!(report.active);
                if index == 0 {
                    assert!(report.aggregate_diagnostics.is_empty());
                } else {
                    let [failed] = report.aggregate_diagnostics.as_slice() else { panic!("one real failing cell") };
                    let exact = failed.failed_step.as_ref().unwrap().range;
                    assert_eq!(&text[exact.start as usize..exact.end as usize], "core.witness(1)");
                    let cell = failed.cell.as_ref().unwrap();
                    assert_eq!((cell.index.to_string(), cell.value.to_string()), ("1".into(), "0".into()));
                    assert!(failed.witness.intervals_at(0, 0).unwrap()
                        .map(|(lo, hi)| (lo.to_string(), hi.to_string()))
                        .eq([("26".into(), "26".into())]));
                }
            }
        }
    }
}

#[test]
fn wide_quantified_guard_derives_exact_sparse_domain_without_a_cst_depth_cap() {
    use wosy_compiler::{
        check_loaded_scalar_ordered_local_proof_contexts, parse_proof_source,
        ScalarCheckerScope, ScalarPreparationInputs, ScalarTargetLayout,
    };
    let owner = wosy_syntax::SourceIdentity::new("local".into(), "app".into(), "src/main.w".into(),
        "wide-quantified-guard".into());
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for scope in [ScalarCheckerScope::CurrentPackage, ScalarCheckerScope::MainFlowOnly] {
            for maximum in [1, 2] {
                let guard = format!("{}(i > {maximum}) && (i == 0 || i == 1 || i == 2) && !(i == 4 || i == 3)",
                    "!".repeat(71));
                let invocation = if scope == ScalarCheckerScope::MainFlowOnly {
                    "u8[3] observed = make();"
                } else { "" };
                let text = format!(r#"%%start
                    u8[3]() make = fn {{ [7, 7, 0] }};
                    proof cells for make() -> (items)
                        forall (u64 i where {guard})
                        ensures (items[i] == 7) {{}}
                    {invocation}
                %%end"#);
                let (_, catalog) = parse_proof_source(owner.clone(), text, &[]).ok().unwrap();
                let report = check_loaded_scalar_ordered_local_proof_contexts(
                    Vec::new(), [(catalog, Vec::new())], vec![owner.clone()],
                    ScalarPreparationInputs { target_layout: layout }, scope, Vec::new(),
                ).unwrap();
                assert!(report.active);
                if maximum == 1 {
                    assert!(report.aggregate_diagnostics.is_empty());
                } else {
                    let [failed] = report.aggregate_diagnostics.as_slice() else { panic!("only cell 2 can refute") };
                    let cell = failed.cell.as_ref().unwrap();
                    assert_eq!((cell.index.to_string(), cell.value.to_string()), ("2".into(), "0".into()));
                }
            }
        }
    }
}

#[test]
fn proof_where_intersects_multiple_wide_unions_before_exact_array_witnesses() {
    use wosy_compiler::{
        check_loaded_scalar_ordered_local_proof_contexts, parse_proof_source,
        ScalarCheckerScope, ScalarPreparationInputs, ScalarTargetLayout,
    };
    let owner = wosy_syntax::SourceIdentity::new("local".into(), "app".into(), "src/main.w".into(),
        "typed-compound-where".into());
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for scope in [ScalarCheckerScope::CurrentPackage, ScalarCheckerScope::MainFlowOnly] {
            for broadened in [false, true] {
                let candidate = if broadened { "|| input == 2" } else { "" };
                let invocation = if scope == ScalarCheckerScope::MainFlowOnly {
                    "u8[2] observed = make(1); u8[2] alternate = make(2);"
                } else { "" };
                let text = format!(r#"%%start
                    u8[2](u8) make = fn(value) {{ if (value == 2) {{ [0, 0] }} else {{ [7, 0] }} }};
                    proof cells for make(input) -> (items)
                        where ((input == 0 || input == 1 || input == 2 || input == 3)
                            && (input == 1 || input == 3 || input == 4 {candidate})
                            && !(input == 0 || input == 4))
                        forall (u64 i where i == 0)
                        ensures (items[i] == 7) {{}}
                    {invocation}
                %%end"#);
                let (_, catalog) = parse_proof_source(owner.clone(), text, &[]).ok().unwrap();
                let outcome = check_loaded_scalar_ordered_local_proof_contexts(
                    Vec::new(), [(catalog, Vec::new())], vec![owner.clone()],
                    ScalarPreparationInputs { target_layout: layout }, scope, Vec::new(),
                ).unwrap();
                assert!(outcome.active);
                if broadened {
                    let [failed] = outcome.aggregate_diagnostics.as_slice() else { panic!("only input 2 can refute") };
                    assert!(failed.witness.intervals_at(0, 0).unwrap()
                        .map(|(lo, hi)| (lo.to_string(), hi.to_string()))
                        .eq([("2".into(), "2".into())]));
                    let cell = failed.cell.as_ref().unwrap();
                    assert_eq!((cell.index.to_string(), cell.value.to_string()), ("0".into(), "0".into()));
                } else {
                    assert!(outcome.aggregate_diagnostics.is_empty());
                }
            }
        }
    }
}

#[test]
fn proof_where_keeps_independent_and_coupled_domains_exact() {
    use wosy_compiler::{
        check_loaded_scalar_ordered_local_proof_contexts, parse_proof_source, ScalarCheckerScope,
        ScalarPreparationInputs, ScalarTargetLayout,
    };
    let owner = wosy_syntax::SourceIdentity::new("local".into(), "app".into(), "src/main.w".into(),
        "typed-independent-proof-where".into());
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let verify = |filter: &str, scope| {
            let invoke = if scope == ScalarCheckerScope::MainFlowOnly {
                "u8[2] accepted = make(0, 3); u8[2] alternate = make(2, 3);"
            } else { "" };
            let text = format!(r#"%%start
                u8[2](u8, u8) make = fn(a, b) {{ if (a == 2 && b == 3) {{ [0, 0] }} else {{ [7, 0] }} }};
                proof cells for make(left, right) -> (items)
                    where ({filter})
                    forall (u64 i where i == 0)
                    ensures (items[i] == 7) {{}}
                {invoke}
            %%end"#);
            let (_, catalog) = parse_proof_source(owner.clone(), text, &[]).ok().unwrap();
            check_loaded_scalar_ordered_local_proof_contexts(
                Vec::new(), [(catalog, Vec::new())], vec![owner.clone()],
                ScalarPreparationInputs { target_layout: layout }, scope, Vec::new(),
            )
        };
        for scope in [ScalarCheckerScope::CurrentPackage, ScalarCheckerScope::MainFlowOnly] {
            let valid = verify("(left == 0 || left == 1) && (right == 3 || right == 4)", scope).unwrap();
            assert!(valid.active && valid.aggregate_diagnostics.is_empty());
            let alternate = verify("left <= 1 || right == 4", scope).unwrap();
            assert!(alternate.active && alternate.aggregate_diagnostics.is_empty());
            for filter in [
                "(left == 0 || left == 1 || left == 2) && (right == 3 || right == 4)",
                "left == 2 || right == 3",
            ] {
                let bad = verify(filter, scope).unwrap();
                let [failure] = bad.aggregate_diagnostics.as_slice() else { panic!("one failing input pair: {filter}") };
                for (axis, value) in [2, 3].into_iter().enumerate() {
                    assert!(failure.witness.intervals_at(0, axis).unwrap()
                        .map(|(lo, hi)| (lo.to_string(), hi.to_string()))
                        .eq([(value.to_string(), value.to_string())]));
                }
            }
        }
    }
}

#[test]
fn wide_array_proof_cohort_preserves_coupled_boxes_without_folding_marginals() {
    use wosy_compiler::{
        check_loaded_scalar_ordered_local_proof_contexts, parse_proof_source,
        ScalarCheckerScope, ScalarPreparationInputs, ScalarTargetLayout,
    };
    let owner = wosy_syntax::SourceIdentity::new("local".into(), "app".into(), "src/main.w".into(),
        "typed-four-formal-array-cohort".into());
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for scope in [ScalarCheckerScope::CurrentPackage, ScalarCheckerScope::MainFlowOnly] {
            for broadened in [false, true] {
                let extra = if broadened { 1 } else { 0 };
                let entered = if scope == ScalarCheckerScope::MainFlowOnly {
                    "u8[2] actual = make(0, 2, 3, 4); u8[2] outside = make(1, 2, 3, 4);"
                } else { "" };
                let text = format!(r#"%%start
                    u8[2](u8, u8, u8, u8) make = fn(a, b, c, d) {{
                        if (a == 1 && b == 2 && c == 3 && d == 4) {{ [0, 0] }} else {{ [7, 0] }}
                    }};
                    proof first for make(a,b,c,d) -> (items)
                        where (a <= 2 && b <= 1 && c == 3 && d == 4)
                        forall (u64 i where i == 0) ensures (items[i] == 7) {{}}
                    proof second for make(a,b,c,d) -> (items)
                        where (a <= {extra} && b >= 2 && c == 3 && d == 4)
                        forall (u64 i where i == 0) ensures (items[i] == 7) {{}}
                    {entered}
                %%end"#);
                let (_, catalog) = parse_proof_source(owner.clone(), text.clone(), &[]).ok().unwrap();
                let receipt = check_loaded_scalar_ordered_local_proof_contexts(
                    Vec::new(), [(catalog, Vec::new())], vec![owner.clone()],
                    ScalarPreparationInputs { target_layout: layout }, scope, Vec::new(),
                ).unwrap();
                assert!(receipt.active);
                if broadened {
                    let [failure] = receipt.aggregate_diagnostics.as_slice() else { panic!("only second proof applies to failing tuple") };
                    let proof = failure.proof.range;
                    assert!(text[proof.start as usize..proof.end as usize].starts_with("proof second"));
                    for (axis, value) in [1, 2, 3, 4].into_iter().enumerate() {
                        assert!(failure.witness.intervals_at(0, axis).unwrap()
                            .map(|(lo, hi)| (lo.to_string(), hi.to_string()))
                            .eq([(value.to_string(), value.to_string())]));
                    }
                } else {
                    assert!(receipt.aggregate_diagnostics.is_empty());
                }
            }
        }
    }
}

#[test]
fn authored_array_branches_keep_their_wide_exact_startup_arguments() {
    use wosy_compiler::{
        check_loaded_scalar_ordered_local_proof_contexts, parse_proof_source,
        ScalarCheckerScope, ScalarPreparationInputs, ScalarTargetLayout,
    };
    let owner = wosy_syntax::SourceIdentity::new("local".into(), "app".into(), "src/main.w".into(),
        "typed-wide-array-witness-branch".into());
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for scope in [ScalarCheckerScope::CurrentPackage, ScalarCheckerScope::MainFlowOnly] {
            for selected in [0, 1] {
                let reached = if scope == ScalarCheckerScope::MainFlowOnly {
                    "u8[2] early = make(0, 2, 3, 4); u8[2] late = make(1, 2, 3, 4);"
                } else { "" };
                let text = format!(r#"%%start
                    u8[2](u8, u8, u8, u8) make = fn(a, b, c, d) {{
                        if (a == 1 && b == 2 && c == 3 && d == 4) {{ [0, 7] }} else {{ [7, 0] }}
                    }};
                    proof pick for make(a,b,c,d) -> (items)
                        where (a <= 1 && b == 2 && c == 3 && d == 4)
                        ensures (exists (u64 i where i < 2) {{ items[i] == 7 }})
                    {{ if (a == 1) {{ core.witness({selected}); }} else {{ core.witness(0); }} }}
                    {reached}
                %%end"#);
                let (_, catalog) = parse_proof_source(owner.clone(), text.clone(), &[]).ok().unwrap();
                let receipt = check_loaded_scalar_ordered_local_proof_contexts(
                    Vec::new(), [(catalog, Vec::new())], vec![owner.clone()],
                    ScalarPreparationInputs { target_layout: layout }, scope, Vec::new(),
                ).unwrap();
                assert!(receipt.active);
                if selected == 1 {
                    assert!(receipt.aggregate_diagnostics.is_empty());
                } else {
                    let [failure] = receipt.aggregate_diagnostics.as_slice() else { panic!("only the chosen branch may fail") };
                    let step = failure.failed_step.as_ref().unwrap().range;
                    assert!(step.start < text.rfind("core.witness(0)").unwrap() as u32);
                    let cell = failure.cell.as_ref().unwrap();
                    assert_eq!((cell.index.to_string(), cell.value.to_string()), ("0".into(), "0".into()));
                    for (axis, value) in [1, 2, 3, 4].into_iter().enumerate() {
                        assert!(failure.witness.intervals_at(0, axis).unwrap()
                            .map(|(lo, hi)| (lo.to_string(), hi.to_string()))
                            .eq([(value.to_string(), value.to_string())]));
                    }
                }
            }
        }
    }
}

#[test]
fn signed_radix_lexical_requirements_select_actual_correlated_keys() {
    use wosy_compiler::{
        derive_scalar_declarations_from_cst, parse_source, prepare_loaded_scalar_ordered_local_proof_contexts,
        ScalarCheckerScope, ScalarPreparationInputs, ScalarTargetLayout,
    };
    let owner = wosy_syntax::SourceIdentity::new("local".into(), "app".into(), "src/main.w".into(),
        "signed-radix-lexical-terms".into());
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prove = |region: &str, claim: &str, key: Option<i32>| {
            let quotient = if claim.contains("quotient") { "i32 quotient = key / 7;" } else { "" };
            let residue = if claim.contains("residue") { "i32 residue = key % 7;" } else { "" };
            let text = format!(r#"%%start
                f32(i32) query = fn(key) {{
                    {quotient}
                    {residue}
                    if ({region}) {{
                        core.require({claim}, {{.stdout="";.stderr="radix relation";.code=13;.files=[];}});
                        1.0
                    }} else {{ 0.0 }}
                }};
            %%end"#);
            let prepare = || {
                let parsed = parse_source(owner.clone(), text.clone(), &[]);
                assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
                prepare_loaded_scalar_ordered_local_proof_contexts(
                    vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
                    [], vec![owner.clone()], ScalarPreparationInputs { target_layout }, ScalarCheckerScope::CurrentPackage, Vec::new(),
                ).unwrap()
            };
            let [first, all] = [prepare().run_private_authored_root(std::num::NonZeroUsize::MIN).unwrap().0,
                prepare().run().unwrap()];
            assert!(first.active && all.active);
            assert_eq!(first.directives, all.directives);
            assert_eq!(all.directives.len(), usize::from(key.is_some()));
            if let (Some(key), [failure]) = (key, &all.directives[..]) {
                let exact = key.to_string();
                assert!(failure.witness.intervals_at(0, 0).unwrap()
                    .map(|(lo, hi)| (lo.to_string(), hi.to_string()))
                    .eq([(exact.clone(), exact)]));
            }
        };
        prove("key >= 500", "quotient > residue", None);
        prove("key >= 500", "quotient < residue", Some(500));
        prove("key <= -500", "quotient < residue", None);
        prove("key <= -500", "!(residue > quotient)", Some(i32::MIN));
        // Each key is congruent to its remainder, but the two numeric
        // coordinates coincide only when the quotient is zero.
        prove("key >= 0", "key >= residue", None);
        prove("key >= 0", "key > residue", Some(0));
        prove("key <= -500", "key < quotient", None);
        prove("key <= -500", "key > quotient", Some(i32::MIN));
        prove("key <= -500", "key < quotient && quotient < residue", None);
        prove("key <= -500", "key > quotient || quotient > residue", Some(i32::MIN));
    }
}

#[test]
fn signed_radix_lexical_requirements_preserve_finite_comparison_with_an_independent_axis() {
    use wosy_compiler::{
        derive_scalar_declarations_from_cst, parse_source, prepare_loaded_scalar_ordered_local_proof_contexts,
        ScalarCheckerScope, ScalarPreparationInputs, ScalarTargetLayout,
    };
    let owner = wosy_syntax::SourceIdentity::new("local".into(), "app".into(), "src/main.w".into(),
        "signed-radix-independent-axis".into());
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for (predicate, fails) in [("resid <= limit", false), ("resid > limit", true)] {
            let text = format!(r#"%%start
                f32(i32, i32) query = fn(key,limit) {{
                    i32 resid = key % 7;
                    if (key >= 0 && key <= 2 && limit == 2) {{
                        core.require({predicate}, {{.stdout="";.stderr="independent limit";.code=13;.files=[];}});
                        1.0
                    }} else {{ 0.0 }}
                }};
            %%end"#);
            let parsed = parse_source(owner.clone(), text, &[]);
            assert!(parsed.diagnostics.is_empty());
            let outcome = prepare_loaded_scalar_ordered_local_proof_contexts(
                vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
                [], vec![owner.clone()], ScalarPreparationInputs { target_layout }, ScalarCheckerScope::CurrentPackage, Vec::new(),
            ).unwrap().run().unwrap();
            assert!(outcome.active);
            assert_eq!(outcome.directives.len(), usize::from(fails));
            if let [failure] = outcome.directives.as_slice() {
                for (axis, value) in [0, 2].into_iter().enumerate() {
                    assert!(failure.witness.intervals_at(0, axis).unwrap()
                        .map(|(lo, hi)| (lo.to_string(), hi.to_string()))
                        .eq([(value.to_string(), value.to_string())]));
                }
            }
        }
    }
}

#[test]
fn wide_extended_integer_identities_keep_the_actual_correlations_and_checked_floor() {
    use wosy_compiler::{
        derive_scalar_declarations_from_cst, parse_source, prepare_loaded_scalar_ordered_local_proof_contexts,
        ScalarCheckerScope, ScalarPreparationInputs, ScalarTargetLayout,
    };
    let owner = wosy_syntax::SourceIdentity::new("local".into(), "app".into(), "src/main.w".into(),
        "wide-extended-integer-identities".into());
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let run = |guard: &str, operation: &str, claim: &str| {
            let alias = if operation.contains("alias_key") || claim.contains("alias_key") {
                "i32 alias_key = key;"
            } else { "" };
            let unit = if operation.contains("one") { "i32 one = 1;" } else { "" };
            let src = format!(r#"%%start
                f32(i32) query = fn(key) {{
                    if ({guard}) {{
                        {alias}
                        {unit}
                        i32 computed = {operation};
                        core.require({claim}, {{.stdout="";.stderr="identity relation";.code=13;.files=[];}});
                        1.0
                    }} else {{ 0.0 }}
                }};
            %%end"#);
            let parsed = parse_source(owner.clone(), src, &[]);
            assert!(parsed.diagnostics.is_empty(), "{operation}: {:?}", parsed.diagnostics);
            prepare_loaded_scalar_ordered_local_proof_contexts(
                vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
                [], vec![owner.clone()], ScalarPreparationInputs { target_layout }, ScalarCheckerScope::CurrentPackage, Vec::new(),
            ).unwrap().run()
        };
        for (op, claim) in [
            ("key * 1", "computed == key"), ("1 * key", "computed == key"),
            ("one * key", "computed == alias_key"), ("key / alias_key", "computed == 1"),
            ("key % alias_key", "computed == 0"),
            ("key / 1", "computed == key"), ("0 * key", "computed == 0"),
            ("key % 1", "computed == 0"), ("key % -1", "computed == 0"),
            ("key / -1", "computed < 0"), ("-1 * key", "computed < 0"),
        ] {
            let result = run("key >= 500", op, claim).unwrap_or_else(|err| panic!("{op}: {err:?}"));
            assert!(result.active && result.directives.is_empty(), "{op}");
        }
        let result = run("key >= 500", "key / -1", "computed < -500").unwrap();
        assert!(result.active);
        let [failure] = &result.directives[..] else { panic!("expected exact rejection"); };
        assert!(failure.witness.intervals_at(0, 0).unwrap()
            .map(|(lo, hi)| (lo.to_string(), hi.to_string())).eq([("500".into(), "500".into())]));
        assert!(run("key >= 0", "key / alias_key", "computed == 1").is_err(),
            "possible zero denominator must not become a proved identity");
        assert!(run("key <= -500", "key % -1", "computed == 0").is_err(),
            "the signed lower endpoint cannot be silently discarded");
    }
}

#[test]
fn cross_axis_array_entry_alternatives_preserve_author_selection() {
    use wosy_compiler::{
        check_loaded_scalar_ordered_local_proof_contexts, parse_proof_source,
        ScalarCheckerScope, ScalarPreparationInputs, ScalarTargetLayout,
    };
    let owner = wosy_syntax::SourceIdentity::new("local".into(), "app".into(), "src/main.w".into(),
        "precise-disjunctive-array-entry".into());
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for scope in [ScalarCheckerScope::CurrentPackage, ScalarCheckerScope::MainFlowOnly] {
            for broadened in [false, true] {
                let alternative = if broadened { "b <= 1" } else { "b == 1" };
                let actual = if scope == ScalarCheckerScope::MainFlowOnly {
                    "u8[2] x = make(0,0); u8[2] y = make(0,1); u8[2] z = make(1,0); u8[2] both = make(1,1);"
                } else { "" };
                let src = format!(r#"%%start
                    u8[2](u8,u8) make = fn(a,b) {{
                        if (a == 1 && b == 0) {{ [0,7] }} else {{ [7,0] }}
                    }};
                    proof author_guard for make(a,b) -> (items)
                        where (a == 0 || {alternative})
                        forall (u64 i where i == 0) ensures (items[i] == 7) {{}}
                    proof independent_guard for make(a,b) -> (items)
                        where (a == 1 && b == 0)
                        forall (u64 i where i == 1) ensures (items[i] == 7) {{}}
                    {actual}
                %%end"#);
                let (_, catalog) = parse_proof_source(owner.clone(), src.clone(), &[]).ok().unwrap();
                let evidence = check_loaded_scalar_ordered_local_proof_contexts(
                    Vec::new(), [(catalog, Vec::new())], vec![owner.clone()],
                    ScalarPreparationInputs { target_layout }, scope, Vec::new(),
                ).unwrap();
                assert!(evidence.active);
                if broadened {
                    let [failure] = evidence.aggregate_diagnostics.as_slice()
                        else { panic!("overlapping OR terms must report one failure for the author's proof"); };
                    let at = failure.proof.range.start as usize;
                    assert!(src[at..].starts_with("proof author_guard"));
                    let cell = failure.cell.as_ref().unwrap();
                    assert_eq!((cell.index.to_string(), cell.value.to_string()), ("0".into(), "0".into()));
                    for (axis,value) in [1,0].into_iter().enumerate() {
                        assert!(failure.witness.intervals_at(0,axis).unwrap()
                            .map(|(lo,hi)| (lo.to_string(),hi.to_string()))
                            .eq([(value.to_string(),value.to_string())]));
                    }
                } else {
                    assert!(evidence.aggregate_diagnostics.is_empty());
                }
            }
        }
    }
}

#[test]
fn wide_joint_result_proofs_keep_the_real_first_typed_pair_witness() {
    use wosy_compiler::{
        check_loaded_scalar_ordered_local_proof_contexts, parse_proof_source,
        ScalarCheckerScope, ScalarPreparationInputs, ScalarTargetLayout,
    };
    let owner = wosy_syntax::SourceIdentity::new("local".into(), "app".into(), "src/main.w".into(),
        "wide-authored-result-pair".into());
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for scope in [ScalarCheckerScope::CurrentPackage, ScalarCheckerScope::MainFlowOnly] {
            for (disproved, written) in [(false, false), (true, false), (false, true), (true, true)] {
                let relation = if disproved { "!=" } else { "==" };
                let nots = "!".repeat(72);
                let reached = if scope == ScalarCheckerScope::MainFlowOnly {
                    r#"u8 first, u8 second = echo(3);
                       core.require(first == second, {.stdout="";.stderr="startup pair";.code=9;.files=[];});"#
                } else { "" };
                let claim = format!("({nots}(left {relation} right) && left >= 3) || right == 15");
                let proof_steps = if written { format!("{{ core.show({claim}); }}") } else { "{}".into() };
                let text = format!(r#"%%start
                    (u8, u8)(u8) echo = fn(value) {{ value, value }};
                    proof agreement for echo(entry) -> (left,right) where (entry == 3 || entry == 9)
                        ensures ({claim}) {proof_steps}
                    {reached}
                %%end"#);
                let (_, catalog) = parse_proof_source(owner.clone(), text, &[]).ok().unwrap();
                let report = check_loaded_scalar_ordered_local_proof_contexts(
                    Vec::new(), [(catalog, Vec::new())], vec![owner.clone()],
                    ScalarPreparationInputs { target_layout }, scope, Vec::new(),
                ).unwrap();
                assert!(report.active);
                if scope == ScalarCheckerScope::CurrentPackage {
                    assert!(report.diagnostics.is_empty());
                    if disproved {
                        let failed = report.symbolic_diagnostic.unwrap();
                        assert_eq!(failed.failed_step.is_some(), written);
                        assert!(failed.witness.intervals_at(0, 0).unwrap()
                            .map(|(lo, hi)| (lo.to_string(), hi.to_string()))
                            .eq([("3".into(), "3".into())]));
                        let pair = failed.returned_pair.unwrap();
                        assert_eq!(pair.map(|(value, _)| value.to_string()), ["3", "3"]);
                    } else { assert!(report.symbolic_diagnostic.is_none()); }
                } else {
                    assert!(report.symbolic_diagnostic.is_none());
                    if disproved {
                        let [failure] = report.diagnostics.as_slice() else { panic!("one entered pair should fail"); };
                        assert_eq!(failure.failed_step.is_some(), written);
                        assert_eq!(failure.invocation.returned_pair.as_ref().unwrap()
                            .each_ref().map(|(value, _)| value.to_string()), ["3", "3"]);
                    } else { assert!(report.diagnostics.is_empty()); }
                }
            }
        }
    }
}

#[test]
fn contextual_counter_updates_preserve_wide_real_preimages_and_wrap_boundaries() {
    use wosy_compiler::{
        derive_scalar_declarations_from_cst, parse_source, prepare_loaded_scalar_ordered_local_proof_contexts,
        ScalarCheckerScope, ScalarPreparationInputs, ScalarTargetLayout,
    };
    let owner = wosy_syntax::SourceIdentity::new("local".into(), "app".into(), "src/main.w".into(),
        "wide-contextual-counter-preimage".into());
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let run_for = |ty: &str, body: &str| {
            let src = format!("%%start\nunit({ty}) transfer = fn(initial) {{ {body} }};\n%%end");
            let parsed = parse_source(owner.clone(), src, &[]);
            assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
            prepare_loaded_scalar_ordered_local_proof_contexts(
                vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
                [], vec![owner.clone()], ScalarPreparationInputs { target_layout }, ScalarCheckerScope::CurrentPackage, Vec::new(),
            ).unwrap().run()
        };
        let run = |body: &str| run_for("u8", body);
        let subtraction = r#"
            if (initial >= 2) {
                u8 core.context.remaining = initial;
                u8 previous = core.context.remaining;
                core.context.remaining = core.context.remaining - 1;
                u8 middle = core.context.remaining;
                core.context.remaining = core.context.remaining - 1;
                u8 current = core.context.remaining;
                core.require(previous == initial && previous > middle && middle > current,
                    {.stdout="";.stderr="correlation";.code=5;.files=[];});
                if (current == 198) {
                    core.require(previous == 200 && middle == 199,
                        {.stdout="";.stderr="exact preimage";.code=7;.files=[
                            {.path="previous.json";.state=previous;},
                            {.path="current.json";.state=core.context.remaining;}
                        ];});
                };
            };
        "#;
        let proof = run(subtraction).unwrap();
        assert!(proof.active && proof.directives.is_empty());
        let invalid = run(&subtraction.replace("previous == 200", "previous != 200")).unwrap();
        let [failure] = invalid.directives.as_slice() else { panic!("only the selected original input fails"); };
        assert_eq!(failure.code().to_string(), "7");
        let [old, current] = failure.files() else { panic!("expected the two authored snapshots"); };
        assert_eq!(old.text.as_ref(), b"{\"type\":{\"kind\":\"u8\"},\"value\":200}\n");
        assert_eq!(current.text.as_ref(), b"{\"type\":{\"kind\":\"u8\"},\"value\":198}\n");
        assert!(failure.witness.intervals_at(0, 0).unwrap().map(|(lo, hi)| (lo.to_string(), hi.to_string()))
            .eq([("200".into(), "200".into())]));
        assert!(run(&subtraction.replace("initial >= 2", "initial >= 0")).is_err(),
            "reachable checked underflow cannot be removed from the proof");
        let wrapping = r#"
            u8 core.context.remaining = initial;
            u8 previous = core.context.remaining;
            core.context.remaining = core.context.remaining +@ 1;
            u8 current = core.context.remaining;
            if (previous == 255) {
                core.require(current == 0, {.stdout="";.stderr="wrap";.code=11;.files=[];});
            } else {
                core.require(current > previous, {.stdout="";.stderr="order";.code=13;.files=[];});
            };
        "#;
        let proof = run(wrapping).unwrap();
        assert!(proof.active && proof.directives.is_empty());
        let invalid = run(&wrapping.replace("current == 0", "current == 1")).unwrap();
        let [failure] = invalid.directives.as_slice() else { panic!("only the wrap endpoint fails"); };
        assert_eq!(failure.code().to_string(), "11");
        assert!(failure.witness.intervals_at(0, 0).unwrap().map(|(lo, hi)| (lo.to_string(), hi.to_string()))
            .eq([("255".into(), "255".into())]));
        let signed = r#"
            i8 core.context.remaining = initial;
            i8 previous = core.context.remaining;
            core.context.remaining = core.context.remaining +@ -1;
            i8 current = core.context.remaining;
            if (previous == -128) {
                core.require(current == 127, {.stdout="";.stderr="signed wrap";.code=15;.files=[];});
            } else {
                core.require(current < previous, {.stdout="";.stderr="signed order";.code=17;.files=[];});
            };
        "#;
        let proof = run_for("i8", signed).unwrap();
        assert!(proof.active && proof.directives.is_empty());
        let invalid = run_for("i8", &signed.replace("current == 127", "current == 126")).unwrap();
        let [failure] = invalid.directives.as_slice() else { panic!("only the signed wrap endpoint fails"); };
        assert_eq!(failure.code().to_string(), "15");
        assert!(failure.witness.intervals_at(0, 0).unwrap().map(|(lo, hi)| (lo.to_string(), hi.to_string()))
            .eq([("-128".into(), "-128".into())]));
    }
}

#[test]
fn named_contextual_transition_checks_exact_wide_entry_exit_relationships() {
    use wosy_compiler::{
        check_loaded_scalar_ordered_local_proof_contexts, parse_proof_source,
        ScalarCheckerScope, ScalarPreparationInputs, ScalarTargetLayout,
    };
    let owner = wosy_syntax::SourceIdentity::new("local".into(), "app".into(), "src/main.w".into(),
        "wide-authored-contextual-transition".into());
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for (remaining, expected) in [
            ("core.context.credit = core.context.credit - 1;", None),
            ("", Some(("20", "21"))),
            ("core.context.credit = core.context.credit - 2;", Some(("20", "19"))),
        ] {
            let text = format!(r#"%%start
                unit() type_provider = fn {{
                    u8 core.context.credit = 3;
                    if (core.context.credit == 3) {{}};
                }};
                unit() adjust = fn {{
                    if (core.context.credit <= 200) {{
                        if (core.context.credit >= 20) {{
                            core.context.credit = core.context.credit + 1;
                            {remaining}
                        }};
                    }};
                }};
                proof preserved for adjust() -> (null)
                    ensures (core.context.credit == core.old(core.context.credit) + 0) {{}}
            %%end"#);
            let (_, proof) = parse_proof_source(owner.clone(), text, &[]).ok().unwrap();
            let report = check_loaded_scalar_ordered_local_proof_contexts(
                Vec::new(), [(proof, Vec::new())], vec![owner.clone()],
                ScalarPreparationInputs { target_layout }, ScalarCheckerScope::CurrentPackage, Vec::new(),
            ).unwrap();
            assert!(report.active && report.directives.is_empty());
            match (expected, report.contextual_diagnostic) {
                (None, None) => {}
                (Some((entry, exit)), Some(failure)) => {
                    assert!(failure.symbolic);
                    assert_eq!((failure.entry.to_string(), failure.exit.to_string()), (entry.into(), exit.into()));
                }
                _ => panic!("expected the authored state change or its exact symbolic counterexample"),
            }
        }
    }
}

#[test]
fn typed_snapshot_reads_preserve_large_and_deep_shapes_with_real_index_bounds() {
    use wosy_compiler::{
        derive_scalar_declarations_from_cst, parse_source, prepare_loaded_scalar_ordered_local_proof_contexts,
        ScalarCheckerScope, ScalarPreparationInputs, ScalarTargetLayout,
    };
    let owner = wosy_syntax::SourceIdentity::new("local".into(), "app".into(), "src/main.w".into(),
        "wide-deep-typed-snapshot-index".into());
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for depth in [1usize, 9] {
            let wrap = |v: u8| format!("{}{v}{}", "[".repeat(depth - 1), "]".repeat(depth - 1));
            let array_ty = format!("u8{}[80]", "[1]".repeat(depth - 1));
            let keys = format!("[index]{}", "[0]".repeat(depth - 1));
            let run = |guard: &str, invalid: bool| {
                let built = (0..80).map(|i| wrap(if i == 75 && invalid { 0 } else { 7 })).collect::<Vec<_>>().join(",");
                let text = format!(r#"%%start
                    unit(u64) sample = fn(index) {{
                        {array_ty} table = [{built}];
                        if ({guard}) {{
                            u8 value = table{keys};
                            core.require(value == 7,
                                {{.stdout="";.stderr="captured cell";.code=17;.files=[{{.path="snapshot.json";.state=table;}}];}});
                        }};
                    }};
                %%end"#);
                let parsed = parse_source(owner.clone(), text.clone(), &[]);
                assert!(parsed.diagnostics.is_empty(), "{:?}: {text}", parsed.diagnostics);
                prepare_loaded_scalar_ordered_local_proof_contexts(
                    vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
                    [], vec![owner.clone()], ScalarPreparationInputs { target_layout }, ScalarCheckerScope::CurrentPackage, Vec::new(),
                ).unwrap().run()
            };
            let proved = run("index == 2 || index == 75", false).unwrap();
            assert!(proved.active && proved.directives.is_empty());
            let disproved = run("index == 2 || index == 75", true).unwrap();
            let [failure] = disproved.directives.as_slice() else { panic!("only one real captured cell fails"); };
            assert_eq!(failure.code().to_string(), "17");
            assert!(failure.witness.intervals_at(0, 0).unwrap().map(|(left,right)| (left.to_string(),right.to_string()))
                .eq([("75".into(), "75".into())]));
            assert_eq!(failure.files().len(), 1);
            assert!(run("index == 2 || index == 80", false).is_err(),
                "unknown storage must not turn an actual out-of-bounds path into a proved read");
        }
    }
}

#[test]
fn named_array_return_reads_the_full_typed_snapshot_when_claim_checks_cell_seventy_five() {
    use wosy_compiler::{
        check_loaded_scalar_ordered_local_proof_contexts, parse_proof_source,
        ScalarCheckerScope, ScalarPreparationInputs, ScalarTargetLayout,
    };
    let owner = wosy_syntax::SourceIdentity::new("local".into(), "app".into(), "src/main.w".into(),
        "wide-array-return-capture".into());
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for scope in [ScalarCheckerScope::CurrentPackage, ScalarCheckerScope::MainFlowOnly] {
            for disproved in [false, true] {
                let cells = (0..80).map(|index| if index == 75 && disproved { "0" } else { "7" })
                    .collect::<Vec<_>>().join(",");
                let actual = if scope == ScalarCheckerScope::MainFlowOnly { "u8[80] actual = make();" } else { "" };
                let text = format!(r#"%%start
                    u8[80]() make = fn {{ u8[80] table = [{cells}]; table }};
                    proof exact for make() -> (cells)
                        forall (u64 i where i == 75) ensures (cells[i] == 7) {{}}
                    {actual}
                %%end"#);
                let (_, proof) = parse_proof_source(owner.clone(), text, &[]).ok().unwrap();
                let report = check_loaded_scalar_ordered_local_proof_contexts(
                    Vec::new(), [(proof, Vec::new())], vec![owner.clone()],
                    ScalarPreparationInputs { target_layout }, scope, Vec::new(),
                ).unwrap();
                assert!(report.active);
                if disproved {
                    let [failure] = report.aggregate_diagnostics.as_slice() else { panic!("one failed authored cell"); };
                    let cell = failure.cell.as_ref().unwrap();
                    assert_eq!((cell.index.to_string(), cell.value.to_string()), ("75".into(), "0".into()));
                } else { assert!(report.aggregate_diagnostics.is_empty()); }
            }
        }
    }
}

#[test]
fn typed_nominal_snapshot_can_select_a_field_beyond_old_shape_and_name_budgets() {
    use wosy_compiler::{
        derive_scalar_declarations_from_cst, parse_source, prepare_loaded_scalar_ordered_local_proof_contexts,
        ScalarCheckerScope, ScalarPreparationInputs, ScalarTargetLayout,
    };
    let owner = wosy_syntax::SourceIdentity::new("local".into(), "app".into(), "src/main.w".into(),
        "wide-nominal-snapshot".into());
    let names = (0..80).map(|i| format!("cell_{i}_{}", "capture".repeat(9))).collect::<Vec<_>>();
    let fields = names.iter().map(|name| format!("u8 {name};")).collect::<Vec<_>>().join(" ");
    let field = &names[75];
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for disproved in [false, true] {
            let initialization = names.iter().enumerate().map(|(i,name)|
                format!(".{name}={};", if i == 75 && disproved { 0 } else { 7 }))
                .collect::<Vec<_>>().join(" ");
            let text = format!(r#"%%start
                struct Wide {{ {fields} }}
                unit(u8) inspect = fn(entry) {{
                    Wide snapshot = {{ {initialization} }};
                    if (entry == 3) {{
                        u8 selected = snapshot.{field};
                        core.require(selected == 7,
                            {{.stdout="";.stderr="nominal field";.code=19;.files=[{{.path="snapshot.json";.state=snapshot;}}];}});
                    }};
                }};
            %%end"#);
            let parsed = parse_source(owner.clone(), text, &[]);
            assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
            let report = prepare_loaded_scalar_ordered_local_proof_contexts(
                vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
                [], vec![owner.clone()], ScalarPreparationInputs { target_layout }, ScalarCheckerScope::CurrentPackage, Vec::new(),
            ).unwrap().run().unwrap();
            assert!(report.active);
            if disproved {
                let [failure] = report.directives.as_slice() else { panic!("one failed authored field"); };
                assert_eq!(failure.code().to_string(), "19");
                let [file] = failure.files() else { panic!("one typed snapshot"); };
                let text = std::str::from_utf8(file.text.as_ref()).unwrap();
                assert!(text.contains(&format!(r#""{field}":{{"type":{{"kind":"u8"}},"value":0}}"#)));
            } else { assert!(report.directives.is_empty()); }
        }
    }
}

#[test]
fn authored_enum_selector_proves_and_refutes_a_deep_real_guard_with_exact_payloads() {
    use wosy_compiler::{
        check_loaded_scalar_ordered_local_proof_contexts, parse_proof_source,
        ScalarCheckerScope, ScalarPreparationInputs, ScalarTargetLayout,
    };
    let owner = wosy_syntax::SourceIdentity::new("local".into(), "app".into(), "src/main.w".into(),
        "typed-wide-authored-enum-selector".into());
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let verify = |depth: usize, payload: u16, scope| {
            let reached = if scope == ScalarCheckerScope::MainFlowOnly {
                "u8 first = classify(5); u8 second = classify(14);"
            } else { "" };
            let negation = "!".repeat(depth);
            let text = format!(r#"%%start
                enum Region {{ fixed(u8); identity(u8); reserved; }}
                u8(u8) classify = fn(value) {{ if (value < 10) {{ 2 }} else {{ value }} }};
                proof partitioned for classify(x) -> (out) ensures (out >= 2) {{
                    match (if ({negation}(x < 10)) {{ Region.fixed({payload}) }} else {{ Region.identity(x) }}) {{
                        identity(same) {{ core.show(out == same); }}
                        fixed(value) {{ core.show(value == out); }}
                        reserved {{}}
                    }}
                }}
                {reached}
            %%end"#);
            let (_, catalog) = parse_proof_source(owner.clone(), text.clone(), &[]).ok().unwrap();
            (text, check_loaded_scalar_ordered_local_proof_contexts(
                Vec::new(), [(catalog, Vec::new())], vec![owner.clone()],
                ScalarPreparationInputs { target_layout }, scope, Vec::new(),
            ))
        };
        for depth in [0, 72] {
            for scope in [ScalarCheckerScope::CurrentPackage, ScalarCheckerScope::MainFlowOnly] {
                let (_, good) = verify(depth, 2, scope);
                let good = good.unwrap();
                assert!(good.active && good.diagnostics.is_empty() && good.symbolic_diagnostic.is_none());
                let (text, bad) = verify(depth, 3, scope);
                let bad = bad.unwrap();
                if scope == ScalarCheckerScope::CurrentPackage {
                    let failed = bad.symbolic_diagnostic.unwrap();
                    let step = failed.failed_step.unwrap().range;
                    assert_eq!(&text[step.start as usize..step.end as usize], "core.show(value == out)");
                    assert_eq!(failed.returned.to_string(), "2");
                } else {
                    let [failed] = bad.diagnostics.as_slice() else { panic!("one entered enum selection"); };
                    let call = failed.invocation.call.range;
                    assert_eq!(&text[call.start as usize..call.end as usize], "classify(5)");
                    assert_eq!(failed.invocation.returned.to_string(), "2");
                }
                assert!(verify(depth, 256, scope).1.is_err(), "payload type authority must still reject 256 as u8");
            }
        }
    }
}

#[test]
fn deep_authored_case_blocks_preserve_dominating_facts_and_first_exact_failure() {
    use wosy_compiler::{
        check_loaded_scalar_ordered_local_proof_contexts, parse_proof_source,
        ScalarCheckerScope, ScalarPreparationInputs, ScalarTargetLayout,
    };
    let owner = wosy_syntax::SourceIdentity::new("local".into(), "app".into(), "src/main.w".into(),
        "deep-real-proof-case-block".into());
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let verify = |depth: usize, claim: &str, leak: bool, scope| {
            let reached = if scope == ScalarCheckerScope::MainFlowOnly {
                "u8 high = clamp(12); u8 lower = clamp(2);"
            } else { "" };
            let premise = if leak { "if (x > 10) { core.show(out == 10); };" } else { "core.show(out == 10);" };
            let cases = format!("{} core.rewrite(out == 10, _ <= 10); core.show({claim}); {}",
                "if (x > 10) { ".repeat(depth), " };".repeat(depth));
            let text = format!(r#"%%start
                u8(u8) clamp = fn(value) {{ if (value > 10) {{ 10 }} else {{ value }} }};
                proof deep_cases for clamp(x) -> (out) ensures (out <= 10) {{
                    if (x > 10) {{
                        {premise}
                        {cases}
                    }} else {{ core.show(out == x); }}
                }}
                {reached}
            %%end"#);
            let (_, catalog) = parse_proof_source(owner.clone(), text.clone(), &[]).ok().unwrap();
            (text, check_loaded_scalar_ordered_local_proof_contexts(
                Vec::new(), [(catalog, Vec::new())], vec![owner.clone()],
                ScalarPreparationInputs { target_layout }, scope, Vec::new(),
            ))
        };
        for depth in [1, 70] {
            for scope in [ScalarCheckerScope::CurrentPackage, ScalarCheckerScope::MainFlowOnly] {
                let (_, good) = verify(depth, "out >= 10", false, scope);
                let good = good.unwrap();
                assert!(good.active && good.diagnostics.is_empty() && good.symbolic_diagnostic.is_none());
                let (text, rejected) = verify(depth, "out > 10", false, scope);
                let rejected = rejected.unwrap();
                if scope == ScalarCheckerScope::CurrentPackage {
                    let failure = rejected.symbolic_diagnostic.unwrap();
                    let step = failure.failed_step.unwrap().range;
                    assert_eq!(&text[step.start as usize..step.end as usize], "core.show(out > 10)");
                    assert_eq!(failure.returned.to_string(), "10");
                } else {
                    let [failure] = rejected.diagnostics.as_slice() else { panic!("exactly the high call should fail"); };
                    let call = failure.invocation.call.range;
                    assert_eq!(&text[call.start as usize..call.end as usize], "clamp(12)");
                    assert_eq!(failure.invocation.returned.to_string(), "10");
                }
                assert!(verify(depth, "out >= 10", true, scope).1.is_err(),
                    "a checked sibling branch must never export a premise");
            }
        }
    }
}

#[test]
fn ranked_ieee_proof_handles_large_finite_guard_without_inventing_a_bound() {
    use wosy_compiler::{
        check_loaded_scalar_ordered_local_proof_contexts, parse_proof_source,
        ScalarCheckerIeeeValue, ScalarCheckerScope, ScalarPreparationInputs, ScalarTargetLayout,
    };
    let owner = wosy_syntax::SourceIdentity::new(
        "local".into(), "app".into(), "src/main.w".into(), "real-ranked-ieee-wide-guard".into());
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for (ty, one, bound, delta) in [
            ("f32", ScalarCheckerIeeeValue::F32(1.0f32.to_bits()), "1.0000002384185791015625", "0.00000011920928955078125"),
            ("f64", ScalarCheckerIeeeValue::F64(1.0f64.to_bits()), "1.0000000000000004440892098500626", "0.0000000000000002220446049250313"),
        ] {
            let verify = |width, upper: bool, expected| {
                let finite_upper = format!("entry <= {bound}");
                let mut guard = vec!["entry >= 1.0"; width];
                if upper { guard.push(&finite_upper); }
                let guard = guard.join(" && ");
                let text = format!(r#"%%start
                    u8({ty}) descend = fn(value) {{
                        if (value <= 1.0) {{ 7 }} else {{ descend(value - {delta}) }}
                    }};
                    proof rank for descend(entry) -> (out) where ({guard})
                    ensures (out == {expected}) decreases (entry) {{
                        if (entry <= 1.0) {{ core.show(out == 7); }}
                        else {{ core.use(rank(entry - {delta})); }}
                    }}
                %%end"#);
                let (_, proof) = parse_proof_source(owner.clone(), text.clone(), &[]).ok().unwrap();
                (text, check_loaded_scalar_ordered_local_proof_contexts(
                    Vec::new(), [(proof, Vec::new())], vec![owner.clone()],
                    ScalarPreparationInputs { target_layout }, ScalarCheckerScope::CurrentPackage, Vec::new(),
                ))
            };
            for width in [1, 28] {
                let result = verify(width, true, 7).1.unwrap();
                assert!(result.active && result.symbolic_diagnostic.is_none());
                let (text, rejected) = verify(width, true, 8);
                let rejected = rejected.unwrap().symbolic_diagnostic.unwrap();
                assert_eq!(rejected.ieee_entry.unwrap().value, one);
                let goal = rejected.goal.range;
                assert_eq!(&text[goal.start as usize..goal.end as usize], "out == 8");
                assert_eq!(rejected.returned.to_string(), "7");
                assert!(verify(width, false, 7).1.is_err(), "finite lower bound alone cannot prove IEEE termination");
            }
        }
    }
}

#[test]
fn authored_array_witness_branches_keep_deep_typed_unions_and_exact_complements() {
    use wosy_compiler::{
        check_loaded_scalar_ordered_local_proof_contexts, parse_proof_source,
        ScalarCheckerScope, ScalarPreparationInputs, ScalarTargetLayout,
    };
    let owner = wosy_syntax::SourceIdentity::new(
        "local".into(), "app".into(), "src/main.w".into(), "typed-array-branch-complement".into());
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for scope in [ScalarCheckerScope::CurrentPackage, ScalarCheckerScope::MainFlowOnly] {
            let verify = |depth, witness, reject_type| {
                let branch = if reject_type { "x == 256 || y == 2" } else { "x == 1 || y == 2" };
                let guard = format!("{}({branch})", "!".repeat(depth));
                let invocations = if scope == ScalarCheckerScope::MainFlowOnly {
                    "u8[2] first = make(1, 0); u8[2] second = make(0, 2); u8[2] third = make(0, 0);"
                } else { "" };
                let text = format!(r#"%%start
                    u8[2](u8, u8) make = fn(left, right) {{
                        if (left == 1 || right == 2) {{ [7, 0] }} else {{ [0, 7] }}
                    }};
                    proof cells for make(x, y) -> (items)
                        where ((x == 1 && y == 0) || (x == 0 && y == 2) || (x == 0 && y == 0))
                        ensures (exists (u64 i where i < 2) {{ items[i] == 7 }})
                    {{ if ({guard}) {{ core.witness(0); }} else {{ core.witness({witness}); }} }}
                    {invocations}
                %%end"#);
                let (_, proof) = parse_proof_source(owner.clone(), text.clone(), &[]).ok().unwrap();
                (text, check_loaded_scalar_ordered_local_proof_contexts(
                    Vec::new(), [(proof, Vec::new())], vec![owner.clone()],
                    ScalarPreparationInputs { target_layout }, scope, Vec::new(),
                ))
            };
            for depth in [0, 72] {
                let good = verify(depth, 1, false).1.unwrap();
                assert!(good.active && good.aggregate_diagnostics.is_empty());
                let (text, bad) = verify(depth, 0, false);
                let bad = bad.unwrap();
                let [failure] = bad.aggregate_diagnostics.as_slice() else { panic!("only the actual complement may reject") };
                let span = failure.failed_step.as_ref().unwrap().range;
                assert_eq!(&text[span.start as usize..span.end as usize], "core.witness(0)");
                let cell = failure.cell.as_ref().unwrap();
                assert_eq!((cell.index.to_string(), cell.value.to_string()), ("0".into(), "0".into()));
                for axis in [0, 1] {
                    assert!(failure.witness.intervals_at(0, axis).unwrap().all(|(lo, hi)|
                        lo.to_string() == "0" && hi.to_string() == "0"));
                }
                assert!(verify(depth, 1, true).1.is_err(), "the widened conditional must still typecheck under u8");
            }
        }
    }
}

#[test]
fn deep_authored_literal_guards_preserve_boolean_and_unicode_counterexamples() {
    use wosy_compiler::{
        check_loaded_scalar_ordered_local_proof_contexts, parse_proof_source,
        ScalarCheckerProofLiteral, ScalarCheckerScope, ScalarPreparationInputs, ScalarTargetLayout,
    };
    let owner = wosy_syntax::SourceIdentity::new(
        "local".into(), "app".into(), "src/main.w".into(), "typed-atom-proof-polarity".into());
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for scope in [ScalarCheckerScope::CurrentPackage, ScalarCheckerScope::MainFlowOnly] {
            for (ty, selected, outside, atom) in [
                ("bool", "true", "false", ScalarCheckerProofLiteral::Boolean(true)),
                ("char", "'🦀'", "'β'", ScalarCheckerProofLiteral::Character('🦀')),
            ] {
                let verify = |depth, wrong: bool, unknown: bool| {
                    let negated = "!".repeat(depth);
                    let result = if unknown { "phantom" } else { "out" };
                    let op = if wrong { "!=" } else { "==" };
                    let guard = format!("{negated}(entry == {selected})");
                    let goal = format!("{negated}({result} {op} {selected})");
                    let invocations = if scope == ScalarCheckerScope::MainFlowOnly {
                        format!("{ty} picked = identity({selected}); {ty} excluded = identity({outside});")
                    } else { String::new() };
                    let text = format!(r#"%%start
                        {ty}({ty}) identity = fn(value) {{ value }};
                        proof atom for identity(entry) -> (out) where ({guard}) ensures ({goal}) {{}}
                        {invocations}
                    %%end"#);
                    let (_, proof) = parse_proof_source(owner.clone(), text.clone(), &[]).ok().unwrap();
                    let report = check_loaded_scalar_ordered_local_proof_contexts(
                        Vec::new(), [(proof, Vec::new())], vec![owner.clone()],
                        ScalarPreparationInputs { target_layout }, scope, Vec::new(),
                    );
                    (text, goal, report)
                };
                for depth in [0, 72] {
                    let good = verify(depth, false, false).2.unwrap();
                    assert!(good.active && good.diagnostics.is_empty() && good.symbolic_diagnostic.is_none());
                    let (source, goal, rejected) = verify(depth, true, false);
                    let rejected = rejected.unwrap();
                    if scope == ScalarCheckerScope::MainFlowOnly {
                        let [error] = rejected.diagnostics.as_slice() else { panic!("only the admitted value refutes"); };
                        let at = error.invocation.call.range;
                        assert_eq!(&source[at.start as usize..at.end as usize], format!("identity({selected})"));
                        assert_eq!(error.invocation.returned_literal, Some(atom));
                    } else {
                        let error = rejected.symbolic_diagnostic.unwrap();
                        let at = error.goal.range;
                        assert_eq!(&source[at.start as usize..at.end as usize], goal);
                        assert_eq!(error.returned_literal, Some(atom));
                    }
                    assert!(verify(depth, false, true).2.is_err(), "only the real result may form the literal claim");
                }
            }
        }
    }
}

#[test]
fn deep_quantified_array_claims_keep_exact_cell_and_checked_element_type() {
    use wosy_compiler::{
        check_loaded_scalar_ordered_local_proof_contexts, parse_proof_source,
        ScalarCheckerScope, ScalarPreparationInputs, ScalarTargetLayout,
    };
    let owner = wosy_syntax::SourceIdentity::new(
        "local".into(), "app".into(), "src/main.w".into(), "real-deep-array-claim".into());
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for scope in [ScalarCheckerScope::CurrentPackage, ScalarCheckerScope::MainFlowOnly] {
            let verify = |depth, maximum, bound| {
                let claim = format!("{}(items[i] != {bound})", "!".repeat(depth));
                let invocation = if scope == ScalarCheckerScope::MainFlowOnly {
                    "u8[2] observed = make();"
                } else { "" };
                let text = format!(r#"%%start
                    u8[2]() make = fn {{ [7, 0] }};
                    proof cells for make() -> (items)
                        forall (u64 i where i <= {maximum})
                        ensures ({claim}) {{ core.show({claim}); }}
                    {invocation}
                %%end"#);
                let (_, proof) = parse_proof_source(owner.clone(), text.clone(), &[]).ok().unwrap();
                (text, claim, check_loaded_scalar_ordered_local_proof_contexts(
                    Vec::new(), [(proof, Vec::new())], vec![owner.clone()],
                    ScalarPreparationInputs { target_layout }, scope, Vec::new(),
                ))
            };
            for depth in [1, 73] {
                let good = verify(depth, 0, 7).2.unwrap();
                assert!(good.active && good.aggregate_diagnostics.is_empty());
                let (text, claim, bad) = verify(depth, 1, 7);
                let bad = bad.unwrap();
                let [failure] = bad.aggregate_diagnostics.as_slice() else { panic!("only cell 1 fails"); };
                let span = failure.failed_step.as_ref().unwrap().range;
                assert_eq!(&text[span.start as usize..span.end as usize], format!("core.show({claim})"));
                let cell = failure.cell.as_ref().unwrap();
                assert_eq!((cell.index.to_string(), cell.value.to_string()), ("1".into(), "0".into()));
                assert!(verify(depth, 0, 256).2.is_err(), "u8 values cannot be compared with a literal 256");
            }
        }
    }
}

#[test]
fn deep_authored_lent_cell_predicate_never_confuses_the_original_typed_branch() {
    use wosy_compiler::{
        check_loaded_scalar_ordered_local_proof_contexts, parse_proof_source,
        ScalarCheckerScope, ScalarPreparationInputs, ScalarTargetLayout,
    };
    let owner = wosy_syntax::SourceIdentity::new(
        "local".into(), "app".into(), "src/main.w".into(), "one-real-guarded-lent-cell".into());
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for (depth, selected, delta, other, exit) in [(72usize, true, 3, 5, 0), (73, false, 5, 3, 2)] {
            let guard = format!("{}(gate == true)", "!".repeat(depth));
            let verify = |delta, reached: Option<(bool, u8)>, scope| {
                let call = reached.map_or(String::new(), |(flag, expected)| format!(r#"
                    unit() start = fn {{
                        u8 counter = 253;
                        update(&!counter, {flag});
                        core.require(counter == {expected},
                            {{ .stdout = ""; .stderr = "guarded counter"; .code = 1; .files = []; }});
                    }};
                    start();"#
                ));
                let text = format!(r#"%%start
                    unit(*!u8, bool) update = fn(cell, selected) {{
                        if (selected) {{ *cell = *cell +@ 1; *cell = *cell +@ 2; }}
                        else {{ *cell = *cell +@ 5; }};
                    }};
                    proof epoch for update(p, gate) -> () where ({guard})
                        ensures (*p == core.old(*p) +@ {delta}) {{}}
                    {call}
                %%end"#);
                let (_, catalog) = parse_proof_source(owner.clone(), text.clone(), &[]).ok().unwrap();
                (text, check_loaded_scalar_ordered_local_proof_contexts(
                    Vec::new(), [(catalog, Vec::new())], vec![owner.clone()],
                    ScalarPreparationInputs { target_layout }, scope, Vec::new(),
                ))
            };
            let package = ScalarCheckerScope::CurrentPackage;
            let declared = verify(delta, None, package).1.unwrap();
            assert!(declared.active && declared.pointer_effect_diagnostic.is_none());
            let (original, report) = verify(other, None, package);
            let failure = report.unwrap().pointer_effect_diagnostic.unwrap();
            assert_eq!(failure.guard, Some(selected));
            assert_eq!(failure.entry.to_string(), "0");
            assert_eq!(failure.observed.to_string(), delta.to_string());
            let expected = failure.goal.range;
            assert_eq!(&original[expected.start as usize..expected.end as usize], format!("*p == core.old(*p) +@ {other}"));
            for scope in [package, ScalarCheckerScope::MainFlowOnly] {
                let actual = verify(delta, Some((selected, exit)), scope).1.unwrap();
                assert!(actual.active && actual.directives.is_empty());
                let (text, rejected) = verify(delta, Some((selected, 253)), scope);
                let rejected = rejected.unwrap();
                let [failed] = rejected.directives.as_slice() else { panic!("one original checked value"); };
                assert_eq!(&text[failed.condition.start as usize..failed.condition.end as usize], "counter == 253");
                assert!(verify(delta, Some((!selected, exit)), scope).1.is_err(), "cannot use the opposite effect");
            }
        }
    }
}

#[test]
fn unsigned_radix_lexical_requirements_keep_full_width_native_keys_exact() {
    use wosy_compiler::{
        derive_scalar_declarations_from_cst, parse_source, prepare_loaded_scalar_ordered_local_proof_contexts,
        ScalarCheckerScope, ScalarPreparationInputs, ScalarTargetLayout,
    };
    let owner = wosy_syntax::SourceIdentity::new(
        "local".into(), "app".into(), "src/main.w".into(), "actual-unsigned-radix-relations".into());
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prove = |ty, region: &str, claim: &str, expected: &[u128]| {
            let text = format!(r#"%%start
                f32({ty}) query = fn(key) {{
                    {ty} quotient = key / 7;
                    {ty} residue = key % 7;
                    if ({region}) {{
                        core.require({claim}, {{.stdout="";.stderr="unsigned radix";.code=13;.files=[];}});
                        1.0
                    }} else {{ 0.0 }}
                }};
            %%end"#);
            let prepare = || {
                let parsed = parse_source(owner.clone(), text.clone(), &[]);
                assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
                prepare_loaded_scalar_ordered_local_proof_contexts(
                    vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
                    [], vec![owner.clone()], ScalarPreparationInputs { target_layout }, ScalarCheckerScope::CurrentPackage, Vec::new(),
                ).unwrap()
            };
            let first = prepare().run_private_authored_root(std::num::NonZeroUsize::MIN).unwrap_or_else(|error| panic!("{ty} {region} / {claim} (capped): {error:?}")).0;
            let all = prepare().run().unwrap_or_else(|error| panic!("{ty} {region} / {claim} (uncapped): {error:?}"));
            assert!(first.active && all.active);
            assert_eq!(first.directives, all.directives[..all.directives.len().min(1)]);
            assert_eq!(all.directives.len(), expected.len(), "{ty} {region} / {claim}");
            for (failure, expected) in all.directives.iter().zip(expected) {
                assert_eq!(&text[failure.condition.start as usize..failure.condition.end as usize], claim);
                let expected = expected.to_string();
                assert!(failure.witness.intervals_at(0, 0).unwrap()
                    .map(|(lo, hi)| (lo.to_string(), hi.to_string())).eq([(expected.clone(), expected)]));
            }
        };
        prove("u64", "key >= 500", "quotient > residue", &[]);
        prove("u64", "key >= 500", "quotient < residue", &[500]);
        prove("u128", "key <= 500", "key > residue && quotient > residue", &[0, 8]);
        prove("u128", "key >= 0", "key >= residue && key >= quotient", &[]);
        let first = u128::MAX - 2;
        let region = format!("key >= {first}");
        prove("u128", &region, "key > quotient && quotient > residue", &[]);
        prove("u128", &region, "key < quotient && quotient < residue", &[first]);
    }
}

#[test]
fn pure_terminal_pairs_keep_all_order_paths_without_materializing_the_domain() {
    use wosy_compiler::{
        derive_scalar_declarations_from_cst, parse_source, prepare_loaded_scalar_ordered_local_proof_contexts,
        ScalarCheckerScope, ScalarPreparationInputs, ScalarTargetLayout,
    };
    let owner = wosy_syntax::SourceIdentity::new(
        "local".into(), "app".into(), "src/main.w".into(), "full-width-terminal-pair".into());
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for (ty, smallest) in [("u128", "0".to_owned()), ("i128", i128::MIN.to_string())] {
            let verify = |claim: &str| {
                let text = format!(r#"%%start
                    f32({ty}, {ty}) query = fn(left, right) {{
                        core.require({claim}, {{.stdout="";.stderr="exact relational continuation";.code=65;.files=[];}});
                        1.0
                    }};
                %%end"#);
                let prepare = || {
                    let parsed = parse_source(owner.clone(), text.clone(), &[]);
                    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
                    prepare_loaded_scalar_ordered_local_proof_contexts(
                        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
                        [], vec![owner.clone()], ScalarPreparationInputs { target_layout },
                        ScalarCheckerScope::CurrentPackage, Vec::new(),
                    ).unwrap()
                };
                let first = prepare().run_private_authored_root(std::num::NonZeroUsize::MIN)
                    .unwrap_or_else(|err| panic!("{ty} {claim}: {err:?}")).0;
                let all = prepare().run().unwrap_or_else(|err| panic!("{ty} {claim}: {err:?}"));
                assert!(first.active && all.active);
                assert_eq!(first.directives, all.directives[..all.directives.len().min(1)]);
                for diagnostic in &all.directives {
                    assert_eq!(&text[diagnostic.condition.start as usize..diagnostic.condition.end as usize], claim);
                }
                all.directives
            };
            let covered = verify("left < right || right == left || right < left");
            assert!(covered.is_empty());
            let equal = verify("left < right || right < left");
            let [failed] = equal.as_slice() else { panic!("only equality can refute"); };
            for axis in [0, 1] {
                assert!(failed.witness.intervals_at(0, axis).unwrap().map(|(lo, hi)| (lo.to_string(), hi.to_string()))
                    .eq([(smallest.clone(), smallest.clone())]));
            }
            assert_eq!(verify("left < right && right <= left").len(), 2,
                "short-circuit and evaluated-RHS failures remain separate structural paths");
            assert_eq!(verify("left > 0 && left <= right && right <= 3").len(), 3,
                "each false position in the exact route-score shape has a distinct witness");
            assert!(verify("left > 0 || right > 3 || left < right || right <= left").is_empty(),
                "literal guards do not lose the remaining pair order");
        }
    }
}


#[test]
fn isolated_full_width_pair_branches_keep_real_paths_and_diagnostics() {
    use wosy_compiler::{
        derive_scalar_declarations_from_cst, parse_source, prepare_loaded_scalar_ordered_local_proof_contexts,
        ScalarCheckerScope, ScalarPreparationInputs, ScalarTargetLayout,
    };
    let owner = wosy_syntax::SourceIdentity::new(
        "local".into(), "app".into(), "src/main.w".into(), "full-width-pair-branches".into());
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for (ty, floor) in [("u128","0".to_owned()),("i128",i128::MIN.to_string())] {
            let query=|guard:&str, expected:&str, piecewise:bool| {
                let (then_value,else_value,continuation) = if piecewise { ("1.0","2.0","") }
                    else { ("","","; 1.0") };
                let text = format!(r#"%%start
                    f32({ty},{ty}) query = fn(left,right) {{
                        if ({guard}) {{
                            core.require(left <= right, {{.stdout="";.stderr="strict branch";.code=70;.files=[];}});
                            {then_value}
                        }} else {{
                            core.require({expected}, {{.stdout="";.stderr="complementary branch";.code=71;.files=[];}});
                            {else_value}
                        }} {continuation}
                    }};
                %%end"#);
                let parse = parse_source(owner.clone(),text.clone(),&[]);
                assert!(parse.diagnostics.is_empty(),"{:?}",parse.diagnostics);
                let symbolic = prepare_loaded_scalar_ordered_local_proof_contexts(
                    vec![(derive_scalar_declarations_from_cst(parse.result.canonical_cst()),Vec::new())],
                    [], vec![owner.clone()], ScalarPreparationInputs { target_layout },
                    ScalarCheckerScope::CurrentPackage,Vec::new(),
                ).unwrap().run_private_authored_root(std::num::NonZeroUsize::MIN)
                    .unwrap_or_else(|err| panic!("{ty} ({guard}) ({expected}): {err:?}")).0;
                let published=Fixture::new();
                let layout=if target_layout==ScalarTargetLayout::NATIVE64 {"native"} else {"wasm-wasip1"};
                published.package("",layout,"dev","",&text);
                let result=published.run(&["--declared-package"]);
                if symbolic.directives.is_empty() {
                    assert_terminal(&result,0,b"",b"");
                } else {
                    assert_terminal(&result,71,b"",b"complementary branch");
                }
                symbolic
            };
            let proved = query("left < right","left >= right",false);
            assert!(proved.active && proved.directives.is_empty());
            let failed = query("left < right","left > right",false);
            let [only] = failed.directives.as_slice() else { panic!("only the real equality path can fail"); };
            assert_eq!(only.code().to_string(),"71");
            for axis in [0,1] {
                assert!(only.witness.intervals_at(0,axis).unwrap().map(|(lo,hi)| (lo.to_string(),hi.to_string()))
                    .eq([(floor.clone(),floor.clone())]));
            }
            let offset = query("left < right && right > 0","left >= right || right <= 0",false);
            assert!(offset.active && offset.directives.is_empty());
            let piecewise = query("left < right","left >= right",true);
            assert!(piecewise.active && piecewise.directives.is_empty());
            let piecewise_failed = query("left < right","left > right",true);
            let [only] = piecewise_failed.directives.as_slice() else { panic!("entire selected tail still has one false region"); };
            assert_eq!(only.code().to_string(),"71");
            for axis in [0,1] {
                assert!(only.witness.intervals_at(0,axis).unwrap().map(|(lo,hi)| (lo.to_string(),hi.to_string()))
                    .eq([(floor.clone(),floor.clone())]));
            }
        }
    }
}


#[test]
fn exact_wide_started_scalar_calls_keep_every_typed_argument() {
    for layout in ["native","wasm-wasip1"] {
        for arity in [3,12,96] {
            let fixture=Fixture::new();
            let names=(0..arity).map(|slot|format!("p{slot}")).collect::<Vec<_>>();
            let types=vec!["i32";arity].join(",");
            let formals=names.join(",");
            let mut body=String::from("i32 sum0=p0;");
            for slot in 1..arity {
                body.push_str(&format!("i32 sum{slot}=sum{}+p{slot};",slot-1));
            }
            let last_sum=format!("sum{}",arity-1);
            let expected=arity*(arity+1)/2;
            let run=|last, nested| {
                let (body,last_sum)=if nested {
                    (format!("i32 nested={};",names.join("+")),"nested")
                } else { (body.clone(),last_sum.as_str()) };
                let values=(1..arity).chain([last]).map(|v|v.to_string()).collect::<Vec<_>>().join(",");
                let source=format!(r#"%%start
                    i32({types}) calc=fn({formals}) {{
                        {body}
                        core.require({last_sum}=={expected},{{.stdout="";.stderr="original wide call";.code=72;.files=[];}});
                        {last_sum}
                    }};
                    i32 answer=calc({values});
                    core.require(answer=={expected},{{.stdout="";.stderr="actual returned binding";.code=73;.files=[];}});
                %%end"#);
                fixture.package("",layout,"dev","",&source);
                fixture.run(&["--main-flow-only"])
            };
            for nested in [false,true] {
                assert_terminal(&run(arity,nested),0,b"",b"");
                assert_terminal(&run(arity+1,nested),72,b"",b"original wide call");
            }
        }
    }
}

#[test]
fn exact_nested_local_arithmetic_keeps_signed_width_and_operand_grouping() {
    let program=r#"%%start
        i8(i8,i8,i8) calc=fn(a,b,c) {
            i8 nested=a-(b+c);
            core.require(nested == -128,{.stdout="";.stderr="nested signed group";.code=74;.files=[];});
            nested
        };
        i8 answer=calc(-110,7,11);
        core.require(answer == -128,{.stdout="";.stderr="exact local return";.code=75;.files=[];});
    %%end"#;
    for layout in ["native","wasm-wasip1"] {
        let fixture=Fixture::new();
        fixture.package("",layout,"dev","",program);
        assert_terminal(&fixture.run(&["--main-flow-only"]),0,b"",b"");
        fixture.package("",layout,"dev","",&program.replace("a-(b+c)","a-b+c"));
        assert_terminal(&fixture.run(&["--main-flow-only"]),74,b"",b"nested signed group");
        fixture.package("",layout,"dev","",&program.replace("calc(-110,7,11)","calc(-127,7,11)"));
        assert!(!fixture.run(&["--main-flow-only"]).status.success(),
            "an out-of-width intermediate/result cannot establish the original signed claim");
    }
}

#[test]
fn exact_nested_wide_startup_distinguishes_rank_arithmetic_and_bitwise_controls() {
    for layout in ["native","wasm-wasip1"] {
        for (tree,arguments,wrong,invalid,expected,code) in [
            ("(((a*b)+c)/d)%e", "9,5,7,4,5", "9,5,3,4,5", "9,5,3,0,5", 3, 76),
            ("(((a^b)&c)>>d)|e", "125,38,127,2,3", "125,38,127,3,3", "125,38,127,32,3", 23, 77),
        ] {
            let fixture=Fixture::new();
            let check=|values| {
                let source=format!(r#"%%start
                    i32(i32,i32,i32,i32,i32) calc=fn(a,b,c,d,e) {{
                        i32 nested={tree};
                        core.require(nested=={expected},{{.stdout="";.stderr="typed nested result";.code={code};.files=[];}});
                        nested
                    }};
                    i32 answer=calc({values});
                    core.require(answer=={expected},{{.stdout="";.stderr="actual return";.code=78;.files=[];}});
                %%end"#);
                fixture.package("",layout,"dev","",&source);
                fixture.run(&["--main-flow-only"])
            };
            assert_terminal(&check(arguments),0,b"",b"");
            assert_terminal(&check(wrong),code,b"",b"typed nested result");
            assert!(!check(invalid).status.success(),"invalid division/shift is not a proved input");
        }
    }
}

#[test]
fn state_cleared_typed_local_proof_does_not_depend_on_builder_opacity() {
    let source=r#"%%start
        i32 live=0;
        unit() path=fn{
            live=1;
            f32 cell=-1.6;
            f32 shifted=cell+0.2;
            core.require(shifted<0.0,{.stdout="";.stderr="state-cleared local";.code=89;.files=[];});
        };
    %%end"#;
    for layout in ["native","wasm-wasip1"] {
        for manifest in ["",OPAQUE_CHECK_BUILDER] {
            let fixture=Fixture::new();
            for flags in [&["--declared-package"][..],&["--declared-package","--all-errors"][..]] {
                fixture.package("",layout,"dev",manifest,source);
                assert_terminal(&fixture.run(flags),0,b"",b"");
                fixture.package("",layout,"dev",manifest,&source.replace("-1.6","0.4"));
                assert!(!fixture.run(flags).status.success());
            }
        }
    }
}

#[test]
fn completed_source_observes_only_authenticated_literal_array_cells() {
    for layout in ["native", "wasm-wasip1"] {
        let fixture=Fixture::new();
        let source=r#"%%start
            i32[2] line=[-1,2];
            i32[2][2] grid=[[-1,2],[3,4]];
            i32 live=0;
            unit() route=fn{
                live=1;
                core.require(line[1]==2 && grid[1][0]==3,
                    {.stdout="";.stderr="grid receipt";.code=87;.files=[];});
            };
        %%end"#;
        fixture.package("",layout,"dev","",source);
        assert_terminal(&fixture.run(&["--declared-package","--all-errors"]),0,b"",b"");
        fixture.package("",layout,"dev","",&source.replace("[3,4]","[-3,4]"));
        assert_terminal(&fixture.run(&["--declared-package"]),87,b"",b"grid receipt");
        assert_terminal(&fixture.run(&["--declared-package","--all-errors"]),87,b"",b"grid receipt");
        fixture.package("",layout,"dev","",&source.replace("%%end","unit() alter=fn{grid[1][0]=8;}; %%end"));
        assert!(!fixture.run(&["--declared-package"]).status.success(),
            "even a distinct late typed writer denies immutable-array authority");
        fixture.package("",layout,"dev","",&source.replace("%%end",
            "i32() expose=fn{*i32 cell=&grid[1][0]; *cell}; %%end"));
        let exposed=fixture.run(&["--declared-package"]);
        assert_terminal(&exposed,2,b"",b"wosy: check: unsupported analysis; no result published\n");
        fixture.package("",layout,"dev",OPAQUE_CHECK_BUILDER,source);
        assert!(!fixture.run(&["--declared-package"]).status.success());

        let geometry=r#"%%start
            f32[2][2] points=[[0.0,-0.5],[3.8,-1.6]];
            i32 live=0;
            unit() path=fn{
                live=1;
                core.require(points[1][1]<0.0,
                    {.stdout="";.stderr="geometry receipt";.code=88;.files=[];});
            };
        %%end"#;
        fixture.package("",layout,"dev","",geometry);
        assert_terminal(&fixture.run(&["--declared-package","--all-errors"]),0,b"",b"");
        fixture.package("",layout,"dev","",&geometry.replace("-1.6","0.4"));
        assert_terminal(&fixture.run(&["--declared-package"]),88,b"",b"geometry receipt");

        let using_local=geometry.replace("core.require(points[1][1]<0.0,",
            "f32 z=points[1][1]; f32 shifted=z+0.2; core.require(shifted<0.0,");
        fixture.package("",layout,"dev","",&using_local);
        assert_terminal(&fixture.run(&["--declared-package","--all-errors"]),0,b"",b"");
        fixture.package("",layout,"dev","",&using_local.replace("-1.6","0.4"));
        assert_terminal(&fixture.run(&["--declared-package","--all-errors"]),88,b"",b"geometry receipt");
        let lexical_literal=using_local.replace("f32 z=points[1][1]", "f32 z=-1.6");
        fixture.package("",layout,"dev","",&lexical_literal);
        assert_terminal(&fixture.run(&["--declared-package"]),0,b"",b"");
        fixture.package("",layout,"dev",OPAQUE_CHECK_BUILDER,&using_local);
        assert!(!fixture.run(&["--declared-package"]).status.success());
    }
}

#[test]
fn completed_state_refutations_keep_routine_and_structural_path_order() {
    for layout in ["native", "wasm-wasip1"] {
        let fixture=Fixture::new();
        let original=r#"%%start
            i32 fixed=-7;
            i32 live=0;
            unit() first=fn{
                live=1;
                if(fixed<0) {
                    core.require(fixed==-7,{.stdout="1";.stderr="[first]";.code=85;.files=[];});
                };
            };
            unit() second=fn{
                live=2;
                core.require(fixed==-7,{.stdout="2";.stderr="[second]";.code=86;.files=[];});
            };
        %%end"#;
        fixture.package("",layout,"dev","",original);
        assert_terminal(&fixture.run(&["--declared-package","--all-errors"]),0,b"",b"");
        let altered=original.replace("fixed=-7", "fixed=-6");
        fixture.package("",layout,"dev","",&altered);
        assert_terminal(&fixture.run(&["--main-flow-only"]),0,b"",b"");
        assert_terminal(&fixture.run(&["--declared-package"]),85,b"1",b"[first]");
        assert_terminal(&fixture.run(&["--declared-package","--max-errors","2"]),85,b"12",b"[first][second]");
        assert_terminal(&fixture.run(&["--declared-package","--all-errors"]),85,b"12",b"[first][second]");
        fixture.package("",layout,"dev",OPAQUE_CHECK_BUILDER,&altered);
        let unavailable=fixture.run(&["--declared-package","--all-errors"]);
        assert_ne!(unavailable.status.code(),Some(85));
        assert!(!unavailable.status.success() && unavailable.stdout.is_empty());
    }
}

#[test]
fn completed_source_snapshot_recognizes_authored_signed_literals_only_with_live_authority() {
    for layout in ["native", "wasm-wasip1"] {
        let fixture = Fixture::new();
        let source = r#"%%start
            f32 fixed=-1.6;
            i32 offset=-7;
            i32 latest=0;
            unit() dormant=fn{
                latest=0;
                core.require(fixed<0.0 && offset==-7,{.stdout="";.stderr="ordinary signed literal";.code=84;.files=[];});
            };
        %%end"#;
        fixture.package("", layout, "dev", "", source);
        assert_terminal(&fixture.run(&["--declared-package"]), 0, b"", b"");
        fixture.package("", layout, "dev", "", &source.replace("fixed=-1.6", "fixed=1.6"));
        assert!(!fixture.run(&["--declared-package"]).status.success());
        fixture.package("", layout, "dev", "", &source.replace(
            "                latest=0;", "                latest=0; fixed=1.6;"));
        assert!(!fixture.run(&["--declared-package"]).status.success());
        fixture.package("", layout, "dev", OPAQUE_CHECK_BUILDER, source);
        assert!(!fixture.run(&["--declared-package"]).status.success(),
            "an authored startup literal does not authorize an opaque artifact entry");
    }
}

#[test]
fn exact_plain_startup_return_applies_resolved_mixed_width_integer_conversions() {
    for layout in ["native", "wasm-wasip1"] {
        let fixture = Fixture::new();
        let source = r#"%%start
            i32(i32,i32,i32) calc=fn(a,n,b){
                core.int_trunc<i32>((core.int_extend<i64>(a)>>core.int_extend<i64>(n)) ^ core.int_extend<i64>(b))
            };
            i32 answer=calc(-9,2,5);
            core.require(answer==-8,{.stdout="";.stderr="typed cast tree";.code=80;.files=[];});
        %%end"#;
        fixture.package("", layout, "dev", "", source);
        assert_terminal(&fixture.run(&["--main-flow-only"]), 0, b"", b"");
        fixture.package("", layout, "dev", "", &source.replace("calc(-9,2,5)", "calc(-9,1,5)"));
        assert_terminal(&fixture.run(&["--main-flow-only"]), 80, b"", b"typed cast tree");
        fixture.package("", layout, "dev", "", &source.replace("calc(-9,2,5)", "calc(-9,64,5)"));
        assert!(!fixture.run(&["--main-flow-only"]).status.success());

        let reinterpret = r#"%%start
            i16(i8) sign=fn(value){core.int_trunc<i16>(core.int_extend<u32>(value))};
            i16(u8) zero=fn(value){core.int_extend<i16>(value)};
            i16 signed_value=sign(-128);
            i16 unsigned_value=zero(128);
            core.require(signed_value==-128,{.stdout="";.stderr="signed conversion";.code=81;.files=[];});
            core.require(unsigned_value==128,{.stdout="";.stderr="unsigned conversion";.code=82;.files=[];});
        %%end"#;
        fixture.package("", layout, "dev", "", reinterpret);
        assert_terminal(&fixture.run(&["--main-flow-only"]), 0, b"", b"");
        fixture.package("", layout, "dev", "", &reinterpret.replace("sign(-128)", "sign(-127)"));
        assert_terminal(&fixture.run(&["--main-flow-only"]), 81, b"", b"signed conversion");
        fixture.package("", layout, "dev", "", &reinterpret.replace("zero(128)", "zero(129)"));
        assert_terminal(&fixture.run(&["--main-flow-only"]), 82, b"", b"unsigned conversion");
    }
}

#[test]
fn exact_plain_startup_return_carries_the_original_pure_nested_expression() {
    for layout in ["native","wasm-wasip1"] {
        let fixture=Fixture::new();
        let source=r#"%%start
            i32(i32,i32,i32,i32,i32) calc=fn(a,b,c,d,e){ (((a*b)+c)/d)%e };
            i32 answer=calc(9,5,7,4,5);
            core.require(answer==3,{.stdout="";.stderr="actual pure tail";.code=79;.files=[];});
        %%end"#;
        fixture.package("",layout,"dev","",source);
        assert_terminal(&fixture.run(&["--main-flow-only"]),0,b"",b"");
        fixture.package("",layout,"dev","",&source.replace("calc(9,5,7,4,5)","calc(9,5,3,4,5)"));
        assert_terminal(&fixture.run(&["--main-flow-only"]),79,b"",b"actual pure tail");
        fixture.package("",layout,"dev","",&source.replace("calc(9,5,7,4,5)","calc(9,5,7,0,5)"));
        assert!(!fixture.run(&["--main-flow-only"]).status.success());
    }
}
#[test]
fn finite_float_pairs_use_every_order_cell_and_original_branch_diagnostics() {
    for layout in ["native","wasm-wasip1"] {
        for ty in ["f32","f64"] {
            let original=r#"%%start
                unit(TYPE,TYPE) compare=fn(a,b){
                    if(a<b) {
                        core.require(b>a,{.stdout="L";.stderr="[less]";.code=90;.files=[];});
                    } else {
                        if(a==b) {
                            core.require(b<=a,{.stdout="E";.stderr="[equal]";.code=91;.files=[];});
                        } else {
                            core.require(a>b,{.stdout="G";.stderr="[greater]";.code=92;.files=[];});
                        };
                    };
                    core.require(a==a,{.stdout="R";.stderr="[reflexive]";.code=93;.files=[];});
                };
            %%end"#.replace("TYPE",ty);
            for manifest in ["",OPAQUE_CHECK_BUILDER] {
                let fixture=Fixture::new();
                for flags in [&["--declared-package"][..],&["--declared-package","--all-errors"][..]] {
                    fixture.package("",layout,"dev",manifest,&original);
                    assert_terminal(&fixture.run(flags),0,b"",b"");
                    fixture.package("",layout,"dev",manifest,&original.replace("b<=a", "b<a"));
                    assert_terminal(&fixture.run(flags),91,b"E",b"[equal]");
                }
                let altered=original.replace("b>a,{","b<a,{").replace("b<=a,{","b<a,{").replace("a>b,{","a<b,{");
                fixture.package("",layout,"dev",manifest,&altered);
                assert_terminal(&fixture.run(&["--main-flow-only"]),0,b"",b"");
                assert_terminal(&fixture.run(&["--declared-package"]),90,b"L",b"[less]");
                assert_terminal(&fixture.run(&["--declared-package","--max-errors","2"]),90,b"LE",b"[less][equal]");
                assert_terminal(&fixture.run(&["--declared-package","--all-errors"]),90,b"LEG",b"[less][equal][greater]");
            }
        }
    }
}

#[test]
fn finite_float_pair_boolean_paths_preserve_negation_short_circuit_and_fallthrough() {
    for layout in ["native","wasm-wasip1"] {
        for ty in ["f32","f64"] {
            let original=r#"%%start
                unit(TYPE,TYPE) compare=fn(a,b){
                    if (!(a==b) && (a<b || b<a)) {
                        core.require((b>a && a!=b) || (b<a && !(a!=a) && a>b),
                            {.stdout="D";.stderr="[distinct]";.code=94;.files=[];});
                    };
                    core.require(a<=b || b<=a,{.stdout="T";.stderr="[total]";.code=95;.files=[];});
                };
            %%end"#.replace("TYPE",ty);
            for manifest in ["",OPAQUE_CHECK_BUILDER] {
                let fixture=Fixture::new();
                for flags in [&["--declared-package"][..],&["--declared-package","--all-errors"][..]] {
                    fixture.package("",layout,"dev",manifest,&original);
                    assert_terminal(&fixture.run(flags),0,b"",b"");
                    fixture.package("",layout,"dev",manifest,&original.replace("!(a!=a)","(a!=a)"));
                    assert_terminal(&fixture.run(flags),94,b"D",b"[distinct]");
                }
            }
        }
    }
}

#[test]
fn finite_float_literal_thresholds_keep_pair_constraints_and_discrete_neighbors() {
    for layout in ["native","wasm-wasip1"] {
        for (ty,zeros,first,second) in [("f32",44,"14","28"),("f64",323,"49","99")] {
            let minimum=format!("0.{}{first}","0".repeat(zeros));
            let successor=format!("0.{}{second}","0".repeat(zeros));
            let original=r#"%%start
                unit(TYPE,TYPE) compare=fn(a,b){
                    if (a>=1.0 && b<=1.0) {
                        core.require(b<=a,{.stdout="P";.stderr="[pair-order]";.code=96;.files=[];});
                    };
                    if (a>=-0.0 && a<=0.0) {
                        core.require(a==-0.0,{.stdout="Z";.stderr="[signed-zero]";.code=97;.files=[];});
                    };
                    if (a>0.0 && a<MINIMUM) {
                        core.require(false,{.stdout="S";.stderr="[subnormal-neighbor]";.code=98;.files=[];});
                    };
                };
            %%end"#.replace("TYPE",ty).replace("MINIMUM",&minimum);
            for manifest in ["",OPAQUE_CHECK_BUILDER] {
                let fixture=Fixture::new();
                for flags in [&["--declared-package"][..],&["--declared-package","--all-errors"][..]] {
                    fixture.package("",layout,"dev",manifest,&original);
                    assert_terminal(&fixture.run(flags),0,b"",b"");
                    fixture.package("",layout,"dev",manifest,&original.replace("b<=a,{","b<a,{"));
                    assert_terminal(&fixture.run(flags),96,b"P",b"[pair-order]");
                    fixture.package("",layout,"dev",manifest,&original.replace(&minimum,&successor));
                    assert_terminal(&fixture.run(flags),98,b"S",b"[subnormal-neighbor]");
                }
            }
        }
    }
}

#[test]
fn finite_float_reflection_keeps_original_and_negated_pair_order_correlated() {
    for layout in ["native","wasm-wasip1"] {
        for ty in ["f32","f64"] {
            let original=r#"%%start
                unit(TYPE,TYPE) compare=fn(a,b){
                    if (a>=0.0 && b>=0.0) {
                        core.require(a>=-b && -b<=a,{.stdout="P";.stderr="[reflected-positive]";.code=100;.files=[];});
                    };
                    if (a<0.0 && b<0.0 && a>b) {
                        core.require(-a< -b,{.stdout="N";.stderr="[reflected-negative]";.code=101;.files=[];});
                    };
                    if (a<=b && a<=-b && a>=0.0) {
                        core.require(a==0.0 && b==0.0,{.stdout="Z";.stderr="[reflected-origin]";.code=102;.files=[];});
                    };
                };
                unit(TYPE) single=fn(x){
                    if (x<0.0) {
                        core.require(-x>x && -x>0.0,{.stdout="S";.stderr="[single-negative]";.code=103;.files=[];});
                    } else {
                        core.require(-x<=x,{.stdout="S";.stderr="[single-positive]";.code=104;.files=[];});
                    };
                };
            %%end"#.replace("TYPE",ty);
            for manifest in ["",OPAQUE_CHECK_BUILDER] {
                let fixture=Fixture::new();
                for flags in [&["--declared-package"][..],&["--declared-package","--all-errors"][..]] {
                    fixture.package("",layout,"dev",manifest,&original);
                    assert_terminal(&fixture.run(flags),0,b"",b"");
                    fixture.package("",layout,"dev",manifest,&original.replace("b==0.0,{","b>0.0,{"));
                    assert_terminal(&fixture.run(flags),102,b"Z",b"[reflected-origin]");
                    fixture.package("",layout,"dev",manifest,&original.replace("-x<=x,{","-x<x,{"));
                    assert_terminal(&fixture.run(flags),104,b"S",b"[single-positive]");
                }
            }
        }
    }
}

#[test]
fn finite_float_lexical_aliases_preserve_original_binding_identity_across_branches() {
    for layout in ["native","wasm-wasip1"] {
        for ty in ["f32","f64"] {
            let original=r#"%%start
                unit(TYPE,TYPE) compare=fn(a,b){
                    TYPE origin=a;
                    TYPE opposite=-b;
                    TYPE duplicate=opposite;
                    TYPE z=-0.0;
                    if (origin<=b && origin<=duplicate && origin>=z) {
                        TYPE scoped=-origin;
                        core.require(scoped==0.0 && duplicate==z,
                            {.stdout="Z";.stderr="[scoped-alias]";.code=105;.files=[];});
                    } else {
                        TYPE scoped=-duplicate;
                        core.require(scoped==b,{.stdout="R";.stderr="[scope-return]";.code=106;.files=[];});
                    };
                    core.require(origin==a,{.stdout="A";.stderr="[outer-alias]";.code=107;.files=[];});
                };
            %%end"#.replace("TYPE",ty);
            for manifest in ["",OPAQUE_CHECK_BUILDER] {
                let fixture=Fixture::new();
                for flags in [&["--declared-package"][..],&["--declared-package","--all-errors"][..]] {
                    fixture.package("",layout,"dev",manifest,&original);
                    assert_terminal(&fixture.run(flags),0,b"",b"");
                    fixture.package("",layout,"dev",manifest,&original.replace("duplicate==z","duplicate>z"));
                    assert_terminal(&fixture.run(flags),105,b"Z",b"[scoped-alias]");
                    fixture.package("",layout,"dev",manifest,&original.replace("scoped==b","scoped!=b"));
                    assert_terminal(&fixture.run(flags),106,b"R",b"[scope-return]");
                }
            }
        }
    }
}

#[test]
fn finite_float_pure_terminal_results_preserve_obligations_in_selected_value_branches() {
    for layout in ["native","wasm-wasip1"] {
        for ty in ["f32","f64"] {
            let original=r#"%%start
                bool(TYPE,TYPE) compare=fn(a,b){
                    if (a<=b) {
                        core.require(b>=a,{.stdout="B";.stderr="[bool-left]";.code=108;.files=[];});
                        a==b
                    } else {
                        core.require(a>b,{.stdout="B";.stderr="[bool-right]";.code=109;.files=[];});
                        false
                    }
                };
                TYPE(TYPE) magnitude=fn(value){
                    if (value<0.0) {
                        core.require(-value>0.0,{.stdout="F";.stderr="[float-negative]";.code=110;.files=[];});
                        -value
                    } else {
                        core.require(value>=0.0,{.stdout="F";.stderr="[float-nonnegative]";.code=111;.files=[];});
                        value
                    }
                };
            %%end"#.replace("TYPE",ty);
            for manifest in ["",OPAQUE_CHECK_BUILDER] {
                let fixture=Fixture::new();
                for flags in [&["--declared-package"][..],&["--declared-package","--all-errors"][..]] {
                    fixture.package("",layout,"dev",manifest,&original);
                    assert_terminal(&fixture.run(flags),0,b"",b"");
                    fixture.package("",layout,"dev",manifest,&original.replace("b>=a,{","b>a,{"));
                    assert_terminal(&fixture.run(flags),108,b"B",b"[bool-left]");
                    fixture.package("",layout,"dev",manifest,&original.replace("value>=0.0,{","value>0.0,{"));
                    assert_terminal(&fixture.run(flags),111,b"F",b"[float-nonnegative]");
                }
            }
        }
    }
}

#[test]
fn finite_float_symbolic_calls_require_exact_declared_unary_effects() {
    for layout in ["native","wasm-wasip1"] {
        for ty in ["f32","f64"] {
            let original=r#"%%start
                TYPE(TYPE) mirror=fn(v){ -v };
                TYPE(TYPE) identify=fn(v){ v };
                unit(TYPE,TYPE) compare=fn(a,b) {
                    TYPE fa=identify(a);
                    TYPE fb=identify(mirror(b));
                    if (fa<=b && fa<=fb && fa>=0.0) {
                        core.require(fa==0.0 && fb==0.0,
                            {.stdout="H";.stderr="[resolved-helper]";.code=112;.files=[];});
                    };
                };
            %%end"#.replace("TYPE",ty);
            for manifest in ["",OPAQUE_CHECK_BUILDER] {
                let fixture=Fixture::new();
                for flags in [&["--declared-package"][..],&["--declared-package","--all-errors"][..]] {
                    fixture.package("",layout,"dev",manifest,&original);
                    assert_terminal(&fixture.run(flags),0,b"",b"");
                    fixture.package("",layout,"dev",manifest,&original.replace("mirror=fn(v){ -v }","mirror=fn(v){ v }"));
                    assert_terminal(&fixture.run(flags),112,b"H",b"[resolved-helper]");
                }
            }
        }
    }
}

#[test]
fn readonly_numeric_reuse_authenticates_current_seed_not_just_same_arguments() {
    for layout in ["native","wasm-wasip1"] {
        let original=r#"%%start
            i32 seed=0;
            i32(i32) sample=fn(x){ x+seed };
            unit() verify=fn {
                seed=1;
                i32 a=sample(4);
                i32 b=sample(4);
                seed=2;
                i32 c=sample(4);
                core.require(a==5 && b==5 && c==6,
                    {.stdout="S";.stderr="[current-seed]";.code=115;.files=[];});
            };
        %%end"#;
        for flags in [&["--declared-package"][..],&["--declared-package","--all-errors"][..]] {
            let fixture=Fixture::new();
            fixture.package("",layout,"dev","",original);
            assert_terminal(&fixture.run(flags),0,b"",b"");
            fixture.package("",layout,"dev","",&original.replace("seed=2;","seed=3;"));
            assert!(!fixture.run(flags).status.success(),"the earlier seed cannot authenticate stale data");
        }
    }
}

#[test]
fn completed_readonly_return_proves_hypothetical_repetition_without_live_effect_assumptions() {
    let original=r#"%%start
        i32(i32) sample=fn(x){ x*x-1 };
        unit(i32,i32) verify=fn(a,b){
            i32 first=sample(a);
            i32 second=sample(b);
            core.require(first==sample(a),{.stdout="";.stderr="first repeated result";.code=91;.files=[];});
            core.require(second==sample(b),{.stdout="";.stderr="second repeated result";.code=92;.files=[];});
        };
    %%end"#;
    for target in ["native","wasm-wasip1"] {
        let fixture=Fixture::new();
        for manifest in ["",OPAQUE_CHECK_BUILDER] {
            for flags in [&["--declared-package"][..],&["--declared-package","--all-errors"][..]] {
                fixture.package("",target,"dev",manifest,original);
                assert_terminal(&fixture.run(flags),0,b"",b"");
                for replacement in ["first!=sample(a)","first==sample(b)"] {
                    fixture.package("",target,"dev",manifest,&original.replace("first==sample(a)",replacement));
                    assert!(!fixture.run(flags).status.success(),"unexpectedly proved {replacement}");
                }
            }
        }
    }
}

#[test]
fn a_closed_source_cache_proves_initial_cells_and_authenticated_arrivals() {
    let original=r#"%%start
        i32 seed=7;
        i32[2] blank=[0,0];
        i32[2] key=blank;
        i32[2] seed_key=blank;
        i32[2] values=blank;
        unit(i32) change_seed=fn(next){seed=next;};
        i32(i32) data=fn(x){x+seed};
        i32(i32,u64) lookup=fn(x,cell){
            if (key[cell]!=x || seed_key[cell]!=seed) {
                key[cell]=x;
                seed_key[cell]=seed;
                values[cell]=data(x);
            };
            core.require(values[cell]==data(x),{.stdout="";.stderr="typed cache invariant";.code=93;.files=[];});
            values[cell]
        };
        i32(i32) driver=fn(x){lookup(x,1)};
    %%end"#;
    for target in ["native","wasm-wasip1"] {
        let fixture=Fixture::new();
        for flags in [&["--declared-package"][..],&["--declared-package","--all-errors"][..]] {
            fixture.package("",target,"dev","",original);
            assert_terminal(&fixture.run(flags),0,b"",b"");
            let inert=original.replace("%%end","unit() idle=fn{}; unit() initialize=fn{idle();}; initialize(); %%end");
            fixture.package("",target,"dev","",&inert);
            assert_terminal(&fixture.run(flags),0,b"",b"");
            let disjoint=original.replace("%%end","i32 scratch=0; unit() change=fn{scratch=9;}; unit() initialize=fn{change();}; initialize(); %%end");
            fixture.package("",target,"dev","",&disjoint);
            assert_terminal(&fixture.run(flags),0,b"",b"");
            for changed in [
                original.replace("i32 seed=7;","i32 seed=1;")
                    .replace("i32[2] blank=[0,0];","i32[2] blank=[0,0]; unit() corrupt_blank=fn{blank[1]=1;}; corrupt_blank();"),
                original.replace("i32 seed=7;","i32 seed=0;")
                    .replace("%%end","unit() corrupt=fn{values[1]=1;}; unit() initialize=fn{corrupt();}; initialize(); %%end"),
                original.replace("values=blank","values=[0,1]"),
                original.replace("lookup(x,1)","lookup(x,2)"),
                original.replace("seed_key[cell]!=seed","seed_key[cell]!=0"),
                original.replace("lookup(x,1)","if(x<x){lookup(x,1)}else{0}"),
            ] {
                fixture.package("",target,"dev","",&changed);
                assert!(!fixture.run(flags).status.success());
            }
            fixture.package("",target,"dev",OPAQUE_CHECK_BUILDER,original);
            assert!(!fixture.run(flags).status.success(),"unknown artifact entries are not the source closure");
        }
    }
}

#[test]
fn a_closed_affine_cell_pair_keeps_every_typed_writer_under_the_required_bound() {
    let original=r#"%%start
        i32[3] done=[0,0,0];
        i32[3] progress=[0,0,0];
        f32(f32) shade=fn(x){x+1.0};
        unit(u64) reset=fn(lane){
            if (lane<3) {done[lane]=0; progress[lane]=0;};
        };
        unit(u64,f32) advance=fn(lane,x){
            if (lane<3) {
                i32 old=progress[lane];
                if (old<9 && shade(x)>=0.0) {progress[lane]=old+1;};
            };
        };
        unit(u64,f32) step=fn(lane,x){
            if (lane<3) {
                i32 old=progress[lane];
                if (old<9 && shade(x)>0.0) {
                    done[lane]=done[lane]+1;
                    progress[lane]=old+1;
                    core.require(done[lane]>0 && done[lane]<=progress[lane] && progress[lane]<=9,
                        {.stdout="";.stderr="integer state ordering";.code=87;.files=[];});
                };
            };
        };
    %%end"#;
    for target in ["native","wasm-wasip1"] {
        let fixture=Fixture::new();
        for flags in [&["--declared-package"][..],&["--declared-package","--all-errors"][..]] {
            fixture.package("",target,"dev","",original);
            assert_terminal(&fixture.run(flags),0,b"",b"");
            for changed in [
                original.replace("done[lane]+1","done[lane]+2"),
                original.replace("old<9 &&","old<10 &&"),
                original.replace("i32 old=progress[lane];","i32 old=progress[lane]; reset(lane);"),
                original.replace("progress[lane]<=9","progress[lane]<=8"),
                original.replace("done=[0,0,0]","done=[0,0,1]"),
            ] {
                fixture.package("",target,"dev","",&changed);
                assert!(!fixture.run(flags).status.success(),"false or unproved state: {changed}");
            }
            fixture.package("",target,"dev",OPAQUE_CHECK_BUILDER,original);
            assert!(!fixture.run(flags).status.success(),"opaque artifact is not a guarded source invariant");
        }
    }
}

#[test]
fn typed_comparison_guards_close_beyond_the_old_enumeration_boundary() {
    let source=|end,condition,offset|format!(r#"%%start
        unit(u8,u8) verify=fn(x,y) {{
            if (x<{end} && y<{end}) {{
                if ({condition}) {{
                    u8 successor=x+{offset};
                    core.require(successor<=y,{{.stdout="";.stderr="successor must stay below y";.code=83;.files=[];}});
                }} else {{
                    core.require(y<=x,{{.stdout="";.stderr="opposite guard";.code=84;.files=[];}});
                }};
            }};
        }};
    %%end"#);
    for target in ["native","wasm-wasip1"] {
        let fixture=Fixture::new();
        for flags in [&["--declared-package"][..],&["--declared-package","--all-errors"][..]] {
            for end in [16,17,127] {
                fixture.package("",target,"dev","",&source(end,"x<y",1));
                assert_terminal(&fixture.run(flags),0,b"",b"");
            }
            for (condition,offset) in [("x<y",2),("x<=y",1),("x<y || x==y",1)] {
                fixture.package("",target,"dev","",&source(127,condition,offset));
                assert!(!fixture.run(flags).status.success(),"a false candidate must not become a proof");
            }
        }
    }
}

#[test]
fn correlated_machine_arithmetic_is_not_limited_to_sixty_four_values() {
    let source=|end,expression,claim|format!(r#"%%start
        unit(u8) verify=fn(x) {{
            if (x<{end}) {{
                u8 value={expression};
                core.require({claim},{{.stdout="";.stderr="correlated machine arithmetic";.code=86;.files=[];}});
            }};
        }};
    %%end"#);
    for target in ["native","wasm-wasip1"] {
        let fixture=Fixture::new();
        for flags in [&["--declared-package"][..],&["--declared-package","--all-errors"][..]] {
            for end in [64,65,80] {
                for (expression,claim) in [("x*3","value>=x"),("x/2","value<=x"),("x%3","value<=x")] {
                    fixture.package("",target,"dev","",&source(end,expression,claim));
                    assert_terminal(&fixture.run(flags),0,b"",b"");
                }
            }
            for (end,expression,claim) in [(100,"x*3","value>=x"),(80,"x/2","value>=x"),(80,"x%3","value<x")] {
                fixture.package("",target,"dev","",&source(end,expression,claim));
                assert!(!fixture.run(flags).status.success(),"a near miss must not become an arithmetic proof");
            }
        }
    }
}

#[test]
fn whole_package_unit_launches_preserve_the_adversarial_second_caller() {
    let make = |depth, first, second: Option<u8>, conditional| {
        let mut text = String::from("%%start\nunit(u8) leaf=fn(x){ core.require(x==1,{.stdout=\"\";.stderr=\"wrong real launch\";.code=82;.files=[];}); };\n");
        let mut child = "leaf".to_owned();
        for i in 0..depth {
            let next = format!("step_{i}");
            text.push_str(&format!("unit(u8) {next}=fn(x){{{child}(x);}};\n"));
            child = next;
        }
        if conditional {
            text.push_str(&format!("unit() launch=fn{{if(false){{{child}({first});}};}};\n"));
        } else {
            text.push_str(&format!("unit() launch=fn{{{child}({first});}};\n"));
        }
        if let Some(second) = second {
            text.push_str(&format!("unit() other=fn{{{child}({second});}};\n"));
        }
        text.push_str("%%end");
        text
    };
    for target in ["native", "wasm-wasip1"] {
        let fixture = Fixture::new();
        for flags in [&["--declared-package"][..], &["--declared-package", "--all-errors"][..]] {
            for depth in [2, 65, 90] {
                for second in [None, Some(1)] {
                    fixture.package("", target, "dev", "", &make(depth, 1, second, false));
                    assert_terminal(&fixture.run(flags), 0, b"", b"");
                }
                fixture.package("", target, "dev", "", &make(depth, 1, Some(2), false));
                assert_terminal(&fixture.run(flags), 82, b"", b"wrong real launch");
            }
            let with_local=make(2,1,None,false).replace("step_1(1);","u8 p=1;step_1(p);");
            fixture.package("",target,"dev","",&with_local);
            assert_terminal(&fixture.run(flags),0,b"",b"");
            let wrong=make(2,1,Some(2),false).replace("step_1(1);","u8 p=1;step_1(p);")
                .replace("step_1(2);","u8 p=2;step_1(p);");
            fixture.package("",target,"dev","",&wrong);
            assert_terminal(&fixture.run(flags),82,b"",b"wrong real launch");
            let assigned=with_local.replace("step_1(p);","p=2;step_1(p);");
            fixture.package("",target,"dev","",&assigned);
            assert!(!fixture.run(flags).status.success(),"a mutable prefix cannot certify a narrowed launch");
            let guarded=make(2,1,None,false).replace("step_1(1);","if(true){u8 p=1;step_1(p);};");
            fixture.package("",target,"dev","",&guarded);
            assert_terminal(&fixture.run(flags),0,b"",b"");
            let literal_guard=make(2,1,None,false).replace("step_1(1);","u8 p=1;u8 q=3;if(p==1 && q>2){step_1(p);};");
            fixture.package("",target,"dev","",&literal_guard);
            assert_terminal(&fixture.run(flags),0,b"",b"");
            let arithmetic=make(2,1,None,false).replace("step_1(1);","u8 x=3;u8 y=x;u8 p=y*3;if(p==9){step_1(1);};");
            fixture.package("",target,"dev","",&arithmetic);
            assert_terminal(&fixture.run(flags),0,b"",b"");
            let wrong_arithmetic=make(2,1,Some(2),false).replace("step_1(2);","u8 x=2;u8 y=x;u8 p=y+1;if(p==3){step_1(x);};");
            fixture.package("",target,"dev","",&wrong_arithmetic);
            assert_terminal(&fixture.run(flags),82,b"",b"wrong real launch");
            let false_guard=literal_guard.replace("q>2","q>3");
            fixture.package("",target,"dev","",&false_guard);
            assert!(!fixture.run(flags).status.success(),"the false known branch cannot supply an ingress");
            let wrong_known_arm=make(2,1,Some(2),false).replace("step_1(2);","u8 p=2;if(p==2){step_1(p);};");
            fixture.package("",target,"dev","",&wrong_known_arm);
            assert_terminal(&fixture.run(flags),82,b"",b"wrong real launch");
            let wrong_arm=make(2,1,Some(2),false).replace("step_1(2);","if(true){u8 p=2;step_1(p);};");
            fixture.package("",target,"dev","",&wrong_arm);
            assert_terminal(&fixture.run(flags),82,b"",b"wrong real launch");
            fixture.package("", target, "dev", "", &make(2, 1, None, true));
            assert!(!fixture.run(flags).status.success(), "conditional-only use must not certify unused leaf");
            fixture.package("", target, "dev", OPAQUE_CHECK_BUILDER, &make(2, 1, None, false));
            assert!(!fixture.run(flags).status.success(), "opaque extra entrances remain unproved");
            let direct = make(2, 1, None, false);
            let escaped = direct.strip_suffix("%%end").unwrap().to_owned()
                + "unit((unit(u8)),u8) dispatch=fn(cb,value){cb(value);}; unit() escape=fn{dispatch(step_1,2);}; %%end";
            fixture.package("", target, "dev", "", &escaped);
            assert!(!fixture.run(flags).status.success(), "the incorrect callback origin must not disappear");
        }
        let independent = Fixture::new();
        independent.package("", target, "dev", "", r#"%%start
            unit(u8) alpha=fn(x){core.require(x==1,{.stdout="before";.stderr="[before]";.code=0;.files=[];});};
            unit(u8) beta=fn(x){core.require(x==1,{.stdout="after";.stderr="[after]";.code=83;.files=[];});};
            unit() zz_first=fn{alpha(2);};
            unit() aa_second=fn{beta(2);};
            %%end"#);
        assert_terminal(&independent.run(&["--declared-package"]), 0, b"before", b"[before]");
        assert_terminal(&independent.run(&["--declared-package", "--all-errors"]),
            83, b"beforeafter", b"[before][after]");
    }
}

#[test]
fn whole_package_proves_a_requirement_from_the_full_typed_input_range() {
    let full=r#"%%start
        unit(u128) verify=fn(x) {
            u128 q=x/3; u128 r=x%3; u128 m=q*3; u128 v=m+r;
            core.require(v==x && r<3,{.stdout="";.stderr="full type reconstruction";.code=87;.files=[];});
        };
    %%end"#;
    for layout in ["native","wasm-wasip1"] {
        let project=Fixture::new();
        for flags in [&["--declared-package"][..],&["--declared-package","--all-errors"][..]] {
            project.package("",layout,"dev","",full);
            assert_terminal(&project.run(flags),0,b"",b"");
            project.package("",layout,"dev","",&full.replace("r<3","r<2"));
            assert!(!project.run(flags).status.success(),"a real x=2 must not prove the stronger claim");
        }
    }
}

#[test]
fn whole_package_proves_broad_guarded_quadratics_without_sampling() {
    let source=|ty, guard, init, claim| format!(r#"%%start
        unit({ty}) verify=fn(x) {{
            if ({guard}) {{
                {init}
                core.require({claim},{{.stdout="";.stderr="guarded quadratic";.code=87;.files=[];}});
            }};
        }};
    %%end"#);
    let positive=[
        ("u32","x<=65535","u32 v=x*x;","v>=x"),
        ("u32","x<=100000","u32 a=x*17;u32 b=x*13;","a>=b"),
        ("i32","x>=-80 && x<=80","i32 v=x*x;i32 a=x-5;","v>=a"),
        ("u128","x<=1000000000000000000","u128 v=x*x;","v>=x"),
        ("u8","x<64","u8 a=x*4;u8 v=a-x;","v>=x"),
    ];
    for target in ["native","wasm-wasip1"] {
        let fixture=Fixture::new();
        for flags in [&["--declared-package"][..], &["--declared-package","--all-errors"][..]] {
            for (ty,guard,init,claim) in positive {
                fixture.package("",target,"dev","",&source(ty,guard,init,claim));
                assert_terminal(&fixture.run(flags),0,b"",b"");
            }
            for (ty,guard,init,claim) in [
                ("u32","x<=65536","u32 v=x*x;","v>=x"),
                ("i32","x>=-80 && x<=80","i32 v=x*x;","v>x"),
            ] {
                fixture.package("",target,"dev","",&source(ty,guard,init,claim));
                assert!(!fixture.run(flags).status.success(),"a genuine near miss must not become a proof, {target} {flags:?}: {guard}, {claim}");
            }
        }
    }
}


#[test]
fn closed_pairs_allow_disjoint_original_startup_writes() {
    let original=r#"%%start
            i32[3] credits=[0,0,0];
            i32[3] progress=[0,0,0];
            f32(f32) adjust=fn(input){input+1.0};
            unit(u64) clear=fn(cell){
                if (cell<3) {credits[cell]=0; progress[cell]=0;};
            };
            unit(u64,f32) advance=fn(cell,input){
                if (cell<3) {
                    i32 prior=progress[cell];
                    if (prior<9 && adjust(input)>=0.0) {progress[cell]=prior+1;};
                };
            };
            unit(u64,f32) reward=fn(cell,input){
                if (cell<3) {
                    i32 prior=progress[cell];
                    if (prior<9 && adjust(input)>0.0) {
                        credits[cell]=credits[cell]+1;
                        progress[cell]=prior+1;
                        core.require(credits[cell]>0 && credits[cell]<=progress[cell] && progress[cell]<=9,
                            {.stdout="";.stderr="typed paired state";.code=73;.files=[];});
                    };
                };
            };
        %%end"#;
    for target in ["native","wasm-wasip1"] {
        let fixture=Fixture::new();
        for flags in [&["--declared-package"][..], &["--declared-package","--all-errors"][..]] {
            fixture.package("",target,"dev","",original);
            assert_terminal(&fixture.run(flags),0,b"",b"");
            let disjoint=original.replace("%%end","i32 scratch=0; unit() change=fn{scratch=9;}; unit() initialize=fn{change();}; initialize(); %%end");
            fixture.package("",target,"dev","",&disjoint);
            assert_terminal(&fixture.run(flags),0,b"",b"");
            let bad=original.replace("%%end","unit() change=fn{credits[1]=1;}; unit() initialize=fn{change();}; initialize(); %%end");
            fixture.package("",target,"dev","",&bad);
            assert!(!fixture.run(flags).status.success(),"startup writes to the selected pair are not disjoint");
            fixture.package("",target,"dev",OPAQUE_CHECK_BUILDER,&disjoint);
            assert!(!fixture.run(flags).status.success(),"source noninterference is not opaque artifact authority");
        }
    }
}

#[test]
fn whole_package_keeps_division_and_remainder_correlated() {
    let source=|ty,guard,d,scale,claim|format!(r#"%%start
        unit({ty}) verify=fn(x) {{
            if({guard}) {{
                {ty} q=x/{d}; {ty} r=x%{d}; {ty} v=q*{scale}+r;
                core.require({claim},{{.stdout="";.stderr="signed radix relation";.code=89;.files=[];}});
            }};
        }};
    %%end"#);
    for target in ["native","wasm-wasip1"] {
        let fixture=Fixture::new();
        for flags in [&["--declared-package"][..], &["--declared-package","--all-errors"][..]] {
            for (ty,guard,d,scale,claim) in [
                ("u128","x<=1000000000000000000","3","3","v==x && r<3"),
                ("i32","x>=-800 && x<=800","3","3","v==x"),
                ("i32","x>=-800 && x<=800","-3","-3","v==x"),
            ] {
                fixture.package("",target,"dev","",&source(ty,guard,d,scale,claim));
                assert_terminal(&fixture.run(flags),0,b"",b"");
            }
            for (ty,guard,d,scale,claim) in [
                ("u8","x<=80","3","4","v==x"),
                ("i32","x<=0","-1","-1","v==x"),
                ("i32","x>=-800 && x<=800","3","3","v==x && r>=0"),
            ] {
                fixture.package("",target,"dev","",&source(ty,guard,d,scale,claim));
                assert!(!fixture.run(flags).status.success(),"unproved exact correlation {target}: {guard}, {d}, {claim}");
            }
        }
    }
}

#[test]
fn declared_package_checked_snapshot_reads_group_the_same_real_refutations() {
    let root = |name: &str, predicate: &str, stderr: &str, code: u8| format!(r#"
        unit(u64) {name} = fn(index) {{
            i8[2] pair = [3,9];
            if (index < 2) {{
                i8 selected = pair[index];
                core.require({predicate}, {{.stdout="";.stderr="{stderr}";.code={code};.files=[];}});
            }};
        }};
    "#);
    for layout in ["native", "wasm-wasip1"] {
        let fixture = Fixture::new();
        let safe = root("safe", "selected > 0", "should not appear", 66);
        fixture.package("", layout, "dev", "", &format!("%%start {safe} %%end"));
        for flags in [vec!["--declared-package"], vec!["--declared-package", "--all-errors"]] {
            assert_terminal(&fixture.run(&flags), 0, b"", b"");
        }
        // Both reads remain guarded. The negative is a deliberately incorrect
        // value assertion, never a failed access, and neither function is run.
        let first = root("first", "selected == 3", "first value", 67);
        let second = root("second", "selected == 9", "second value", 68);
        fixture.package("", layout, "dev", "", &format!("%%start {safe} {first} {second} %%end"));
        assert_terminal(&fixture.run(&["--declared-package"]), 67, b"", b"first value");
        assert_terminal(&fixture.run(&["--declared-package", "--all-errors"]), 67, b"", b"first valuesecond value");
        assert_terminal(&fixture.run(&["--declared-package", "--max-errors", "2"]), 67, b"", b"first valuesecond value");
        assert_terminal(&fixture.run(&["--main-flow-only"]), 0, b"", b"");
    }
}
#[test]
fn qualified_float_input_crosses_a_real_nested_call_before_its_caller_resumes() {
    // Two calls fail at the same source site. Repeated stream output is allowed;
    // repeated file destinations are separately checked below (no partial publication).
    let inner = r#"core.require(input==1.0, { .stdout = "inner"; .stderr = "[inner]"; .code = 75; .files = []; });"#;
    let tail=require("tail",76,"tail.txt");
    let end=require("end",77,"end.txt");
    for output in ["native","wasm-wasip1"] {
        for ty in ["f32","f64"] {
            let project=Fixture::new();
            let source=format!(r#"%%start
                service=namespace dep "service.w";
                service.outer(2.0);
                {end}
            %%end"#);
            project.package("",output,"dev","[dependencies.dep]\npath=\"dep\"",&source);
            project.package("dep",output,"dev","","%%start %%end");
            fs::write(project.0.join("dep/src/service.w"),format!(
                "%%start unit({ty}) inner=fn(input){{ {inner} }}; unit({ty}) outer=fn(value){{ inner(1.0); inner(value); inner(value); {tail} }}; %%end"
            )).unwrap();
            for scope in ["--main-flow-only","--declared-package"] {
                for (budget,out,err) in [
                    ("--max-errors=1","inner","[inner]"),
                    ("--max-errors=2","innerinner","[inner][inner]"),
                    ("--all-errors","innerinnertailend","[inner][inner][tail][end]"),
                ] {
                    let result=project.run(&[scope,budget]);
                    assert_terminal(&result,75,out.as_bytes(),err.as_bytes());
                    assert_eq!(project.output().join("tail.txt").exists(),budget=="--all-errors");
                    assert_eq!(project.output().join("end.txt").exists(),budget=="--all-errors");
                    if budget == "--all-errors" {
                        project.clear();
                    } else {
                        assert!(!project.output().exists(), "stream-only diagnostics must not publish files");
                    }
                }
            }
            let service_path = project.0.join("dep/src/service.w");
            let with_file = require("inner",75,"inner.txt").replacen("false","input==1.0",1);
            let with_conflict = fs::read_to_string(&service_path).unwrap().replace(inner,&with_file);
            fs::write(&service_path,with_conflict).unwrap();
            for scope in ["--main-flow-only","--declared-package"] {
                let one = project.run(&[scope,"--max-errors=1"]);
                assert_terminal(&one,75,b"inner",b"[inner]");
                assert_eq!(fs::read(project.output().join("inner.txt")).unwrap(),b"inner");
                project.clear();
                let two = project.run(&[scope,"--max-errors=2"]);
                assert_terminal(&two,2,b"",b"wosy: check: result requires unsupported output; no result published\n");
                assert!(!project.output().exists());
            }
        }
    }
}

#[test]
fn observed_float_call_preserves_a_zero_argument_child_and_its_caller_continuation() {
    let leaf = require("leaf", 73, "leaf.txt");
    let outer = require("outer", 74, "outer.txt").replacen("false", "x == 1.0", 1);
    for output in ["native", "wasm-wasip1"] {
        for ty in ["f32", "f64"] {
            let project = Fixture::new();
            project.package("", output, "dev", "[dependencies.dep]\npath=\"dep\"",
                "%%start service=namespace dep \"service.w\"; service.outer(2.0); %%end");
            project.package("dep", output, "dev", "", "%%start %%end");
            fs::write(project.0.join("dep/src/service.w"), format!(
                "%%start unit() leaf=fn(){{ {leaf} }}; unit({ty}) outer=fn(x){{ leaf(); {outer} }}; %%end"
            )).unwrap();
            for scope in ["--main-flow-only", "--declared-package"] {
                for (budget, out, err) in [
                    ("--max-errors=1", "leaf", "[leaf]"),
                    ("--all-errors", "leafouter", "[leaf][outer]"),
                ] {
                    let result = project.run(&[scope, budget]);
                    assert_terminal(&result, 73, out.as_bytes(), err.as_bytes());
                    assert_eq!(fs::read(project.output().join("leaf.txt")).unwrap(), b"leaf");
                    assert_eq!(project.output().join("outer.txt").exists(), budget == "--all-errors");
                    project.clear();
                }
            }
        }
    }
}

#[test]
fn observed_float_call_binds_an_authenticated_boolean_child_argument() {
    for target in ["native", "wasm-wasip1"] {
        for width in ["f32", "f64"] {
            let project = Fixture::new();
            project.package("", target, "dev", "[dependencies.dep]\npath=\"dep\"",
                "%%start service=namespace dep \"service.w\"; service.outer(2.0); %%end");
            project.package("dep", target, "dev", "", "%%start %%end");
            fs::write(project.0.join("dep/src/service.w"), format!(
                r#"%%start unit(bool) leaf=fn(ok){{ core.require(ok, {{.stdout="leaf";.stderr="";.code=73;.files=[];}}); }};
                 unit({width}) outer=fn(x){{ leaf(true); leaf(false); core.require(x==1.0, {{.stdout="outer";.stderr="";.code=74;.files=[];}}); }}; %%end"#
            )).unwrap();
            for scope in ["--main-flow-only", "--declared-package"] {
                assert_terminal(&project.run(&[scope,"--max-errors=1"]),73,b"leaf",b"");
                assert_terminal(&project.run(&[scope,"--all-errors"]),73,b"leafouter",b"");
            }
        }
    }
}

#[test]
fn observed_float_startup_binds_mixed_arguments_from_initialized_packages() {
    for target in ["native", "wasm-wasip1"] {
        for width in ["f32", "f64"] {
            let project = Fixture::new();
            project.package("", target, "dev", "[dependencies.dep]\npath=\"dep\"", &format!(
                r#"%%start service=namespace dep "service.w"; values=namespace dep "values.w";
                bool ready=true;
                service.outer(0.25+0.75, ready && values.enabled);
                service.outer(values.sample, !values.enabled);
                %%end"#
            ));
            project.package("dep", target, "dev", "", "%%start %%end");
            fs::write(project.0.join("dep/src/values.w"), format!(
                "%%start bool enabled=true; {width} sample=2.0; %%end"
            )).unwrap();
            fs::write(project.0.join("dep/src/service.w"), format!(
                r#"%%start unit({width}, bool) outer=fn(x,ok){{
                    core.require(ok, {{.stdout="flag";.stderr="";.code=73;.files=[];}});
                    core.require(x==1.0, {{.stdout="value";.stderr="";.code=74;.files=[];}});
                }}; %%end"#
            )).unwrap();
            for scope in ["--main-flow-only", "--declared-package"] {
                assert_terminal(&project.run(&[scope,"--max-errors=1"]),73,b"flag",b"");
                assert_terminal(&project.run(&[scope,"--all-errors"]),73,b"flagvalue",b"");
            }
        }
    }
}

#[test]
fn observed_float_startup_feeds_real_boolean_return_into_nested_call() {
    for target in ["native", "wasm-wasip1"] {
        for width in ["f32", "f64"] {
            let project = Fixture::new();
            project.package("", target, "dev", "[dependencies.dep]\npath=\"dep\"",
                r#"%%start service=namespace dep "service.w"; service.outer(1.0); service.outer(2.0); %%end"#);
            project.package("dep", target, "dev", "", "%%start %%end");
            fs::write(project.0.join("dep/src/service.w"), format!(
                r#"%%start
                   bool({width}) is_one=fn(x){{ x==1.0 }};
                   unit(bool) leaf=fn(ok){{
                       core.require(ok, {{.stdout="leaf";.stderr="";.code=73;.files=[];}});
                   }};
                   unit({width}) outer=fn(x){{
                       leaf(is_one(x));
                       core.require(x==1.0, {{.stdout="outer";.stderr="";.code=74;.files=[];}});
                   }};
                   %%end"#
            )).unwrap();
            for scope in ["--main-flow-only", "--declared-package"] {
                assert_terminal(&project.run(&[scope,"--max-errors=1"]),73,b"leaf",b"");
                assert_terminal(&project.run(&[scope,"--all-errors"]),73,b"leafouter",b"");
            }
        }
    }
}

#[test]
fn observed_float_startup_feeds_real_float_return_into_nested_call() {
    for target in ["native", "wasm-wasip1"] {
        for width in ["f32", "f64"] {
            let project = Fixture::new();
            project.package("", target, "dev", "[dependencies.dep]\npath=\"dep\"",
                r#"%%start service=namespace dep "service.w"; service.outer(1.0); service.outer(2.0); %%end"#);
            project.package("dep", target, "dev", "", "%%start %%end");
            fs::write(project.0.join("dep/src/service.w"), format!(
                r#"%%start
                   {width}({width}) identity=fn(x){{ x }};
                   unit({width}) leaf=fn(value){{
                       core.require(value==1.0, {{.stdout="leaf";.stderr="";.code=73;.files=[];}});
                   }};
                   unit({width}) outer=fn(x){{
                       leaf(identity(x));
                       core.require(x==1.0, {{.stdout="outer";.stderr="";.code=74;.files=[];}});
                   }};
                   %%end"#
            )).unwrap();
            for scope in ["--main-flow-only", "--declared-package"] {
                assert_terminal(&project.run(&[scope,"--max-errors=1"]),73,b"leaf",b"");
                assert_terminal(&project.run(&[scope,"--all-errors"]),73,b"leafouter",b"");
            }
        }
    }
}

#[test]
fn mixed_float_startup_preserves_integer_return_and_boolean_actuals() {
    for target in ["native","wasm-wasip1"] {
        let project = Fixture::new();
        project.package("",target,"dev","[dependencies.dep]\npath=\"dep\"",
            r#"%%start service=namespace dep "service.w"; i32 first=7; service.outer(1.0,first,true); service.outer(2.0,8,false); %%end"#);
        project.package("dep",target,"dev","","%%start %%end");
        fs::write(project.0.join("dep/src/service.w"),r#"%%start
            i32(i32) identity=fn(n){n};
            unit(i32) leaf=fn(n){core.require(n==7,{.stdout="integer";.stderr="";.code=73;.files=[];});};
            unit(f64,i32,bool) outer=fn(x,n,b){
                leaf(identity(n));
                core.require(b,{.stdout="bool";.stderr="";.code=74;.files=[];});
                core.require(x==1.0,{.stdout="float";.stderr="";.code=75;.files=[];});
            };
            %%end"#).unwrap();
        for scope in ["--main-flow-only","--declared-package"] {
            assert_terminal(&project.run(&[scope,"--max-errors=1"]),73,b"integer",b"");
            assert_terminal(&project.run(&[scope,"--all-errors"]),73,b"integerboolfloat",b"");
        }
    }
}

#[test]
fn mixed_float_startup_observes_nested_arithmetic_in_require() {
    for target in ["native","wasm-wasip1"] {
        let project = Fixture::new();
        project.package("",target,"dev","[dependencies.dep]\npath=\"dep\"",
            r#"%%start service=namespace dep "service.w"; service.outer(1.0,7,true); service.outer(2.0,8,false); %%end"#);
        project.package("dep",target,"dev","","%%start %%end");
        fs::write(project.0.join("dep/src/service.w"),r#"%%start
            i32(i32) identity=fn(n){n};
            unit(f64,i32,bool) outer=fn(x,n,b){
                core.require(b && identity(n)+1==8,{.stdout="integer";.stderr="";.code=73;.files=[];});
                core.require(x==1.0,{.stdout="float";.stderr="";.code=75;.files=[];});
            };
            %%end"#).unwrap();
        for scope in ["--main-flow-only","--declared-package"] {
            assert_terminal(&project.run(&[scope,"--max-errors=1"]),73,b"integer",b"");
            assert_terminal(&project.run(&[scope,"--all-errors"]),73,b"integerfloat",b"");
        }
    }
}

#[test]
fn mixed_float_startup_preserves_all_integer_widths_in_requirement_calls() {
    for target in ["native","wasm-wasip1"] {
        for integer in ["i8","i16","i32","i64","i128","u8","u16","u32","u64","u128"] {
            let project = Fixture::new();
            project.package("",target,"dev","[dependencies.dep]\npath=\"dep\"",
                r#"%%start service=namespace dep "service.w"; service.outer(1.0,7,true); service.outer(2.0,8,false); %%end"#);
            project.package("dep",target,"dev","","%%start %%end");
            fs::write(project.0.join("dep/src/service.w"),r#"%%start
                INTEGER(INTEGER) identity=fn(n){n};
                unit(f64,INTEGER,bool) outer=fn(x,n,b){
                    core.require(b && identity(n)==n,{.stdout="integer";.stderr="";.code=73;.files=[];});
                    core.require(x==1.0,{.stdout="float";.stderr="";.code=75;.files=[];});
                };
                %%end"#.replace("INTEGER", integer)).unwrap();
            for scope in ["--main-flow-only","--declared-package"] {
                assert_terminal(&project.run(&[scope,"--max-errors=1"]),73,b"integer",b"");
                assert_terminal(&project.run(&[scope,"--all-errors"]),73,b"integerfloat",b"");
            }
        }
    }
}

#[test]
fn mixed_float_startup_observes_signed_negation_in_requirement_calls() {
    for target in ["native","wasm-wasip1"] {
        for integer in ["i8","i16","i32","i64","i128"] {
            let project = Fixture::new();
            project.package("",target,"dev","[dependencies.dep]\npath=\"dep\"",
                r#"%%start service=namespace dep "service.w"; service.outer(1.0,7,-7,true); service.outer(2.0,8,-8,false); %%end"#);
            project.package("dep",target,"dev","","%%start %%end");
            fs::write(project.0.join("dep/src/service.w"),r#"%%start
                INTEGER(INTEGER) identity=fn(n){n};
                unit(f64,INTEGER,INTEGER,bool) outer=fn(x,n,expected,b){
                    core.require(b && identity(-n)==expected,{.stdout="integer";.stderr="";.code=73;.files=[];});
                    core.require(x==1.0,{.stdout="float";.stderr="";.code=75;.files=[];});
                };
                %%end"#.replace("INTEGER", integer)).unwrap();
            for scope in ["--main-flow-only","--declared-package"] {
                assert_terminal(&project.run(&[scope,"--max-errors=1"]),73,b"integer",b"");
                assert_terminal(&project.run(&[scope,"--all-errors"]),73,b"integerfloat",b"");
            }
        }
    }
}

#[test]
fn mixed_float_startup_uses_real_boolean_helper_inside_short_circuit() {
    for target in ["native","wasm-wasip1"] {
        for integer in ["i8","i16","i32","i64","i128"] {
            let project = Fixture::new();
            project.package("",target,"dev","[dependencies.dep]\npath=\"dep\"",
                r#"%%start service=namespace dep "service.w"; service.outer(1.0,7,-7,true); service.outer(2.0,8,-8,false); service.outer(1.0,9,-8,true); %%end"#);
            project.package("dep",target,"dev","","%%start %%end");
            fs::write(project.0.join("dep/src/service.w"),r#"%%start
                bool(INTEGER,INTEGER) matches_expected=fn(n,expected){n==expected};
                unit(f64,INTEGER,INTEGER,bool) outer=fn(x,n,expected,b){
                    core.require(b && matches_expected(-n,expected),{.stdout="integer";.stderr="";.code=73;.files=[];});
                    core.require(x==1.0,{.stdout="float";.stderr="";.code=75;.files=[];});
                };
                %%end"#.replace("INTEGER", integer)).unwrap();
            for scope in ["--main-flow-only","--declared-package"] {
                assert_terminal(&project.run(&[scope,"--max-errors=1"]),73,b"integer",b"");
                assert_terminal(&project.run(&[scope,"--all-errors"]),73,b"integerfloatinteger",b"");
            }
        }
    }
}

#[test]
fn mixed_float_startup_preserves_boolean_argument_of_disjunction_helper() {
    for target in ["native","wasm-wasip1"] {
        for integer in ["i8","i16","i32","i64","i128"] {
            let project = Fixture::new();
            project.package("",target,"dev","[dependencies.dep]\npath=\"dep\"",
                r#"%%start service=namespace dep "service.w"; service.outer(1.0,7,-7,true); service.outer(2.0,8,-8,false); service.outer(1.0,9,-8,true); %%end"#);
            project.package("dep",target,"dev","","%%start %%end");
            fs::write(project.0.join("dep/src/service.w"),r#"%%start
                bool(bool,INTEGER,INTEGER) matches_expected=fn(enabled,n,expected){enabled && n==expected};
                unit(f64,INTEGER,INTEGER,bool) outer=fn(x,n,expected,b){
                    core.require(b || matches_expected(b,-n,expected),{.stdout="integer";.stderr="";.code=73;.files=[];});
                    core.require(x==1.0,{.stdout="float";.stderr="";.code=75;.files=[];});
                };
                %%end"#.replace("INTEGER", integer)).unwrap();
            for scope in ["--main-flow-only","--declared-package"] {
                assert_terminal(&project.run(&[scope,"--max-errors=1"]),73,b"integer",b"");
                assert_terminal(&project.run(&[scope,"--all-errors"]),73,b"integerfloat",b"");
            }
        }
    }
}

#[test]
fn mixed_float_startup_preserves_float_argument_of_disjunction_helper() {
    for target in ["native","wasm-wasip1"] {
        for integer in ["i8","i16","i32","i64","i128"] {
            let project = Fixture::new();
            project.package("",target,"dev","[dependencies.dep]\npath=\"dep\"",
                r#"%%start service=namespace dep "service.w"; service.outer(1.0,7,-7,true); service.outer(2.0,8,-8,false); service.outer(1.0,8,-8,false); %%end"#);
            project.package("dep",target,"dev","","%%start %%end");
            fs::write(project.0.join("dep/src/service.w"),r#"%%start
                bool(f64,INTEGER,INTEGER) matches_expected=fn(amount,n,expected){amount==1.0 && n==expected};
                unit(f64,INTEGER,INTEGER,bool) outer=fn(x,n,expected,b){
                    core.require(b || matches_expected(x,-n,expected),{.stdout="integer";.stderr="";.code=73;.files=[];});
                    core.require(x==1.0,{.stdout="float";.stderr="";.code=75;.files=[];});
                };
                %%end"#.replace("INTEGER", integer)).unwrap();
            for scope in ["--main-flow-only","--declared-package"] {
                assert_terminal(&project.run(&[scope,"--max-errors=1"]),73,b"integer",b"");
                assert_terminal(&project.run(&[scope,"--all-errors"]),73,b"integerfloat",b"");
            }
        }
    }
}

#[test]
fn mixed_float_startup_preserves_float_result_of_disjunction_helper() {
    for target in ["native","wasm-wasip1"] {
        for real in ["f32","f64"] {
            let project = Fixture::new();
            project.package("",target,"dev","[dependencies.dep]\npath=\"dep\"",
                r#"%%start service=namespace dep "service.w"; service.outer(1.0,true); service.outer(2.0,false); service.outer(1.0,false); %%end"#);
            project.package("dep",target,"dev","","%%start %%end");
            fs::write(project.0.join("dep/src/service.w"),r#"%%start
                REAL(REAL) measured=fn(amount){-amount};
                unit(REAL,bool) outer=fn(x,b){
                    core.require(b || measured(-x)==1.0,{.stdout="integer";.stderr="";.code=73;.files=[];});
                    core.require(x==1.0,{.stdout="float";.stderr="";.code=75;.files=[];});
                };
                %%end"#.replace("REAL", real)).unwrap();
            for scope in ["--main-flow-only","--declared-package"] {
                assert_terminal(&project.run(&[scope,"--max-errors=1"]),73,b"integer",b"");
                assert_terminal(&project.run(&[scope,"--all-errors"]),73,b"integerfloat",b"");
            }
        }
    }
}

#[test]
fn requirement_selects_value_before_calling_predicate() {
    for target in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        project.package("",target,"dev","[dependencies.dep]\npath=\"dep\"",
            r#"%%start service=namespace dep "service.w"; service.outer(1.0,true); service.outer(2.0,false); %%end"#);
        project.package("dep",target,"dev","","%%start %%end");
        fs::write(project.0.join("dep/src/service.w"),r#"%%start
            bool(f64) positive=fn(v){v>0.0};
            unit(f64,bool) outer=fn(x,b){
                core.require(positive(if (b) { x } else { -x }),{.stdout="selected";.stderr="";.code=73;.files=[];});
            };
            %%end"#).unwrap();
        for scope in ["--main-flow-only", "--declared-package"] {
            assert_terminal(&project.run(&[scope,"--all-errors"]),73,b"selected",b"");
        }
    }
}

#[test]
fn requirement_tracks_local_values_in_selected_branch() {
    for target in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        project.package("",target,"dev","[dependencies.dep]\npath=\"dep\"",
            r#"%%start service=namespace dep "service.w"; service.outer(1.0,true); service.outer(2.0,false); %%end"#);
        project.package("dep",target,"dev","","%%start %%end");
        fs::write(project.0.join("dep/src/service.w"),r#"%%start
            bool(f64) positive=fn(v){v>0.0};
            unit(f64,bool) outer=fn(x,b){
                core.require(positive(if (b) { f64 selected = x; selected } else { f64 selected = -x; selected }),{.stdout="selected";.stderr="";.code=73;.files=[];});
            };
            %%end"#).unwrap();
        for scope in ["--main-flow-only", "--declared-package"] {
            assert_terminal(&project.run(&[scope,"--all-errors"]),73,b"selected",b"");
        }
    }
}

#[test]
fn startup_passes_the_actual_selected_float() {
    for target in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        project.package("",target,"dev","[dependencies.dep]\npath=\"dep\"",
            r#"%%start service=namespace dep "service.w"; service.outer(if (true) { 1.0 } else { -1.0 }); service.outer(if (false) { 2.0 } else { -2.0 }); %%end"#);
        project.package("dep",target,"dev","","%%start %%end");
        fs::write(project.0.join("dep/src/service.w"),r#"%%start
            bool(f64) positive=fn(v){v>0.0};
            unit(f64) outer=fn(x){
                core.require(positive(x),{.stdout="selected";.stderr="";.code=73;.files=[];});
            };
            %%end"#).unwrap();
        for scope in ["--main-flow-only", "--declared-package"] {
            assert_terminal(&project.run(&[scope,"--all-errors"]),73,b"selected",b"");
        }
    }
}

#[test]
fn startup_float_branch_compares_actual_float_state() {
    for target in ["native", "wasm-wasip1"] {
        for (width, status, diagnostic) in [("f32", 73, b"rounded".as_slice()), ("f64", 74, b"distinct".as_slice())] {
            let project = Fixture::new();
            project.package("", target, "dev", "[dependencies.dep]\npath=\"dep\"",
                &format!(r#"%%start
                    service=namespace dep "service.w";
                    {width} heading=1.00000001;
                    service.outer(if (heading>1.0) {{ 2.0 }} else {{ -2.0 }});
                    %%end"#));
            project.package("dep", target, "dev", "", "%%start %%end");
            fs::write(project.0.join("dep/src/service.w"), r#"%%start
                unit(f64) outer=fn(x){
                    core.require(x>0.0,{.stdout="rounded";.stderr="";.code=73;.files=[];});
                    core.require(x<0.0,{.stdout="distinct";.stderr="";.code=74;.files=[];});
                };
                %%end"#).unwrap();
            for scope in ["--main-flow-only", "--declared-package"] {
                for cap in ["--max-errors=1", "--all-errors"] {
                    assert_terminal(&project.run(&[scope, cap]), status, diagnostic, b"");
                }
            }
        }
    }
}

#[test]
fn startup_preserves_lexical_branch_values_in_a_qualified_argument() {
    for target in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        project.package("", target, "dev", "[dependencies.dep]\npath=\"dep\"",
            r#"%%start
                service=namespace dep "service.w";
                f64 x=2.0;
                service.outer(if (true) { f64 q=x; f64 result=q+q; result } else { f64 q=-x; q });
                service.outer(if (false) { f64 q=x; q } else { f64 q=-x; f64 result=q+q; result });
                %%end"#);
        project.package("dep", target, "dev", "", "%%start %%end");
        fs::write(project.0.join("dep/src/service.w"), r#"%%start
            unit(f64) outer=fn(x){
                core.require(x>0.0,{.stdout="selected negative";.stderr="";.code=73;.files=[];});
            };
            %%end"#).unwrap();
        for scope in ["--main-flow-only", "--declared-package"] {
            assert_terminal(&project.run(&[scope, "--all-errors"]), 73, b"selected negative", b"");
        }
    }
}

#[test]
fn startup_nested_float_guard_uses_the_enclosing_selected_binding() {
    for target in ["native", "wasm-wasip1"] {
        for (seed,code,diagnostic) in [("2.0",74,b"positive".as_slice()),("-2.0",73,b"negative".as_slice())] {
            let project=Fixture::new();
            project.package("",target,"dev","[dependencies.dep]\npath=\"dep\"",
                &format!(r#"%%start
                    service=namespace dep "service.w";
                    f64 seed={seed};
                    service.outer(if (true) {{
                        f64 outer=seed;
                        if (outer>0.0 && outer<3.0) {{ outer+1.0 }} else {{ outer-1.0 }}
                    }} else {{ 0.0 }});
                    %%end"#));
            project.package("dep",target,"dev","","%%start %%end");
            fs::write(project.0.join("dep/src/service.w"),r#"%%start
                unit(f64) outer=fn(x){
                    core.require(x>0.0,{.stdout="negative";.stderr="";.code=73;.files=[];});
                    core.require(x<0.0,{.stdout="positive";.stderr="";.code=74;.files=[];});
                };
                %%end"#).unwrap();
            for scope in ["--main-flow-only","--declared-package"] {
                assert_terminal(&project.run(&[scope,"--all-errors"]),code,diagnostic,b"");
            }
        }
    }
}

#[test]
fn startup_assignment_replaces_only_the_selected_lexical_binding() {
    for target in ["native", "wasm-wasip1"] {
        for (seed, code, diagnostic) in [("2.0", 74, b"positive".as_slice()), ("-2.0", 73, b"negative".as_slice())] {
            let project = Fixture::new();
            project.package("", target, "dev", "[dependencies.dep]\npath=\"dep\"",
                &format!(r#"%%start
                    service=namespace dep "service.w";
                    f64 seed={seed};
                    service.outer(if (true) {{
                        f64 q=seed;
                        q=-q;
                        if (q<0.0) {{ -q }} else {{ -q-1.0 }}
                    }} else {{ 0.0 }});
                    %%end"#));
            project.package("dep", target, "dev", "", "%%start %%end");
            fs::write(project.0.join("dep/src/service.w"), r#"%%start
                unit(f64) outer=fn(x){
                    core.require(x>0.0,{.stdout="negative";.stderr="";.code=73;.files=[];});
                    core.require(x<0.0,{.stdout="positive";.stderr="";.code=74;.files=[];});
                };
                %%end"#).unwrap();
            for scope in ["--main-flow-only", "--declared-package"] {
                assert_terminal(&project.run(&[scope, "--all-errors"]), code, diagnostic, b"");
            }
        }
    }
}

fn check_startup_selected_lexical_pair(statements: &str) {
    for target in ["native", "wasm-wasip1"] {
        for (seed, code, diagnostic) in [("2.0", 74, b"positive".as_slice()), ("-2.0", 73, b"negative".as_slice())] {
            let project = Fixture::new();
            project.package("", target, "dev", "[dependencies.dep]\npath=\"dep\"",
                &format!(r#"%%start
                    service=namespace dep "service.w";
                    f64 seed={seed};
                    service.outer(if (true) {{
                        {statements}
                        r-q
                    }} else {{ 0.0 }});
                    %%end"#));
            project.package("dep", target, "dev", "", "%%start %%end");
            fs::write(project.0.join("dep/src/service.w"), r#"%%start
                unit(f64) outer=fn(x){
                    core.require(x>0.0,{.stdout="negative";.stderr="";.code=73;.files=[];});
                    core.require(x<0.0,{.stdout="positive";.stderr="";.code=74;.files=[];});
                };
                %%end"#).unwrap();
            for scope in ["--main-flow-only", "--declared-package"] {
                assert_terminal(&project.run(&[scope, "--all-errors"]), code, diagnostic, b"");
            }
        }
    }
}

#[test]
fn startup_parallel_assignment_reads_both_previous_values() {
    check_startup_selected_lexical_pair("f64 q=seed; f64 r=-seed; q,r = r,q;");
}

#[test]
fn startup_independent_binding_results_keep_distinct_lexical_receivers() {
    check_startup_selected_lexical_pair("f64 q,f64 r = -seed,seed;");
}

#[test]
fn startup_boolean_lexical_binding_selects_the_observed_float_arm() {
    check_startup_selected_lexical_pair("bool choose=seed>0.0; f64 q=if (choose) { -2.0 } else { 2.0 }; f64 r=0.0;");
}

#[test]
fn startup_boolean_lexical_swap_preserves_previous_values_and_short_circuits() {
    check_startup_selected_lexical_pair(
        "bool first=seed<0.0; bool second=!(seed<0.0); first,second=second,first; \
         f64 q=if (first && !second) { -2.0 } else { 2.0 }; f64 r=0.0;",
    );
}

#[test]
fn startup_integer_lexical_expression_selects_float_arm() {
    check_startup_selected_lexical_pair(
        "i32 count=2; i32 next=count+1; count,next=next,count; \
         f64 q=if (count>next && seed>0.0) { -2.0 } else { 2.0 }; f64 r=0.0;",
    );
}

#[test]
fn startup_integer_expression_in_condition_selects_float_arm() {
    check_startup_selected_lexical_pair(
        "i32 count=2; i32 next=3; \
         f64 q=if (count+1==next && seed>0.0) { -2.0 } else { 2.0 }; f64 r=0.0;",
    );
}

#[test]
fn startup_nested_arm_retains_typed_updates_to_its_parent_binding() {
    check_startup_selected_lexical_pair(
        "i32 marker=2; \
         f64 q=if (seed>0.0) { marker=5; -2.0 } else { marker=3; 2.0 }; \
         f64 r=if (marker==5) { 0.0 } else { -4.0 };",
    );
}

#[test]
fn startup_integer_comparison_uses_each_qualified_source_identity() {
    for target in ["native", "wasm-wasip1"] {
        let app = r#"%%start
            east=namespace app "east.w";
            west=namespace app "west.w";
            service=namespace app "service.w";
            service.outer(if (EAST_EXPRESSION==west.limit) { -2.0 } else { 2.0 });
        %%end"#;
        let project = Fixture::new();
        project.package("", target, "dev", "", &app.replace("EAST_EXPRESSION", "east.limit"));
        fs::write(project.0.join("src/east.w"), "%%start i32 limit=2; %%end").unwrap();
        fs::write(project.0.join("src/service.w"), r#"%%start
            unit(f64) outer=fn(x){
                core.require(x>0.0,{.stdout="different sources";.stderr="";.code=73;.files=[];});
            };
        %%end"#).unwrap();
        for (expression, matching, other) in [("east.limit", 2, 3), ("east.limit+1", 3, 2)] {
            fs::write(project.0.join("src/main.w"), app.replace("EAST_EXPRESSION", expression)).unwrap();
            for (limit, code, stdout) in [(matching, 73, b"different sources".as_slice()), (other, 0, b"".as_slice())] {
                fs::write(project.0.join("src/west.w"), format!("%%start i32 limit={limit}; %%end")).unwrap();
                for scope in ["--main-flow-only", "--declared-package"] {
                    assert_terminal(&project.run(&[scope, "--all-errors"]), code, stdout, b"");
                }
            }
        }
    }
}

#[test]
fn startup_mixed_float_widths_preserve_each_lexical_rounding_rule() {
    check_startup_selected_lexical_pair(
        "f32 quantized=1.00000001; f64 precise=1.00000001; \
         f64 q=if (quantized==1.0 && precise!=1.0 && seed>0.0) { -2.0 } else { 2.0 }; f64 r=0.0;",
    );
}

#[test]
fn startup_typed_boolean_and_integer_branch_outputs_reach_the_float_caller() {
    check_startup_selected_lexical_pair(
        "bool choice=if (seed>0.0) { true } else { false }; \
         i32 side=if (choice) { 3 } else { 2 }; \
         f64 q=if (side==3) { -2.0 } else { 2.0 }; f64 r=0.0;",
    );
}

#[test]
fn startup_negates_checked_lexical_operands_in_bindings_and_conditions() {
    check_startup_selected_lexical_pair(
        "i32 count=2; i32 next=-count; \
         f64 q=if (-next==count && seed>0.0) { -2.0 } else { 2.0 }; f64 r=0.0;",
    );
}

#[test]
fn startup_equality_preserves_both_typed_boolean_operands_in_order() {
    check_startup_selected_lexical_pair(
        "bool choice=seed>0.0; bool expected=true; \
         bool same=choice==expected; bool opposite=choice!=expected; \
         f64 q=if (same && !opposite) { -2.0 } else { 2.0 }; f64 r=0.0;",
    );
}

#[test]
fn startup_complement_uses_each_authored_integer_width_and_signedness() {
    check_startup_selected_lexical_pair(
        "u8 mask=15; u8 complement=~mask; i8 signed=15; i8 negative=~signed; \
         f64 q=if (complement==240 && negative==~signed && negative==-16 && seed>0.0) { -2.0 } else { 2.0 }; \
         f64 r=0.0;",
    );
}

#[test]
fn startup_qualified_read_only_boolean_call_proves_the_original_return_value() {
    for target in ["native", "wasm-wasip1"] {
        let project=Fixture::new();
        project.package("", target, "dev", "[dependencies.dep]\npath=\"dep\"", r#"%%start
            predicates=namespace dep "predicates.w";
            bool result=predicates.ready();
            core.require(!result,{.stdout="observed result";.stderr="";.code=81;.files=[];});
        %%end"#);
        project.package("dep",target,"dev","","%%start %%end");
        for (result, code, stdout) in [(true,81,b"observed result".as_slice()),(false,0,b"".as_slice())] {
            fs::write(project.0.join("dep/src/predicates.w"),
                format!("%%start bool() ready=fn{{{result}}}; %%end")).unwrap();
            for scope in ["--main-flow-only","--declared-package"] {
                assert_terminal(&project.run(&[scope,"--all-errors"]),code,stdout,b"");
            }
        }
    }
}

#[test]
fn startup_proof_replays_every_checked_call_without_an_arbitrary_count_limit() {
    for target in ["native", "wasm-wasip1"] {
        for count in [1usize, 5, 17] {
            let reached_calls="advance(&!local);".repeat(count);
            let project=Fixture::new();
            for (expected,code,stdout) in [(count-1,0,b"".as_slice()),(count,59,b"wrong epoch".as_slice())] {
                project.package("",target,"dev","",&format!(r#"%%start
                    unit(*!u32) advance=fn(p){{*p=*p +@ 1;}};
                    proof epoch for advance(p) -> () ensures (*p==core.old(*p) +@ 1) {{}}
                    unit() start=fn{{
                        u32 local=4294967295;
                        {reached_calls}
                        core.require(local=={expected},{{.stdout="wrong epoch";.stderr="";.code=59;.files=[];}});
                    }};
                    start();
                %%end"#));
                for scope in ["--main-flow-only","--declared-package"] {
                    assert_terminal(&project.run(&[scope]),code,stdout,b"");
                }
            }
        }
    }
}

#[test]
fn startup_proof_uses_each_distinct_checked_formal_in_written_claim_order() {
    let program = r#"%%start
        unit(*!u8, *!u32, *!i8) adjust = fn(p, q, r) {
            *p = *p +@ 1;
            *r = *r +@ 4;
            *q = *q +@ 2;
        };
        proof changes for adjust(first, second, third) -> ()
            ensures (((*third == core.old(*third) +@ 4) &&
                      (*first == core.old(*first) +@ 1)) &&
                      (*second == core.old(*second) +@ 2)) {}
        unit() start = fn {
            u8 a = 255;
            u32 b = 42;
            i8 c = 127;
            adjust(&!a, &!b, &!c);
            core.require(a == 0, {.stdout="first";.stderr="";.code=57;.files=[];});
            core.require(b == 44, {.stdout="second";.stderr="";.code=58;.files=[];});
            core.require(c == -125, {.stdout="third";.stderr="";.code=59;.files=[];});
        };
        start();
    %%end"#;
    for target in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        project.package("", target, "dev", "", program);
        for scope in ["--main-flow-only", "--declared-package"] {
            assert_terminal(&project.run(&[scope]), 0, b"", b"");
        }
        for (from, to, code, stdout) in [
            ("a == 0", "a == 255", 57, b"first".as_slice()),
            ("b == 44", "b == 42", 58, b"second".as_slice()),
            ("c == -125", "c == 127", 59, b"third".as_slice()),
        ] {
            fs::write(project.0.join("src/main.w"), program.replace(from, to)).unwrap();
            for scope in ["--main-flow-only", "--declared-package"] {
                assert_terminal(&project.run(&[scope]), code, stdout, b"");
            }
        }
    }
}

#[test]
fn actual_completed_sibling_boolean_call_preserves_reached_authored_require() {
    for target in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        for (operator, code, stdout) in [
            ("&&", 0, b"".as_slice()), ("||", 77, b"right".as_slice()),
            ("==", 77, b"right".as_slice()), ("!=", 77, b"right".as_slice()),
        ] {
            let main = format!(r#"%%start
                sibling=namespace app "predicates.w";
                bool picked=false {operator} sibling.right();
            %%end"#);
            project.package("", target, "dev", "", &main);
            fs::write(project.0.join("src/predicates.w"), r#"%%start
                bool() right=fn{
                    core.require(false,{.stdout="right";.stderr="";.code=77;.files=[];});
                    true
                };
            %%end"#).unwrap();
            assert_terminal(&project.run(&["--main-flow-only", "--all-errors"]), code, stdout, b"");
            // Declared-package independently checks the sibling's declared
            // routine even when the main-flow short-circuit never calls it.
            assert_terminal(&project.run(&["--declared-package", "--all-errors"]), 77, b"right", b"");
        }
    }
}

#[test]
fn actual_imported_boolean_call_does_not_lose_or_invent_a_failure_path() {
    for target in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        project.package("dep", target, "dev", "", "%%start %%end");
        fs::write(project.0.join("dep/src/predicates.w"), r#"%%start
            bool() no_input=fn{
                core.require(false,{.stdout="zero args";.stderr="";.code=77;.files=[];});
                false
            };
            bool(bool) with_input=fn(flag){
                core.require(flag,{.stdout="one arg";.stderr="";.code=78;.files=[];});
                flag
            };
        %%end"#).unwrap();
        for (expr, code, stdout) in [
            ("false && predicates.no_input()", 0, b"".as_slice()),
            ("true || predicates.with_input(false)", 0, b"".as_slice()),
            ("false || predicates.no_input()", 77, b"zero args".as_slice()),
            ("false == predicates.with_input(false)", 78, b"one arg".as_slice()),
            ("false || predicates.with_input(true)", 0, b"".as_slice()),
        ] {
            let main = format!(r#"%%start
                predicates=namespace dep "predicates.w";
                bool picked={expr};
            %%end"#);
            project.package("", target, "dev", "[dependencies.dep]\npath=\"dep\"", &main);
            for scope in ["--main-flow-only", "--declared-package"] {
                assert_terminal(&project.run(&[scope, "--all-errors"]), code, stdout, b"");
            }
        }
    }
}

#[test]
fn startup_keeps_the_exact_boolean_tuple_without_an_arity_ceiling() {
    for target in ["native", "wasm-wasip1"] {
        for count in [3usize, 17] {
            let project = Fixture::new();
            let types=std::iter::repeat_n("bool",count).collect::<Vec<_>>().join(",");
            let names=(0..count).map(|n|format!("v{n}")).collect::<Vec<_>>();
            let params=names.join(",");
            let predicate=names.join(" || ");
            for select in [None, Some(count-1)] {
                let args=(0..count).map(|n|if select==Some(n){"true"}else{"false"}).collect::<Vec<_>>().join(",");
                for question in [false,true] {
                    let expected=if question==select.is_some() { (0,b"".as_slice()) }
                        else { (79,b"wrong path".as_slice()) };
                    project.package("",target,"dev","",&format!(r#"%%start
                        bool({types}) choose=fn({params}){{{predicate}}};
                        bool picked=choose({args});
                        core.require(picked=={question},{{.stdout="wrong path";.stderr="";.code=79;.files=[];}});
                    %%end"#));
                    for scope in ["--main-flow-only","--declared-package"] {
                        assert_terminal(&project.run(&[scope]),expected.0,expected.1,b"");
                    }
                }
            }
        }
    }
}

#[test]
fn startup_proves_scalar_values_across_each_authored_acyclic_call() {
    for target in ["native", "wasm-wasip1"] {
        for sibling in [false, true] {
            for count in [1usize, 8, 65, 130] {
                let project = Fixture::new();
                let step = "u32(u32) step=fn(input){ input +@ 1 };";
                let (header, callee) = if sibling {
                    fs::create_dir_all(project.0.join("src")).unwrap();
                    fs::write(project.0.join("src/helper.w"), format!("%%start {step} %%end")).unwrap();
                    (r#"helper=namespace app "helper.w";"#, "helper.step")
                } else { (step, "step") };
                let mut frames = format!(
                    "{header}\nu32(u32) hop0=fn(input){{ u32 value={callee}(input); value }};\n");

                for i in 1..count {
                    frames.push_str(&format!(
                        "u32(u32) hop{i}=fn(input){{ u32 value=hop{}(input); value }};\n",
                        i - 1,
                    ));
                }
                for (input, actual) in [(7u64, 8), (4294967295u64, 0)] {
                    for expected in [actual, actual + 1] {
                        project.package("", target, "dev", "", &format!(r#"%%start
                            {frames}
                            u32 observed=hop{}({input});
                            core.require(observed=={expected},{{.stdout="wrong original result";.stderr="";.code=82;.files=[];}});
                        %%end"#, count - 1));
                        let (code, stdout) = if expected == actual { (0, b"".as_slice()) }
                            else { (82, b"wrong original result".as_slice()) };
                        for scope in ["--main-flow-only", "--declared-package"] {
                            for flags in [vec![scope], vec![scope, "--all-errors"]] {
                                assert_terminal(&project.run(&flags), code, stdout, b"");
                            }
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn startup_keeps_the_exact_nested_scalar_return_from_a_completed_dependency() {
    for target in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        project.package("dep", target, "dev", "", "%%start %%end");
        fs::write(project.0.join("dep/src/helper.w"), r#"%%start
            u32(u32) step=fn(x){x +@ 1};
            u32(u32) invoke=fn(x){u32 wrapped=step(x);wrapped};
        %%end"#).unwrap();
        for expected in [0,1] {
            project.package("", target, "dev", "[dependencies.dep]\npath=\"dep\"", &format!(r#"%%start
                imported=namespace dep "helper.w";
                u32 observed=imported.invoke(4294967295);
                core.require(observed=={expected},{{.stdout="wrapped zero";.stderr="";.code=84;.files=[];}});
            %%end"#));
            let (code, stdout)=if expected==0 { (0,b"".as_slice()) } else { (84,b"wrapped zero".as_slice()) };
            for scope in ["--main-flow-only", "--declared-package"] {
                for flags in [vec![scope],vec![scope,"--all-errors"]] {
                    assert_terminal(&project.run(&flags),code,stdout,b"");
                }
            }
        }
    }
}

#[test]
fn declared_package_proves_the_guarded_arbitrary_range_through_scalar_bindings() {
    for target in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        for size in [1usize, 8, 65] {
            let mut chain = String::from("u32(u32) leaf=fn(x){x + 1};");
            let mut child = "leaf".to_owned();
            for n in 0..size {
                let next = format!("hop{n}");
                chain.push_str(&format!("u32(u32) {next}=fn(x){{u32 y={child}(x);y}};"));
                child=next;
            }
            let source = format!(r#"%%start
                {chain}
                unit(u32) verify=fn(input){{
                    if(input <= 100){{
                        u32 observed={child}(input);
                        core.require(observed<=101,{{.stdout="range witness";.stderr="";.code=86;.files=[];}});
                    }};
                }};
            %%end"#);
            project.package("", target, "dev", "", &source);
            assert_terminal(&project.run(&["--declared-package"]),0,b"",b"");
            assert_terminal(&project.run(&["--declared-package","--all-errors"]),0,b"",b"");
            fs::write(project.0.join("src/main.w"),source.replace("observed<=101","observed<=100")).unwrap();
            assert_terminal(&project.run(&["--declared-package","--all-errors"]),86,b"range witness",b"");
        }
    }
}

#[test]
fn declared_package_reports_inline_guarded_affine_contract_with_each_limit() {
    for target in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        project.package("", target, "dev", "", r#"%%start
            unit(u32) verify=fn(input){
                if(input<=100){
                    u32 advanced=input+1;
                    core.require(advanced<=100,{.stdout="range witness";.stderr="";.code=86;.files=[];});
                };
            };
        %%end"#);
        for flags in [
            &["--declared-package"][..],
            &["--declared-package", "--max-errors", "2"],
            &["--declared-package", "--all-errors"],
        ] {
            assert_terminal(&project.run(flags),86,b"range witness",b"");
        }
    }
}

#[test]
fn qualified_affine_contract_preserves_the_original_caller_input() {
    for layout in ["native", "wasm-wasip1"] {
        for (claim, expected_status) in [(1, 0), (2, 1)] {
            let project = Fixture::new();
            project.package("dep", layout, "dev", "", r#"%%start
                u8(u8) advance = fn(value) { value + 1 };
                proof provider_contract for advance(entry) -> (out)
                    where (entry <= 5) ensures (out == core.old(entry) + 1) {}
            %%end"#);
            project.package("", layout, "dev", "[dependencies.dep]\npath=\"dep\"", &format!(r#"%%start
                provider = namespace dep "main.w";
                u8(u8) wrapper = fn(value) {{ u8 actual = provider.advance(value); actual }};
                proof wrapper_contract for wrapper(entry) -> (out)
                    where (entry <= 5) ensures (out == core.old(entry) + {claim}) {{}}
            %%end"#));
            for flags in [&["--declared-package"][..], &["--declared-package", "--all-errors"]] {
                let outcome = project.run(flags);
                let diagnostic = String::from_utf8_lossy(&outcome.stderr);
                assert_eq!(outcome.status.code(), Some(expected_status), "{layout} {flags:?}: {diagnostic}");
                if expected_status == 0 {
                    assert_terminal(&outcome, 0, b"", b"");
                } else {
                    assert_eq!(diagnostic.matches("proof obligation failed").count(), 1, "{diagnostic}");
                    assert!(diagnostic.contains("wrapper_contract") && !diagnostic.contains("provider_contract"), "{diagnostic}");
                }
            }
        }
    }
}

#[test]
fn imported_affine_proof_refutation_never_replaces_the_real_value_and_is_reported_once_per_domain() {
    for layout in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        project.package("dep", layout, "dev", "", r#"%%start
            u8(u8) sample = fn(value) { if (value == 2) { 9 } else { 0 } };
            proof provider_claim for sample(entry) -> (out)
                where (entry <= 3) ensures (out == core.old(entry) + 1) {}
        %%end"#);
        project.package("", layout, "dev", "[dependencies.dep]\npath=\"dep\"", r#"%%start
            provider = namespace dep "main.w";
            u8(u8) result = fn(value) { u8 actual = provider.sample(value); actual };
            proof observed for result(entry) -> (out) where (entry == 2) ensures (out == 9) {}
            proof wrong for result(entry) -> (out) where (entry == 2) ensures (out == core.old(entry) + 1) {}
            proof other_observed for result(entry) -> (out) where (entry == 3) ensures (out == 0) {}
        %%end"#);
        let outcome = project.run(&["--declared-package", "--all-errors"]);
        let diagnostic = String::from_utf8_lossy(&outcome.stderr);
        assert_eq!(outcome.status.code(), Some(1), "{layout}: {diagnostic}");
        let reports: Vec<_> = diagnostic.split("proof obligation failed").skip(1).collect();
        assert_eq!(reports.len(), 3, "{diagnostic}");
        assert_eq!(reports.iter().filter(|report| report.contains("proof provider_claim")
            && report.contains("dep::src/main.w")).count(), 2, "{diagnostic}");
        assert_eq!(reports.iter().filter(|report| report.contains("proof wrong")
            && report.contains("app::src/main.w")).count(), 1, "{diagnostic}");
        assert!(!diagnostic.contains("proof observed") && !diagnostic.contains("proof other_observed"), "{diagnostic}");
        assert!(diagnostic.contains("value = 2") && diagnostic.contains("value = 3"), "{diagnostic}");
        assert!(!project.0.join("dep/.wosy/artifacts").exists());
    }
}

#[test]
fn imported_affine_demand_and_independent_dependency_check_use_different_entry_domains() {
    for layout in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        project.package("dep", layout, "dev", "", r#"%%start
            u8(u8) sample = fn(value) { if (value == 2) { 3 } else { 9 } };
            proof provider_claim for sample(entry) -> (out)
                where (entry <= 3) ensures (out == core.old(entry) + 1) {}
        %%end"#);
        project.package("", layout, "dev", "[dependencies.dep]\npath=\"dep\"", r#"%%start
            provider = namespace dep "main.w";
            u8(u8) result = fn(value) { u8 actual = provider.sample(value); actual };
            proof reached for result(entry) -> (out) where (entry == 2) ensures (out == core.old(entry) + 1) {}
        %%end"#);
        let mut flags = vec!["--declared-package", "--all-errors"];
        assert_terminal(&project.run(&flags), 0, b"", b"");
        flags.push("--dependencies");
        let outcome = project.run(&flags);
        let diagnostic = String::from_utf8_lossy(&outcome.stderr);
        assert_eq!(outcome.status.code(), Some(1), "{layout}: {diagnostic}");
        assert_eq!(diagnostic.matches("proof obligation failed").count(), 1, "{diagnostic}");
        assert!(diagnostic.contains("proof provider_claim") && !diagnostic.contains("proof reached"), "{diagnostic}");
        assert!(!project.0.join("dep/.wosy/artifacts").exists());
    }
}

#[test]
fn imported_affine_chain_preserves_the_original_entry_and_authenticates_each_provider() {
    for layout in ["native", "wasm-wasip1"] {
        for (next, claim, expected_status) in [(2, 3, 0), (2, 4, 1)] {
            let project = Fixture::new();
            project.package("dep", layout, "dev", "", r#"%%start
                u8(u8) add = fn(value) { value + 1 };
                proof first_claim for add(entry) -> (out)
                    where (entry <= 5) ensures (out == core.old(entry) + 1) {}
            %%end"#);
            project.package("other", layout, "dev", "", &format!(r#"%%start
                u8(u8) add = fn(value) {{ value + {next} }};
                proof second_claim for add(entry) -> (out)
                    where (entry >= 1 && entry <= 6) ensures (out == core.old(entry) + {next}) {{}}
            %%end"#));
            project.package("", layout, "dev", "[dependencies.dep]\npath=\"dep\"\n[dependencies.other]\npath=\"other\"", &format!(r#"%%start
                first = namespace dep "main.w";
                second = namespace other "main.w";
                u8(u8) wrap = fn(input) {{
                    u8 after_first = first.add(input);
                    u8 after_second = second.add(after_first);
                    after_second
                }};
                proof chain_claim for wrap(entry) -> (out)
                    where (entry <= 5) ensures (out == core.old(entry) + {claim}) {{}}
            %%end"#));
            for flags in [&["--declared-package"][..], &["--declared-package", "--all-errors"]] {
                let outcome = project.run(flags);
                let diagnostic = String::from_utf8_lossy(&outcome.stderr);
                assert_eq!(outcome.status.code(), Some(expected_status), "{layout} {flags:?}: {diagnostic}");
                if expected_status == 0 { assert_terminal(&outcome, 0, b"", b""); }
                else {
                    assert_eq!(diagnostic.matches("proof obligation failed").count(), 1, "{diagnostic}");
                    assert!(diagnostic.contains("proof chain_claim")
                        && !diagnostic.contains("proof first_claim") && !diagnostic.contains("proof second_claim"), "{diagnostic}");
                }
            }
        }
    }
}

#[test]
fn proved_imported_literal_bound_cannot_replace_a_distinct_return_value() {
    for layout in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        project.package("dep", layout, "dev", "", r#"%%start
            u8(u8) sample = fn(value) { value + 1 };
            proof bounded for sample(entry) -> (out)
                where (entry <= 5) ensures (out <= 6) {}
        %%end"#);
        project.package("", layout, "dev", "[dependencies.dep]\npath=\"dep\"", r#"%%start
            provider = namespace dep "main.w";
            u8(u8) result = fn(value) { u8 actual = provider.sample(value); actual };
            proof actual_relation for result(entry) -> (out)
                where (entry <= 5) ensures (out == core.old(entry) + 1) {}
            proof wrong_constant for result(entry) -> (out) where (entry == 2) ensures (out == 6) {}
        %%end"#);
        let outcome = project.run(&["--declared-package", "--all-errors"]);
        let diagnostic = String::from_utf8_lossy(&outcome.stderr);
        assert_eq!(outcome.status.code(), Some(1), "{layout}: {diagnostic}");
        assert_eq!(diagnostic.matches("proof obligation failed").count(), 1, "{diagnostic}");
        assert!(diagnostic.contains("proof wrong_constant") && diagnostic.contains("symbolic call can return 3")
            && !diagnostic.contains("proof bounded") && !diagnostic.contains("proof actual_relation"), "{diagnostic}");
    }
}

#[test]
fn imported_literal_result_can_select_the_earlier_verified_call_without_replacing_it() {
    for layout in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        project.package("dep", layout, "dev", "", r#"%%start
            u8(u8) sample = fn(x) { x + 1 };
            proof bounded for sample(x) -> (out)
                where (x <= 5) ensures (out <= 6) {}
        %%end"#);
        project.package("", layout, "dev", "[dependencies.dep]\npath=\"dep\"", r#"%%start
            p = namespace dep "main.w";
            u8(u8) retain = fn(x) {
                u8 first = p.sample(x);
                u8 second = p.sample(5);
                if (second == 6) { first } else { second }
            };
            proof earlier_value for retain(x) -> (out) where (x <= 3) ensures (out <= 4) {}
            proof wrong_value for retain(x) -> (out) where (x <= 3) ensures (out == 6) {}
        %%end"#);
        let result = project.run(&["--declared-package", "--all-errors"]);
        let diagnostic = String::from_utf8_lossy(&result.stderr);
        assert_eq!(result.status.code(), Some(1), "{layout}: {diagnostic}");
        assert_eq!(diagnostic.matches("proof obligation failed").count(), 1, "{diagnostic}");
        assert!(diagnostic.contains("proof wrong_value") && !diagnostic.contains("proof earlier_value"), "{diagnostic}");
    }
}

#[test]
fn true_old_entry_show_cannot_substitute_its_relation_for_the_terminal_goal() {
    for layout in ["native", "wasm-wasip1"] {
        for (value, expected_status, failed_claim) in [
            (6, 1, "core.show(out <= core.old(entry))"),
            (7, 1, "out < 7"),
        ] {
            let project = Fixture::new();
            let source = format!(r#"%%start
                i16(i16,i16) choose = fn(tag, original) {{
                    if (original == 0) {{}};
                    if (tag == 0) {{ 7 }} else {{ original }}
                }};
                proof exact for choose(flag, entry) -> (out)
                    where (entry >= 0) ensures (out < 7) {{
                    core.show(out <= core.old(entry));
                }}
                i16 observed = choose(0, {value});
            %%end"#);
            project.package("", layout, "dev", "", &source);
            let result = project.run(&["--main-flow-only", "--all-errors"]);
            let diagnostic = String::from_utf8_lossy(&result.stderr);
            assert_eq!(result.status.code(), Some(expected_status), "{layout}: {diagnostic}");
            assert_eq!(diagnostic.matches("proof obligation failed").count(), 1, "{diagnostic}");
            let primary = diagnostic.lines().filter(|line| line.contains("not satisfied by this call"))
                .collect::<Vec<_>>();
            assert_eq!(primary.len(), 1, "{diagnostic}");
            let caret_count = primary[0].chars().filter(|&c| c == '^').count();
            assert_eq!(caret_count, failed_claim.len(), "{diagnostic}");
        }
        let project = Fixture::new();
        project.package("", layout, "dev", "", r#"%%start
            i16(i16,i16) choose = fn(tag, original) {
                if (original == 0) {};
                if (tag == 0) { 7 } else { original }
            };
            proof exact for choose(flag, entry) -> (out)
                where (entry >= 0) ensures (out < 7) {
                core.show(out <= core.old(entry));
            }
            i16 observed = choose(1, 6);
        %%end"#);
        assert_terminal(&project.run(&["--main-flow-only", "--all-errors"]), 0, b"", b"");
    }
}

#[test]
fn imported_symbolic_calls_partition_by_their_actual_joint_result() {
    for layout in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        project.package("dep", layout, "dev", "", r#"%%start
            i16(i16) advance = fn(value) { value + 1 };
            proof provider_claim for advance(entry) -> (out)
                where (entry <= 99) ensures (out == core.old(entry) + 1) {}
        %%end"#);
        let source = r#"%%start
            provider = namespace dep "main.w";
            i16(i16) select = fn(value) {
                i16 earlier = provider.advance(value);
                i16 later = provider.advance(earlier);
                if (earlier < later && value < later) {
                    if (earlier == later - 1 && earlier > value) { earlier } else { later }
                } else { later }
            };
            proof consumer_claim for select(entry) -> (out)
                where (entry <= 98) ensures (out <= 99) {}
        %%end"#;
        project.package("", layout, "dev", "[dependencies.dep]\npath=\"dep\"", source);
        for flags in [&["--declared-package"][..], &["--declared-package", "--all-errors"]] {
            fs::write(project.0.join("src/main.w"), source).unwrap();
            assert_terminal(&project.run(flags), 0, b"", b"");
            for (valid, reversed) in [
                ("earlier < later", "earlier > later"),
                ("earlier > value", "earlier < value"),
                ("earlier == later - 1", "earlier != later - 1"),
            ] {
                let refuted = source.replace(valid, reversed);
                fs::write(project.0.join("src/main.w"), refuted).unwrap();
                let failed = project.run(flags);
                let diagnostic = String::from_utf8_lossy(&failed.stderr);
                assert_eq!(failed.status.code(), Some(1), "{layout} {flags:?}: {diagnostic}");
                assert_eq!(diagnostic.matches("proof obligation failed").count(), 1, "{diagnostic}");
                assert!(diagnostic.contains("consumer_claim") && !diagnostic.contains("provider_claim"), "{diagnostic}");
            }
        }
    }
}

#[test]
fn distinct_symbolic_formals_feed_independent_imports_without_merging_their_domains() {
    for layout in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        project.package("dep", layout, "dev", "", r#"%%start
            i16(i16) advance = fn(value) { value + 1 };
            proof provider_claim for advance(entry) -> (out)
                where (entry <= 100) ensures (out == core.old(entry) + 1) {}
            i16(i16) retain = fn(value) { value };
            proof unchanged for retain(entry) -> (out) ensures (out == core.old(entry)) {}
        %%end"#);
        let source = r#"%%start
            provider = namespace dep "main.w";
            i16(i16,i16) select = fn(a,b) {
                i16 first = provider.advance(a);
                i16 second = provider.retain(b);
                if (first < second) { first } else { second }
            };
            proof consumer_claim for select(x,y) -> (out)
                where (x >= 0 && x <= 8 && y >= 0 && y <= 10) ensures (out <= 9) {}
        %%end"#;
        project.package("", layout, "dev", "[dependencies.dep]\npath=\"dep\"", source);
        for flags in [&["--declared-package"][..], &["--declared-package", "--all-errors"]] {
            fs::write(project.0.join("src/main.w"), source).unwrap();
            assert_terminal(&project.run(flags), 0, b"", b"");
            let refuted = source.replace("first < second", "first > second");
            fs::write(project.0.join("src/main.w"), refuted).unwrap();
            let failed = project.run(flags);
            let diagnostic = String::from_utf8_lossy(&failed.stderr);
            assert_eq!(failed.status.code(), Some(1), "{layout} {flags:?}: {diagnostic}");
            assert_eq!(diagnostic.matches("proof obligation failed").count(), 1, "{diagnostic}");
            assert!(diagnostic.contains("consumer_claim") && !diagnostic.contains("provider_claim"), "{diagnostic}");
        }
    }
}

#[test]
fn imported_composition_checks_the_ordering_authored_in_the_terminal_goal() {
    for layout in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        let provider = r#"%%start
            i16(i16) advance = fn(value) { value + 1 };
            proof provider_claim for advance(entry) -> (out)
                where (entry <= 100) ensures (out == core.old(entry) + 1) {}
        %%end"#;
        project.package("dep", layout, "dev", "", provider);
        let source = r#"%%start
            provider = namespace dep "main.w";
            i16(i16) wrap = fn(value) {
                i16 result = provider.advance(value);
                result
            };
            proof consumer_claim for wrap(entry) -> (out)
                where (entry <= 98) ensures (out > core.old(entry)) {}
        %%end"#;
        project.package("", layout, "dev", "[dependencies.dep]\npath=\"dep\"", source);
        for (provider, valid_goals) in [
            (provider.to_owned(), [true, true, true, false, false, false]),
            (provider.replace(" + 1", ""), [false, true, false, false, true, true]),
        ] {
            fs::write(project.0.join("dep/src/main.w"), provider).unwrap();
            for flags in [&["--declared-package"][..], &["--declared-package", "--all-errors"]] {
                for (relation, valid) in [">", ">=", "!=", "<", "<=", "=="].into_iter().zip(valid_goals) {
                    fs::write(project.0.join("src/main.w"), source.replace("out > core", &format!("out {relation} core"))).unwrap();
                    let output = project.run(flags);
                    let diagnostic = String::from_utf8_lossy(&output.stderr);
                    assert_eq!(output.status.code(), Some(if valid { 0 } else { 1 }),
                        "{layout} {flags:?} {relation}: {diagnostic}");
                    if valid { assert_terminal(&output, 0, b"", b""); }
                    else {
                        assert_eq!(diagnostic.matches("proof obligation failed").count(), 1, "{diagnostic}");
                        assert!(diagnostic.contains("consumer_claim") && !diagnostic.contains("provider_claim"), "{diagnostic}");
                    }
                }
            }
        }
    }
}

#[test]
fn imported_pair_checks_the_reached_argument_rectangle_and_preserves_its_selected_result() {
    for layout in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        let provider = r#"%%start
            i16(i8,i16) select = fn(tag,value) { if (tag > 0) { value } else { 7 } };
            proof provider_claim for select(tag,value) -> (out)
                where (tag <= 4 && value <= 3) ensures (out <= 7) {}
            proof retained_entry for select(tag,value) -> (out)
                where (tag > 0 && value <= 3) ensures (out == core.old(value)) {}
        %%end"#;
        project.package("dep", layout, "dev", "", provider);
        let source = r#"%%start
            depmod = namespace dep "main.w";
            i16(i8,i16) wrap = fn(tag,input) {
                i16 result = depmod.select(tag,input);
                result
            };
            proof consumer_claim for wrap(tag,entry) -> (out)
                where (tag >= 1 && tag <= 4 && entry <= 3) ensures (out == core.old(entry)) {}
        %%end"#;
        project.package("", layout, "dev", "[dependencies.dep]\npath=\"dep\"", source);
        let chain_provider = provider.replace("%%end", r#"
            i16(i16) next = fn(value) { value + 1 };
            proof next_claim for next(entry) -> (out)
                where (entry <= 7) ensures (out == core.old(entry) + 1) {}
        %%end"#);
        let chain = source.replace("                result
", "                i16 next = depmod.next(result);
                next
")
            .replace("out == core.old(entry)", "out == core.old(entry) + 1");
        for flags in [&["--declared-package"][..], &["--declared-package", "--all-errors"]] {
            fs::write(project.0.join("dep/src/main.w"), provider).unwrap();
            fs::write(project.0.join("src/main.w"), source).unwrap();
            let passed = project.run(flags);
            assert_terminal(&passed, 0, b"", b"");

            fs::write(project.0.join("dep/src/main.w"), &chain_provider).unwrap();
            fs::write(project.0.join("src/main.w"), &chain).unwrap();
            assert_terminal(&project.run(flags), 0, b"", b"");
            fs::write(project.0.join("src/main.w"), chain.replace("tag >= 1", "tag >= 0")).unwrap();
            let failed = project.run(flags);
            let diagnostic = String::from_utf8_lossy(&failed.stderr);
            assert_eq!(failed.status.code(), Some(1), "{layout} {flags:?}: {diagnostic}");
            assert!(diagnostic.contains("consumer_claim") && !diagnostic.contains("provider_claim")
                && !diagnostic.contains("next_claim"), "{diagnostic}");
            fs::write(project.0.join("dep/src/main.w"), provider).unwrap();

            fs::write(project.0.join("src/main.w"), source.replace("tag >= 1", "tag >= 0")).unwrap();
            let failed = project.run(flags);
            let diagnostic = String::from_utf8_lossy(&failed.stderr);
            assert_eq!(failed.status.code(), Some(1), "{layout} {flags:?}: {diagnostic}");
            assert!(diagnostic.contains("consumer_claim") && !diagnostic.contains("provider_claim"), "{diagnostic}");

            fs::write(project.0.join("src/main.w"), source).unwrap();
            fs::write(project.0.join("dep/src/main.w"), provider.replace("out <= 7", "out < 3")).unwrap();
            let failed = project.run(flags);
            let diagnostic = String::from_utf8_lossy(&failed.stderr);
            assert_eq!(failed.status.code(), Some(1), "{layout} {flags:?}: {diagnostic}");
            assert!(diagnostic.contains("provider_claim") && !diagnostic.contains("consumer_claim"), "{diagnostic}");
        }
    }
}

#[test]
fn repeated_import_argument_preserves_one_symbol_on_both_provider_formals() {
    for layout in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        let pair_provider = r#"%%start
            i16(i16,i16) choose = fn(a,b) { if (a == b) { b } else { 7 } };
            proof exact for choose(a,b) -> (out)
                where (a <= 4 && b >= 0) ensures (out == core.old(b)) {}
        %%end"#;
        let triple_provider = r#"%%start
            i16(i16,i16,i16) choose = fn(a,b,c) { if (a == b && b == c) { c } else { 7 } };
            proof exact for choose(a,b,c) -> (out)
                where (a <= 4 && b >= 0 && c >= 0) ensures (out == core.old(c)) {}
        %%end"#;
        project.package("dep", layout, "dev", "", pair_provider);
        let source = r#"%%start
            depmod = namespace dep "main.w";
            i16(i16) wrap = fn(input) {
                i16 result = depmod.choose(input,input);
                result
            };
            proof consumer_claim for wrap(entry) -> (out)
                where (entry >= 0 && entry <= 4) ensures (out == core.old(entry)) {}
        %%end"#;
        project.package("", layout, "dev", "[dependencies.dep]\npath=\"dep\"", source);
        for flags in [&["--declared-package"][..], &["--declared-package", "--all-errors"]] {
            fs::write(project.0.join("dep/src/main.w"), triple_provider).unwrap();
            fs::write(project.0.join("src/main.w"), source.replace("choose(input,input)", "choose(input,input,input)")).unwrap();
            assert_terminal(&project.run(flags), 0, b"", b"");

            let contradicted = triple_provider.replace("out == core.old(c)", "out == core.old(c) + 1");
            fs::write(project.0.join("dep/src/main.w"), contradicted).unwrap();
            let evidence = project.run(flags);
            let diagnostic = String::from_utf8_lossy(&evidence.stderr);
            assert_eq!(evidence.status.code(), Some(1), "{layout} {flags:?}: {diagnostic}");
            assert!(diagnostic.contains("proof exact") && !diagnostic.contains("consumer_claim"), "{diagnostic}");

            fs::write(project.0.join("dep/src/main.w"), pair_provider).unwrap();
            fs::write(project.0.join("src/main.w"), source).unwrap();
            assert_terminal(&project.run(flags), 0, b"", b"");

            let failed = source.replace("out == core.old(entry)", "out != core.old(entry)");
            fs::write(project.0.join("src/main.w"), failed).unwrap();
            let failed = project.run(flags);
            let diagnostic = String::from_utf8_lossy(&failed.stderr);
            assert_eq!(failed.status.code(), Some(1), "{layout} {flags:?}: {diagnostic}");
            assert!(diagnostic.contains("consumer_claim") && !diagnostic.contains("proof exact"), "{diagnostic}");
        }
    }
}

#[test]
fn independent_import_arguments_preserve_each_of_three_formals_across_branches() {
    for layout in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        let provider = r#"%%start
            i16(i16,i16,i16) choose = fn(a,b,c) { if (a > 0) { if (b > 0) { c } else { 5 } } else { 7 } };
            proof provider_claim for choose(a,b,c) -> (out)
                where (a > 0 && b > 0 && c <= 4) ensures (out == core.old(c)) {}
        %%end"#;
        let source = r#"%%start
            depmod = namespace dep "main.w";
            i16(i16,i16,i16) wrap = fn(x,y,z) {
                i16 selected = depmod.choose(x,y,z);
                selected
            };
            proof consumer_claim for wrap(x,y,z) -> (out)
                where (x > 0 && y > 0 && z <= 4) ensures (out == core.old(z)) {}
        %%end"#;
        project.package("dep",layout,"dev","",provider);
        project.package("",layout,"dev","[dependencies.dep]\npath=\"dep\"",source);
        for flags in [&["--declared-package"][..], &["--declared-package", "--all-errors"]] {
            for (program,library,blame) in [
                (source.to_owned(),provider.to_owned(),None),
                (source.replace("y > 0","y >= 0"),provider.to_owned(),Some("consumer_claim")),
                (source.to_owned(),provider.replace("out == core.old(c)", "out == core.old(b)"),Some("provider_claim")),
                (source.to_owned(),provider.replace("out == core.old(c)", "out == core.old(b) - 1"),Some("provider_claim")),
            ] {
                fs::write(project.0.join("src/main.w"),program).unwrap();
                fs::write(project.0.join("dep/src/main.w"),library).unwrap();
                let result=project.run(flags);
                if let Some(blame)=blame {
                    let diagnostic=String::from_utf8_lossy(&result.stderr);
                    assert_eq!(result.status.code(),Some(1),"{layout} {flags:?}: {diagnostic}");
                    assert!(diagnostic.contains(blame) && diagnostic.contains("proof obligation failed"),"{diagnostic}");
                } else { assert_terminal(&result,0,b"",b""); }
            }
        }
    }
}

#[test]
fn independent_derived_import_arguments_keep_the_sources_of_both_derived_values() {
    let provider=r#"%%start
        i16(i16) up = fn(x) { x + 1 };
        proof up_claim for up(x) -> (out) where (x <= 8) ensures (out == core.old(x) + 1) {}
        i16(i16) down = fn(y) { y - 1 };
        proof down_claim for down(y) -> (out) where (y >= 0) ensures (out == core.old(y) - 1) {}
        i16(i16,i16,i16) choose = fn(a,b,c) { if (a > 0) { if (b > 0) { c } else { 5 } } else { 7 } };
        proof select_claim for choose(a,b,c) -> (out)
            where (a > 0 && b > 0) ensures (out == core.old(c)) {}
    %%end"#;
    let source=r#"%%start
        depmod = namespace dep "main.w";
        i16(i16,i16,i16) wrap = fn(x,y,z) {
            i16 first = depmod.up(x);
            i16 second = depmod.down(y);
            i16 selected = depmod.choose(first,second,z);
            selected
        };
        proof consumer_claim for wrap(x,y,z) -> (out)
            where (x >= 0 && x <= 8 && y >= 2 && z <= 4) ensures (out == core.old(z)) {}
    %%end"#;
    for layout in ["native","wasm-wasip1"] {
        let project=Fixture::new();
        project.package("dep",layout,"dev","",provider);
        project.package("",layout,"dev","[dependencies.dep]\npath=\"dep\"",source);
        for flags in [&["--declared-package"][..], &["--declared-package","--all-errors"]] {
            fs::write(project.0.join("src/main.w"),source).unwrap();
            assert_terminal(&project.run(flags),0,b"",b"");
            fs::write(project.0.join("src/main.w"),source.replace("y >= 2","y >= 1")).unwrap();
            let result=project.run(flags);
            assert_eq!(result.status.code(),Some(1),"{:?}",result);
            assert!(String::from_utf8_lossy(&result.stderr).contains("consumer_claim"));
            let with_local = source.replace("depmod.up(x)", "local_up(x)").replace(
                "i16(i16,i16,i16) wrap", r#"
                    i16(i16) local_up = fn(x) { x+1 };
                    proof local_claim for local_up(x) -> (out)
                        where (x <= 8) ensures (out == core.old(x) + 1) {}
                    i16(i16,i16,i16) wrap"#);
            fs::write(project.0.join("src/main.w"),&with_local).unwrap();
            assert_terminal(&project.run(flags),0,b"",b"");
            fs::write(project.0.join("src/main.w"),with_local.replace("y >= 2","y >= 1")).unwrap();
            let result=project.run(flags);
            assert_eq!(result.status.code(),Some(1),"{result:?}");
            assert!(String::from_utf8_lossy(&result.stderr).contains("consumer_claim"));
            let without_local_contract=with_local.lines().filter(|line|
                !line.contains("proof local_claim") && !line.contains("where (x <= 8) ensures"))
                .collect::<Vec<_>>().join("\n");
            fs::write(project.0.join("src/main.w"),&without_local_contract).unwrap();
            assert_terminal(&project.run(flags),0,b"",b"");
            fs::write(project.0.join("src/main.w"),without_local_contract.replace("y >= 2","y >= 1")).unwrap();
            let result=project.run(flags);
            assert_eq!(result.status.code(),Some(1),"{result:?}");
            assert!(String::from_utf8_lossy(&result.stderr).contains("consumer_claim"));
            let nested_provider=provider.replace(") choose = fn(a,b,c)",") inner_choose = fn(a,b,c)")
                .replace("proof select_claim for choose", "proof inner_claim for inner_choose")
                .replace("%%end", r#"
                    i16(i16,i16,i16) choose = fn(a,b,c) {
                        i16 actual = inner_choose(a,b,c);
                        actual
                    };
                    proof select_claim for choose(a,b,c) -> (out)
                        where (a > 0 && b > 0) ensures (out == core.old(c)) {}
                %%end"#);
            fs::write(project.0.join("src/main.w"),source).unwrap();
            fs::write(project.0.join("dep/src/main.w"),&nested_provider).unwrap();
            assert_terminal(&project.run(flags),0,b"",b"");
            fs::write(project.0.join("dep/src/main.w"),nested_provider.replacen("out == core.old(c)","out == core.old(b)",1)).unwrap();
            let result=project.run(flags);
            assert_eq!(result.status.code(),Some(1),"{result:?}");
            let diagnostic=String::from_utf8_lossy(&result.stderr);
            assert!(diagnostic.contains("inner_claim") && diagnostic.contains("proof obligation failed"),"{diagnostic}");
            fs::write(project.0.join("dep/src/main.w"),provider).unwrap();
            let nested_conditional=nested_provider.replace("                        actual\n",
                "                        if (actual < b) { actual } else { b }\n")
                .replace("proof select_claim for choose(a,b,c) -> (out)\n                        where (a > 0 && b > 0) ensures (out == core.old(c)) {}",
                    "proof select_claim for choose(a,b,c) -> (out)\n                        where (a > 0 && b > 0) ensures (out <= core.old(c)) {}");
            let nested_bound=source.replace("out == core.old(z)","out <= 4");
            fs::write(project.0.join("src/main.w"),&nested_bound).unwrap();
            fs::write(project.0.join("dep/src/main.w"),&nested_conditional).unwrap();
            assert_terminal(&project.run(flags),0,b"",b"");
            fs::write(project.0.join("dep/src/main.w"),nested_conditional.replace("{ actual } else { b }","{ b } else { actual }")).unwrap();
            let result=project.run(flags);
            assert_eq!(result.status.code(),Some(1),"{result:?}");
            let diagnostic=String::from_utf8_lossy(&result.stderr);
            assert!(diagnostic.contains("select_claim") && diagnostic.contains("proof obligation failed"),"{diagnostic}");
            fs::write(project.0.join("dep/src/main.w"),provider).unwrap();
            let nullary_caller=source.replace("            i16 first",
                "            i16 extra = depmod.noarg();\n            i16 first")
                .replace("            selected","            if (first > extra) { selected } else { first }");
            let nullary_provider=provider.replace("%%end","            i16() noarg = fn { 0 };\n        %%end");
            fs::write(project.0.join("src/main.w"),&nullary_caller).unwrap();
            fs::write(project.0.join("dep/src/main.w"),&nullary_provider).unwrap();
            assert_terminal(&project.run(flags),0,b"",b"");
            fs::write(project.0.join("dep/src/main.w"),nullary_provider.replace("fn { 0 }","fn { 2 }")).unwrap();
            let result=project.run(flags);
            assert_eq!(result.status.code(),Some(1),"{result:?}");
            assert!(String::from_utf8_lossy(&result.stderr).contains("consumer_claim"));
            fs::write(project.0.join("dep/src/main.w"),provider).unwrap();
            let inline = source.lines().filter(|line| !line.contains("i16 first") && !line.contains("i16 second"))
                .collect::<Vec<_>>().join("\n")
                .replace("depmod.choose(first,second,z)", "depmod.choose(x+1,y-1,z)");
            fs::write(project.0.join("src/main.w"),&inline).unwrap();
            assert_terminal(&project.run(flags),0,b"",b"");
            fs::write(project.0.join("src/main.w"),inline.replace("y >= 2","y >= 1")).unwrap();
            let result=project.run(flags);
            assert_eq!(result.status.code(),Some(1),"{result:?}");
            assert!(String::from_utf8_lossy(&result.stderr).contains("consumer_claim"));
            let inline_chain=inline.replace("choose(x+1,y-1,z)","choose(10-(9-x),(y-2)+1,z)");
            fs::write(project.0.join("src/main.w"),&inline_chain).unwrap();
            assert_terminal(&project.run(flags),0,b"",b"");
            fs::write(project.0.join("src/main.w"),inline_chain.replace("y >= 2","y >= 1")).unwrap();
            let result=project.run(flags);
            assert_eq!(result.status.code(),Some(1),"{result:?}");
            assert!(String::from_utf8_lossy(&result.stderr).contains("consumer_claim"));
            let shared = source.replace("depmod.down(y)", "depmod.down(x)")
                .replace("wrap = fn(x,y,z)", "wrap = fn(x,z)")
                .replace("i16(i16,i16,i16) wrap", "i16(i16,i16) wrap")
                .replace("for wrap(x,y,z)", "for wrap(x,z)")
                .replace("x >= 0", "x >= 2")
                .replace("y >= 2 && ", "");
            fs::write(project.0.join("src/main.w"),&shared).unwrap();
            assert_terminal(&project.run(flags),0,b"",b"");
            fs::write(project.0.join("src/main.w"),shared.replace("x >= 2","x >= 1")).unwrap();
            let result=project.run(flags);
            assert_eq!(result.status.code(),Some(1),"{result:?}");
            assert!(String::from_utf8_lossy(&result.stderr).contains("consumer_claim"));

            let correlated = shared.replace("depmod.choose(first,second,z)", "depmod.choose(first,second,first)")
                .replace("wrap = fn(x,z)", "wrap = fn(x)")
                .replace("i16(i16,i16) wrap", "i16(i16) wrap")
                .replace("for wrap(x,z)", "for wrap(x)")
                .replace(" && z <= 4", "")
                .replace("out == core.old(z)", "out == core.old(x) + 1");
            fs::write(project.0.join("src/main.w"),&correlated).unwrap();
            let author = provider.replace("out == core.old(c)", "out == core.old(b) + 2");
            fs::write(project.0.join("dep/src/main.w"),&author).unwrap();
            assert_terminal(&project.run(flags),0,b"",b"");
            fs::write(project.0.join("dep/src/main.w"),author.replace("core.old(b) + 2","core.old(b) + 1")).unwrap();
            let result=project.run(flags);
            assert_eq!(result.status.code(),Some(1),"{result:?}");
            let diagnostic=String::from_utf8_lossy(&result.stderr);
            assert!(diagnostic.contains("select_claim") && diagnostic.contains("proof obligation failed"),"{diagnostic}");
            for (relation, offset, succeeds) in [
                (">", "1", true), ("<", "1", false), ("!=", "1", true), ("!=", "2", false),
            ] {
                fs::write(project.0.join("dep/src/main.w"),
                    provider.replace("out == core.old(c)", &format!("out {relation} core.old(b) + {offset}"))).unwrap();
                let result=project.run(flags);
                if succeeds { assert_terminal(&result,0,b"",b""); }
                else {
                    let diagnostic=String::from_utf8_lossy(&result.stderr);
                    assert_eq!(result.status.code(),Some(1),"{result:?}");
                    assert!(diagnostic.contains("select_claim") && diagnostic.contains("proof obligation failed"),"{diagnostic}");
                }
            }
            let nested_shared = nested_provider.replacen("out == core.old(c)","out == core.old(b) + 2",1);
            fs::write(project.0.join("dep/src/main.w"),&nested_shared).unwrap();
            fs::write(project.0.join("src/main.w"),&correlated).unwrap();
            assert_terminal(&project.run(flags),0,b"",b"");
            fs::write(project.0.join("dep/src/main.w"),nested_shared.replace("core.old(b) + 2","core.old(b) + 1")).unwrap();
            let result=project.run(flags);
            assert_eq!(result.status.code(),Some(1),"{result:?}");
            let diag=String::from_utf8_lossy(&result.stderr);
            assert!(diag.contains("inner_claim") && diag.contains("proof obligation failed"),"{diag}");
            let conditional = correlated.replace("            selected",
                "            if (first < 6 && selected > second) { selected } else { first }");
            fs::write(project.0.join("src/main.w"),&conditional).unwrap();
            fs::write(project.0.join("dep/src/main.w"),provider).unwrap();
            assert_terminal(&project.run(flags),0,b"",b"");
            fs::write(project.0.join("src/main.w"),conditional.replace("else { first }","else { second }")).unwrap();
            let result=project.run(flags);
            assert_eq!(result.status.code(),Some(1),"{result:?}");
            assert!(String::from_utf8_lossy(&result.stderr).contains("consumer_claim"));
            let across_axes = shared.replace("            selected",
                "            if (selected < first) { selected } else { first }")
                .replace("out == core.old(z)", "out <= 4");
            fs::write(project.0.join("src/main.w"),&across_axes).unwrap();
            assert_terminal(&project.run(flags),0,b"",b"");
            fs::write(project.0.join("src/main.w"),
                across_axes.replace("{ selected } else { first }","{ first } else { selected }")).unwrap();
            let result=project.run(flags);
            assert_eq!(result.status.code(),Some(1),"{result:?}");
            assert!(String::from_utf8_lossy(&result.stderr).contains("consumer_claim"));
            let reflected = provider.replace("x + 1", "9 - x")
                .replace("core.old(x) + 1", "9 - core.old(x)");
            fs::write(project.0.join("dep/src/main.w"),&reflected).unwrap();
            fs::write(project.0.join("src/main.w"),&across_axes).unwrap();
            assert_terminal(&project.run(flags),0,b"",b"");
            fs::write(project.0.join("src/main.w"),
                across_axes.replace("{ selected } else { first }","{ first } else { selected }")).unwrap();
            let result=project.run(flags);
            assert_eq!(result.status.code(),Some(1),"{result:?}");
            assert!(String::from_utf8_lossy(&result.stderr).contains("consumer_claim"));
            let direct_branch = source.lines().filter(|line| !line.contains("i16 selected"))
                .collect::<Vec<_>>().join("\n")
                .replace("wrap = fn(x,y,z)", "wrap = fn(x,y)")
                .replace("i16(i16,i16,i16) wrap", "i16(i16,i16) wrap")
                .replace("for wrap(x,y,z)", "for wrap(x,y)")
                .replace(" && z <= 4", "").replace("x >= 0", "x >= 1")
                .replace("            selected", "            if (first > second) { first } else { second }")
                .replace("out == core.old(z)", "out > 1");
            fs::write(project.0.join("dep/src/main.w"),provider).unwrap();
            fs::write(project.0.join("src/main.w"),&direct_branch).unwrap();
            assert_terminal(&project.run(flags),0,b"",b"");
            fs::write(project.0.join("src/main.w"),
                direct_branch.replace("{ first } else { second }","{ second } else { first }")).unwrap();
            let result=project.run(flags);
            assert_eq!(result.status.code(),Some(1),"{result:?}");
            assert!(String::from_utf8_lossy(&result.stderr).contains("consumer_claim"));
            let repeated_app = correlated.replace("            selected",
                "            i16 same = depmod.coincident(selected,selected,selected);\n            same")
                .replace("out == core.old(x) + 1", "out >= 4");
            let repeated_provider = provider.replace("b > 0", "b > 1").replace("%%end", r#"
                i16(i16,i16,i16) coincident = fn(a,b,c) {
                    if (a == 3) { if (b == 3) { 7 } else { c } } else { c }
                };
                proof repeated_claim for coincident(a,b,c) -> (out) ensures (out == core.old(c)) {}
            %%end"#);
            fs::write(project.0.join("src/main.w"),&repeated_app).unwrap();
            fs::write(project.0.join("dep/src/main.w"),&repeated_provider).unwrap();
            assert_terminal(&project.run(flags),0,b"",b"");
            fs::write(project.0.join("dep/src/main.w"),repeated_provider.replace("a == 3","a == 4").replace("b == 3","b == 4")).unwrap();
            let result=project.run(flags);
            assert_eq!(result.status.code(),Some(1),"{result:?}");
            let diagnostic=String::from_utf8_lossy(&result.stderr);
            assert!(diagnostic.contains("repeated_claim") && diagnostic.contains("proof obligation failed"),"{diagnostic}");
            fs::write(project.0.join("dep/src/main.w"),provider).unwrap();

        }
    }
}

#[test]
fn imported_integer_products_preserve_boolean_arguments_at_their_actual_positions() {
    let provider=r#"%%start
        i16(i16,bool,i16,bool,i16) obtain = fn(a,ready,b,allowed,value) {
            if (ready && allowed && a > 0 && b > 0) { value } else { 9 }
        };
        proof provider_gate for obtain(a,ready,b,allowed,value) -> (out)
            where (ready && allowed && a > 0 && b > 0) ensures (out == core.old(value)) {}
    %%end"#;
    let caller=r#"%%start
        depmod = namespace dep "main.w";
        i16(bool,i16,i16,i16,bool) wrap = fn(ready,x,y,z,allowed) {
            i16 selected = depmod.obtain(x,ready,y,allowed,z);
            selected
        };
        proof caller_gate for wrap(ready,x,y,z,allowed) -> (out)
            where (ready && allowed && x > 0 && y > 0 && z <= 4) ensures (out == core.old(z)) {}
    %%end"#;
    for layout in ["native","wasm-wasip1"] {
        let project=Fixture::new();
        project.package("dep",layout,"dev","",provider);
        project.package("",layout,"dev","[dependencies.dep]\npath=\"dep\"",caller);
        for flags in [&["--declared-package"][..], &["--declared-package","--all-errors"]] {
            for (source,lib,blame) in [
                (caller.to_owned(),provider.to_owned(),None),
                (caller.replace("ready && allowed && x","ready && x"),provider.to_owned(),Some("caller_gate")),
                (caller.to_owned(),provider.replace("out == core.old(value)","out == core.old(b)"),Some("provider_gate")),
            ] {
                fs::write(project.0.join("src/main.w"),source).unwrap();
                fs::write(project.0.join("dep/src/main.w"),lib).unwrap();
                let result=project.run(flags);
                if let Some(blame)=blame {
                    let diagnostic=String::from_utf8_lossy(&result.stderr);
                    assert_eq!(result.status.code(),Some(1),"{result:?}");
                    assert!(diagnostic.contains(blame) && diagnostic.contains("proof obligation failed"),"{diagnostic}");
                }else{assert_terminal(&result,0,b"",b"");}
            }
            let derived=caller.replace("i16(bool,i16,i16,i16,bool) wrap = fn(ready,x,y,z,allowed)",
                    "i16(i16,i16,i16,bool) wrap = fn(x,y,z,allowed)")
                .replace("            i16 selected","            bool computed = depmod.positive(x);\n            i16 selected")
                .replace("obtain(x,ready,y,allowed,z)","obtain(x,computed,y,allowed,z)")
                .replace("for wrap(ready,x,y,z,allowed)","for wrap(x,y,z,allowed)")
                .replace("where (ready && ","where (");
            let derived_provider=provider.replace("%%end","        bool(i16) positive = fn(n) { n > 0 };\n    %%end");
            fs::write(project.0.join("src/main.w"),&derived).unwrap();
            fs::write(project.0.join("dep/src/main.w"),&derived_provider).unwrap();
            assert_terminal(&project.run(flags),0,b"",b"");
            fs::write(project.0.join("dep/src/main.w"),derived_provider.replace("n > 0","n > 1")).unwrap();
            let result=project.run(flags);
            assert_eq!(result.status.code(),Some(1),"{result:?}");
            assert!(String::from_utf8_lossy(&result.stderr).contains("caller_gate"));
            let certified=derived_provider.replace("%%end",r#"
                proof result_ready for positive(n) -> (out) where (n > 0) ensures (out) {}
            %%end"#);
            fs::write(project.0.join("dep/src/main.w"),&certified).unwrap();
            assert_terminal(&project.run(flags),0,b"",b"");
            fs::write(project.0.join("dep/src/main.w"),certified.replace("fn(n) { n > 0 }","fn(n) { n > 1 }")).unwrap();
            let result=project.run(flags);
            assert_eq!(result.status.code(),Some(1),"{result:?}");
            let diagnostic=String::from_utf8_lossy(&result.stderr);
            assert!(diagnostic.contains("result_ready") && diagnostic.contains("proof obligation failed"),"{diagnostic}");
        }
    }
}

#[test]
fn imported_boolean_proofs_retain_the_exact_joint_input_region() {
    let provider=r#"%%start
        bool(i16,bool,i16) accepted = fn(a,enabled,b) {
            enabled && a > 0 && b > 0
        };
        proof provider_yes for accepted(a,enabled,b) -> (out)
            where (enabled && a > 0 && b > 0) ensures (out) {}
    %%end"#;
    let caller=r#"%%start
        depmod = namespace dep "main.w";
        bool(i16,bool,i16) permitted = fn(x,gate,y) {
            bool actual = depmod.accepted(x,gate,y);
            actual
        };
        proof caller_yes for permitted(x,gate,y) -> (out)
            where (gate && x > 0 && y > 0) ensures (out) {}
    %%end"#;
    for layout in ["native","wasm-wasip1"] {
        let project=Fixture::new();
        project.package("dep",layout,"dev","",provider);
        project.package("",layout,"dev","[dependencies.dep]\npath=\"dep\"",caller);
        for flags in [&["--declared-package"][..], &["--declared-package","--all-errors"]] {
            for (source,lib,blame) in [
                (caller.to_owned(),provider.to_owned(),None),
                (caller.replace(" && y > 0",""),provider.to_owned(),Some("caller_yes")),
                (caller.to_owned(),provider.replacen("b > 0","b > 1",1),Some("provider_yes")),
            ] {
                fs::write(project.0.join("src/main.w"),source).unwrap();
                fs::write(project.0.join("dep/src/main.w"),lib).unwrap();
                let result=project.run(flags);
                if let Some(blame)=blame {
                    let diagnostic=String::from_utf8_lossy(&result.stderr);
                    assert_eq!(result.status.code(),Some(1),"{result:?}");
                    assert!(diagnostic.contains(blame) && diagnostic.contains("proof obligation failed"),"{diagnostic}");
                }else{assert_terminal(&result,0,b"",b"");}
            }
        }
    }
}

#[test]
fn composed_maximum_keeps_the_constraints_of_each_imported_return() {
    let provider = r#"%%start
        i16(i16,bool,i16) bigger = fn(a,enabled,b) {
            if (enabled && a > b) { a } else { b }
        };
        proof provider_max for bigger(a,enabled,b) -> (out)
            where (enabled) ensures (out >= core.old(a)) {}
    %%end"#;
    let caller = r#"%%start
        depmod = namespace dep "main.w";
        i16(i16,bool,i16,i16) result = fn(x,gate,y,z) {
            i16 first = depmod.bigger(x,gate,y);
            i16 second = depmod.bigger(first,gate,z);
            second
        };
        proof caller_max for result(x,gate,y,z) -> (out)
            where (gate) ensures (out >= core.old(x)) {}
    %%end"#;
    for layout in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        project.package("dep",layout,"dev","",provider);
        project.package("",layout,"dev","[dependencies.dep]\npath=\"dep\"",caller);
        for flags in [&["--declared-package"][..], &["--declared-package", "--all-errors"]] {
            for (source, lib, blame) in [
                (caller.to_owned(), provider.to_owned(), None),
                (caller.replace("out >=", "out >"), provider.to_owned(), Some("caller_max")),
                (caller.to_owned(), provider.replace("out >=", "out >"), Some("provider_max")),
            ] {
                fs::write(project.0.join("src/main.w"), source).unwrap();
                fs::write(project.0.join("dep/src/main.w"), lib).unwrap();
                let result = project.run(flags);
                if let Some(blame) = blame {
                    let message = String::from_utf8_lossy(&result.stderr);
                    assert_eq!(result.status.code(), Some(1), "{result:?}");
                    assert!(message.contains(blame) && message.contains("proof obligation failed"), "{message}");
                } else {
                    assert_terminal(&result,0,b"",b"");
                }
            }
        }
    }
}

#[test]
fn direct_and_nonfinal_imported_selections_preserve_the_authored_return() {
    let provider = r#"%%start
        i16(i16,bool,i16) select = fn(a,enabled,b) {
            if (enabled && a > b) { a } else { b }
        };
        proof provider_select for select(a,enabled,b) -> (out)
            where (enabled) ensures (out >= core.old(a)) {}
    %%end"#;
    let bodies = [
        ("i16(i16,bool,i16)", "x,gate,y", "i16 result_value = lib.select(x,gate,y); result_value", "out >= core.old(x)"),
        ("i16(i16,bool,i16,i16)", "x,gate,y,z", "i16 result_value = lib.select(x,gate,y); i16 later = lib.select(result_value,gate,z); if (later >= z) { result_value } else { later }", "out >= core.old(x)"),
        ("i16(i16,bool,i16,i16)", "x,gate,y,z", "i16 result_value = lib.select(x,gate,y); i16 later = lib.select(result_value,gate,z); if (later >= z) { result_value } else { later }", "out >= core.old(z)"),
    ];
    for layout in ["native", "wasm-wasip1"] {
        let project = Fixture::new();
        project.package("dep",layout,"dev","",provider);
        for (index,(signature,args,body,goal)) in bodies.iter().enumerate() {
            let source = format!(r#"%%start
                lib = namespace dep "main.w";
                {signature} choose = fn({args}) {{ {body} }};
                proof consumer_select for choose({args}) -> (out)
                    where (gate) ensures ({goal}) {{}}
            %%end"#);
            project.package("",layout,"dev","[dependencies.dep]\npath=\"dep\"",&source);
            for flags in [&["--declared-package"][..], &["--declared-package", "--all-errors"]] {
                let result=project.run(flags);
                if index<2 {
                    assert_terminal(&result,0,b"",b"");
                } else {
                    let message=String::from_utf8_lossy(&result.stderr);
                    assert_eq!(result.status.code(),Some(1),"{result:?}");
                    assert!(message.contains("consumer_select")&&message.contains("proof obligation failed"),"{message}");
                }
            }
        }
    }
}

#[test]
fn composed_imports_preserve_a_signed_literal_selected_against_an_independent_formal() {
    let definition=r#"%%start
        i16(i16,bool,i16) select = fn(a,enabled,b) {
            if (enabled && a > b) { a } else { -9 }
        };"#;
    let declaration=r#"proof provider_literal for select(a,enabled,b) -> (out)
        where (enabled && a <= -9) ensures (out >= core.old(a)) {}"#;
    let caller=r#"%%start
        lib = namespace dep "main.w";
        i16(i16,bool,i16,i16) choose = fn(x,gate,y,z) {
            i16 first = lib.select(x,gate,y);
            i16 second = lib.select(first,gate,z);
            second
        };
        proof imported_literal for choose(x,gate,y,z) -> (out)
            where (gate && x <= -9 && y <= -9 && z <= -9) ensures (out >= core.old(x)) {}
    %%end"#;
    for layout in ["native","wasm-wasip1"] {
        let p=Fixture::new();
        for proof in ["",declaration] {
            p.package("dep",layout,"dev","",&format!("{definition}\n{proof}\n%%end"));
            for flags in [&["--declared-package"][..], &["--declared-package", "--all-errors"]] {
                p.package("",layout,"dev","[dependencies.dep]\npath=\"dep\"",caller);
                assert_terminal(&p.run(flags),0,b"",b"");
                p.package("",layout,"dev","[dependencies.dep]\npath=\"dep\"",&caller.replace("out >=", "out >"));
                let result=p.run(flags);
                let message=String::from_utf8_lossy(&result.stderr);
                assert_eq!(result.status.code(),Some(1),"{result:?}");
                assert!(message.contains("imported_literal") && message.contains("proof obligation failed"),"{message}");
            }
        }
    }
}
