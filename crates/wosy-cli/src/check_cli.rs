//! The Check client consumes the published daemon witness only. Argument
//! handling and authored file planning have no access to the solver.

use clap::Args;
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Component, Path, PathBuf},
};
use wosy_compiler::symbolic::{AuthoredCheckOutput, AuthoredFileContent};

#[derive(Args, Debug)]
pub(crate) struct CheckOptions {
    pub target: Option<String>,
    #[arg(long, default_value = "dev")]
    pub profile: String,
    #[arg(long = "param", value_name = "NAME=VALUE")]
    pub parameter_overrides: Vec<String>,
    #[arg(long)]
    pub main_flow_only: bool,
    #[arg(long)]
    pub dependencies: bool,
}

impl CheckOptions {
    pub fn parameters(&self) -> Result<BTreeMap<String, String>, String> {
        let mut result = BTreeMap::new();
        for assignment in &self.parameter_overrides {
            let (key, value) = assignment.split_once('=')
                .filter(|(key, _)| !key.is_empty() && !key.chars().any(char::is_whitespace))
                .ok_or_else(|| format!("expected --param NAME=VALUE, got {assignment:?}"))?;
            if result.insert(key.to_owned(), value.to_owned()).is_some() {
                return Err(format!("compile-time parameter {key:?} was overridden twice"));
            }
        }
        Ok(result)
    }
}

pub(crate) struct CheckOutput {
    pub stdout: String,
    pub stderr: String,
    pub code: i32,
    pub files: Vec<SelectedOutputFile>,
}

pub(crate) struct SelectedOutputFile {
    /// Append only through a directory-handle based output publisher rooted
    /// at the project's .wosy/outputs/check; never treat this as an OS path.
    pub path: PathBuf,
    pub bytes: Vec<u8>,
}

impl CheckOutput {
    /// Validate the whole published witness before emitting any part of its
    /// output. Canonicalized relative names must be unique; the client
    /// neither writes an implicit witness nor creates files on Check success.
    pub fn from_published(output: AuthoredCheckOutput) -> Result<Self, String> {
        let mut files = Vec::with_capacity(output.files.len());
        let mut selected = BTreeSet::new();
        for file in output.files {
            let source = Path::new(&file.path);
            let path = source.components().map(|part| match part {
                Component::Normal(component) => Ok(component),
                _ => Err(format!("Check output path {:?} is not a relative file", file.path)),
            }).collect::<Result<PathBuf, _>>()?;
            if path.as_os_str().is_empty() || source.file_name().is_none() {
                return Err(format!("Check output path {:?} is not a relative file", file.path));
            }
            let key = if cfg!(windows) {
                path.to_string_lossy().to_lowercase().into()
            } else {
                path.clone()
            };
            if !selected.insert(key) {
                return Err(format!("Check output path {:?} is selected twice", file.path));
            }
            let bytes = match file.content {
                AuthoredFileContent::Text(text) => text.into_bytes(),
                AuthoredFileContent::State(state) =>
                    serde_json::to_vec_pretty(&state).map_err(|error| error.to_string())?,
            };
            files.push(SelectedOutputFile { path, bytes });
        }
        Ok(Self { stdout: output.stdout, stderr: output.stderr, code: output.code, files })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use clap::Parser;
    use wosy_compiler::symbolic::AuthoredFile;

    #[derive(Parser)]
    struct ArgsFixture {
        #[command(flatten)]
        check: CheckOptions,
    }

    #[test]
    fn command_parameters_keep_the_original_typed_language_input() {
        let parsed = ArgsFixture::parse_from([
            "check", "game", "--profile", "release", "--dependencies", "--param", "std.test.mode=replay=a",
        ]).check;
        assert_eq!(parsed.target.as_deref(), Some("game"));
        assert_eq!(parsed.profile, "release");
        assert!(parsed.dependencies);
        assert!(!parsed.main_flow_only);
        assert_eq!(parsed.parameters().unwrap()["std.test.mode"], "replay=a");
    }

    #[test]
    fn only_authored_files_and_exact_output_survive_planning() {
        let output = |paths: &[&str]| AuthoredCheckOutput {
            stdout: "\nexplicit".into(), stderr: "no newline".into(), code: 0,
            files: paths.iter().map(|path| AuthoredFile {
                path: (*path).into(), content: AuthoredFileContent::Text("authored".into()),
            }).collect(),
        };
        let plan = CheckOutput::from_published(output(&["selected/input.txt"])).unwrap();
        assert_eq!((plan.stdout.as_str(), plan.stderr.as_str(), plan.code), ("\nexplicit", "no newline", 0));
        let [file] = plan.files.as_slice() else { panic!("only selected file"); };
        assert_eq!(file.path, Path::new("selected/input.txt"));
        assert_eq!(file.bytes, b"authored");
        assert!(CheckOutput::from_published(output(&["../outside.txt"])).is_err());
        assert!(CheckOutput::from_published(output(&["results//test", "results/test"])).is_err());
        assert!(CheckOutput::from_published(output(&[])).unwrap().files.is_empty());
    }
}
