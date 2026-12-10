//! Select dependency primary targets from the consuming project's installed
//! resolution. A dependency is not reopened as a new independent package lock.
use crate::{compilation_selection::Selection, PackageRelativePath, ResolvedPackage, TargetLayout};
use std::path::Path;
use toml_edit::{Table, Item};

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize)]
pub struct PrimaryCheck {
    pub package: [u8; 32],
    pub binding: String,
    pub manifest: [u8; 32],
    pub target: String,
    pub profile: String,
    /// Exact language-level artifact name from this dependency's primary manifest.
    pub main_artifact_name: String,
    pub entry: PackageRelativePath,
    pub target_layout: TargetLayout,
    pub dependencies: Vec<String>,
    pub parameters: crate::compile_parameters::Parameters,
}

impl PrimaryCheck {
    /// Keeps the current lock, exact patch selection and package binding
    /// already resolved by PackageManager, including transitive packages.
    /// Errors cannot turn into a silently omitted dependency Check.
    pub fn from_selection(selected: &Selection) -> Result<Vec<Self>, String> {
        selected.configuration.resolved_packages.keys().map(|binding| Self::selected(selected, binding)).collect()
    }

    pub fn selected(selected: &Selection, binding: &str) -> Result<Self, String> {
        let error = |message: String| format!("Check dependency {binding}: {message}");
        let package = selected.configuration.resolved_packages.get(binding)
            .ok_or_else(|| error("not in the consuming project's resolution".into()))?;
        let source = selected.package_sources.get(&(package.identity.project.clone(), binding.to_owned()))
            .copied().ok_or_else(|| error("missing selected package address".into()))?;
        let manifest = manifest(package).map_err(error)?;
        let doc = toml_edit::ImDocument::parse(manifest).map_err(|cause| error(cause.to_string()))?;
        primary(binding, source, doc.as_table(), *blake3::hash(doc.raw().as_bytes()).as_bytes(),
            package.dependencies.clone()).map_err(error)
    }

    /// The independent Check may observe only this actual package closure.
    /// It does not expose arbitrary consuming-project or sibling sources.
    pub fn namespace_packages(&self, installed: &std::collections::BTreeMap<String, ResolvedPackage>)
        -> Result<std::collections::BTreeMap<String, ResolvedPackage>, String>
    {
        let mut pending = vec![self.binding.as_str()];
        let mut selected = std::collections::BTreeMap::new();
        while let Some(binding) = pending.pop() {
            if selected.contains_key(binding) { continue; }
            let resolved = installed.get(binding).ok_or_else(|| format!(
                "Check dependency {} has unresolved package {binding}", self.binding))?;
            pending.extend(resolved.dependencies.iter().map(String::as_str));
            selected.insert(binding.to_owned(), resolved.clone());
        }
        Ok(selected)
    }

}

pub(crate) fn manifest(package: &ResolvedPackage) -> Result<String, String> {
    let path = Path::new("wosy.toml");
    if let Some(checkout) = &package.git_checkout {
        checkout.read_text(path)?.ok_or_else(|| "selected patched checkout has no package manifest".into())
    } else {
        std::fs::read_to_string(package.project_root.join(path)).map_err(|error| error.to_string())
    }
}

fn primary(binding: &str, address: [u8; 32], document: &Table, manifest: [u8; 32], dependencies: Vec<String>)
    -> Result<PrimaryCheck, String>
{
    let table = |key: &str| document.get(key).and_then(Item::as_table).ok_or_else(|| format!("missing table {key}"));
    let target = crate::scalar_string(table("package")?, "default_target")?;
    let selected = table("targets")?.get(&target).and_then(Item::as_table)
        .ok_or_else(|| format!("missing primary target {target}"))?;
    let profile = crate::scalar_string(selected, "default_profile")?;
    let entry = PackageRelativePath::source_file(crate::scalar_string(selected, "root")?.into())?;
    let profiles = crate::parse_target_profiles(selected.get("profiles"))?;
    let artifacts = crate::parse_artifacts(selected.get("artifacts"))?;
    let main = &profiles.get(&profile).ok_or_else(|| format!("missing primary profile {profile}"))?.main_artifact;
    let artifact = artifacts.get(main)
        .ok_or_else(|| format!("missing artifact {main} for primary profile {profile}"))?;
    let target_layout = artifact.profiles.get(&profile)
        .ok_or_else(|| format!("missing profile {profile} for artifact {main}"))?.target_layout()?;
    let main_artifact_name = artifact.artifact.clone();
    let parameters = crate::compile_parameters::Parameters::load(document, selected,
        crate::compile_parameters::profile_table(selected, &profile)?, &Default::default(),
        dependencies.iter().cloned())?;
    Ok(PrimaryCheck { package: address, binding: binding.to_owned(), manifest, target, profile,
        main_artifact_name, entry, target_layout, dependencies, parameters })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dependency_primary_target_uses_own_layout_and_entry_not_the_consumer_profile() {
        // The checked-in std package is a concrete dependency with a WASI
        // primary target and ordinary co-located source.
        let manifest = include_str!("../../../stdlib/wosy.toml");
        let doc = toml_edit::ImDocument::parse(manifest).unwrap();
        let digest = *blake3::hash(manifest.as_bytes()).as_bytes();
        let check = primary("standard", [7; 32], doc.as_table(), digest, vec![]).unwrap();
        assert_eq!(check.binding, "standard");
        assert_eq!(check.package, [7; 32]);
        assert_eq!(check.manifest, digest);
        assert_eq!(check.target, "smoke");
        assert_eq!(check.profile, "dev");
        assert_eq!(check.main_artifact_name, "Main");
        assert_eq!(check.entry.as_path(), Path::new("tests/smoke.w"));
        assert_eq!(check.target_layout.pointer_size, 4);
        let profile = crate::compilation_selection::Selection::dependency_profile_identity;
        let first = profile([1; 32], &check).unwrap();
        assert_eq!(first, profile([1; 32], &check).unwrap());
        assert_ne!(first, profile([2; 32], &check).unwrap());
        let changed = primary("standard", [7; 32], doc.as_table(), [9; 32], vec![]).unwrap();
        assert_ne!(first, profile([1; 32], &changed).unwrap());
    }
}
