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
    pub entry: PackageRelativePath,
    pub target_layout: TargetLayout,
    pub dependencies: Vec<String>,
}

impl PrimaryCheck {
    /// Keeps the current lock, exact patch selection and package binding
    /// already resolved by PackageManager, including transitive packages.
    /// Errors cannot turn into a silently omitted dependency Check.
    pub fn from_selection(selected: &Selection) -> Result<Vec<Self>, String> {
        selected.configuration.resolved_packages.iter().map(|(binding, package)| {
            let source = selected.package_sources.get(&(package.identity.project.clone(), binding.clone()))
                .copied().ok_or_else(|| format!("Check dependency {binding}: missing selected package address"))?;
            let manifest = manifest(package).map_err(|message| format!("Check dependency {binding}: {message}"))?;
            let doc = toml_edit::ImDocument::parse(manifest).map_err(|error| error.to_string())?;
            primary(binding, source, doc.as_table(), *blake3::hash(doc.raw().as_bytes()).as_bytes(), package.dependencies.clone())
                .map_err(|message| format!("Check dependency {binding}: {message}"))
        }).collect()
    }
}

fn manifest(package: &ResolvedPackage) -> Result<String, String> {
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
    let artifact = artifacts.get(main).and_then(|artifact| artifact.profiles.get(&profile))
        .ok_or_else(|| format!("missing artifact {main} for primary profile {profile}"))?;
    let target_layout = artifact.target_layout()?;
    Ok(PrimaryCheck { package: address, binding: binding.to_owned(), manifest, target, profile, entry, target_layout, dependencies })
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
        assert_eq!(check.entry.as_path(), Path::new("tests/smoke.w"));
        assert_eq!(check.target_layout.pointer_size, 4);
    }
}
