//! Configured compile-time parameter inputs. This does not evaluate a default
//! or assign a Wosy type to TOML/CLI data; that belongs to canonical Prepare.
use std::collections::{BTreeMap, BTreeSet};
use toml_edit::{Item, Table};

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize)]
pub enum ConfiguredValue {
    /// The parser/producer uses this authored representation in its real type
    /// context; for example CLI '01' must not be normalized by the resolver.
    Override(String),
    String(String),
    Bool(bool),
    Integer(i64),
    FloatLiteral(String),
    Array(Vec<ConfiguredValue>),
}

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize)]
pub struct Parameters {
    values: BTreeMap<String, ConfiguredValue>,
    dependencies: BTreeSet<String>,
}

impl Parameters {
    pub(crate) fn load(
        manifest: &Table, target: &Table, profile: &Table, overrides: &BTreeMap<String, String>,
        dependencies: impl IntoIterator<Item = String>,
    ) -> Result<Self, String> {
        let mut values = BTreeMap::new();
        for layer in [manifest, target, profile] {
            let Some(rows) = layer.get("params") else { continue; };
            let rows = rows.as_table_like().ok_or_else(|| "params must be a table".to_owned())?;
            for (name, item) in rows.iter() {
                validate_name(name)?;
                let value = item.as_value().ok_or_else(|| format!("parameter {name} must provide a value"))?;
                values.insert(name.to_owned(), value_of(name, value)?);
            }
        }
        for (name, value) in overrides {
            validate_name(name)?;
            values.insert(name.clone(), ConfiguredValue::Override(value.clone()));
        }
        Ok(Self { values, dependencies: dependencies.into_iter().collect() })
    }

    /// A read has one package owner. Names are relative to that owner,
    /// and a dependency cannot peek at the consumer or at a sibling package.
    pub fn lookup(&self, dependency: Option<&str>, name: &str) -> Result<Option<&ConfiguredValue>, String> {
        validate_name(name)?;
        if let Some(owner) = dependency {
            if !self.dependencies.contains(owner) {
                return Err(format!("no resolved package owns compile-time parameters for {owner}"));
            }
            return Ok(self.values.get(&format!("{owner}.{name}")));
        }
        if name.split_once('.').is_some_and(|(owner, _)| self.dependencies.contains(owner)) {
            return Ok(None);
        }
        Ok(self.values.get(name))
    }
}

fn validate_name(name: &str) -> Result<(), String> {
    if name.split('.').any(|part| part.is_empty() || part.chars().any(char::is_whitespace)) {
        return Err("compile-time parameter name must contain nonempty dotted components".into());
    }
    Ok(())
}

fn value_of(name: &str, value: &toml_edit::Value) -> Result<ConfiguredValue, String> {
    use toml_edit::Value;
    Ok(match value {
        Value::String(text) => ConfiguredValue::String(text.value().clone()),
        Value::Boolean(boolean) => ConfiguredValue::Bool(*boolean.value()),
        Value::Integer(number) => ConfiguredValue::Integer(*number.value()),
        Value::Float(number) if number.value().is_finite() =>
            ConfiguredValue::FloatLiteral(value.to_string().trim().to_owned()),
        Value::Array(array) => ConfiguredValue::Array(array.iter().map(|value| value_of(name, value)).collect::<Result<_, _>>()?),
        _ => return Err(format!("compile-time parameter {name} is not a supported configured scalar or array")),
    })
}

pub(crate) fn profile_table<'a>(target: &'a Table, profile: &str) -> Result<&'a Table, String> {
    target.get("profiles").and_then(Item::as_table).and_then(|profiles| profiles.get(profile))
        .and_then(Item::as_table).ok_or_else(|| format!("missing compile-time parameter profile {profile}"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn configured_parameters_distinguish_raw_override_type_and_package_owner() {
        let source = toml_edit::ImDocument::parse(r#"
[params]
limit = 18
"std.test.mode" = "runtime"
[targets.app.params]
limit = 12
[targets.app.profiles.dev.params]
limit = 6
"std.test.mode" = "collect"
"#).unwrap();
        let target = source["targets"]["app"].as_table().unwrap();
        let overrides = BTreeMap::from([("limit".to_owned(), "01".to_owned())]);
        let parameters = Parameters::load(source.as_table(), target, profile_table(target, "dev").unwrap(),
            &overrides, ["std".to_owned(), "other".to_owned()]).unwrap();
        assert_eq!(parameters.lookup(None, "limit").unwrap(), Some(&ConfiguredValue::Override("01".into())));
        assert_eq!(parameters.lookup(Some("std"), "test.mode").unwrap(), Some(&ConfiguredValue::String("collect".into())));
        assert_eq!(parameters.lookup(Some("other"), "std.test.mode").unwrap(), None);
        assert_eq!(parameters.lookup(None, "std.test.mode").unwrap(), None);
    }
}
