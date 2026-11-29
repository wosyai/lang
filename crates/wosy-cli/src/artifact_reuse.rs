//! Identity of a local builder result, independent of the runner configuration.
//! A key identifies inputs; it does not authenticate a daemon or a binary.

use serde::{Deserialize, Serialize};
use wosy_project::BuilderConfig;

/// Root identities from the selected Build projection. These must be taken
/// from the same acknowledged snapshot and artifact variant.
#[derive(Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ArtifactRoots {
    pub package_source: String,
    pub patch_stacks: String,
    pub dependencies: String,
    pub partitioned_ir: String,
    pub comptime_results: Option<String>,
}

/// The configured builder is the same command the client actually invokes.
#[derive(Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ArtifactCodegen {
    pub target: String,
    pub artifact: String,
    pub profile: String,
    pub backend: String,
    pub output: String,
    pub compiler: String,
    pub compiler_image: String,
    pub llvm: String,
    pub builder_name: String,
    pub builder: BuilderConfig,
    pub observed_builder_files: String,
    pub runtime_ir: String,
    pub comptime_parameters: String,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ArtifactKey(blake3::Hash);

impl ArtifactKey {
    pub fn digest(&self) -> &blake3::Hash { &self.0 }
    pub fn from_selected_inputs(
        roots: &ArtifactRoots,
        codegen: &ArtifactCodegen,
    ) -> Result<Self, serde_json::Error> {
        // All fields have a fixed serialization order and no unordered maps.
        let mut hash = blake3::Hasher::new_derive_key("Wosy local artifact key v1");
        serde_json::to_writer(&mut hash, &(roots, codegen))?;
        Ok(Self(hash.finalize()))
    }
}

/// Canonical claim signed by an artifact producer. This wire object does not
/// prove that its inputs were observed, its signature was authorized, or the
/// bytes will stay put. Consumers must use an owned immutable or held handle.
#[derive(Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ArtifactProvenanceClaim {
    key: String,
    roots: ArtifactRoots,
    codegen: ArtifactCodegen,
    binary_blake3: String,
}

impl ArtifactProvenanceClaim {
    pub fn from_build(
        roots: ArtifactRoots,
        codegen: ArtifactCodegen,
        binary: &blake3::Hash,
    ) -> Result<Self, serde_json::Error> {
        let key = ArtifactKey::from_selected_inputs(&roots, &codegen)?;
        Ok(Self {
            key: key.digest().to_hex().to_string(),
            roots,
            codegen,
            binary_blake3: binary.to_hex().to_string(),
        })
    }

    pub fn canonical_bytes(&self) -> Result<Vec<u8>, serde_json::Error> {
        serde_json::to_vec(self)
    }

    /// Compare against independently observed selected inputs and a binary
    /// digest from the same retained bytes the consumer would use. Never
    /// trust candidate-declared roots as evidence of the current projection.
    /// Returned claims are still unsigned: signature verification against
    /// keys read from the exact locked dependency revision is a separate gate.
    pub fn matches_selected(
        bytes: &[u8],
        roots: &ArtifactRoots,
        codegen: &ArtifactCodegen,
        binary: &blake3::Hash,
    ) -> Result<bool, serde_json::Error> {
        let claim: Self = serde_json::from_slice(bytes)?;
        if &claim.roots != roots || &claim.codegen != codegen {
            return Ok(false);
        }
        let expected = ArtifactKey::from_selected_inputs(roots, codegen)?;
        Ok(claim.key.as_str() == expected.digest().to_hex().as_str()
            && claim.binary_blake3.as_str() == binary.to_hex().as_str()
            && bytes == claim.canonical_bytes()?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn roots() -> ArtifactRoots {
        ArtifactRoots {
            package_source: "selected".into(),
            patch_stacks: "patch-stack".into(),
            dependencies: "locked-closure".into(),
            partitioned_ir: "partition".into(),
            comptime_results: Some("evaluated".into()),
        }
    }

    fn codegen() -> ArtifactCodegen {
        ArtifactCodegen {
            target: "application".into(),
            artifact: "display".into(),
            profile: "release".into(),
            backend: "llvm".into(),
            output: "wasm-wasip1".into(),
            compiler: "compiler-abi".into(),
            compiler_image: "compiler-exe".into(),
            llvm: "llvm-image".into(),
            builder_name: "chosen".into(),
            builder: BuilderConfig {
                command: vec!["observed-tool".into()],
                args: vec!["--first".into(), "--second".into()],
                toolchain_identity: "builder-identity".into(),
            },
            observed_builder_files: "builder-observation".into(),
            runtime_ir: "generated-runtime-ir".into(),
            comptime_parameters: "explicit".into(),
        }
    }

    #[test]
    fn provenance_matches_exact_selected_inputs_and_binary_not_candidate_inputs() {
        let roots = roots();
        let mut codegen = codegen();
        let exact_binary = blake3::hash(b"held and observed wasm");
        let mut claim = ArtifactProvenanceClaim::from_build(self::roots(), self::codegen(), &exact_binary).unwrap();
        let encoded = claim.canonical_bytes().unwrap();
        let matches = |raw: &[u8], codegen: &ArtifactCodegen, binary: &blake3::Hash| {
            ArtifactProvenanceClaim::matches_selected(raw, &roots, codegen, binary).unwrap()
        };
        assert!(matches(&encoded, &codegen, &exact_binary));
        assert!(!matches(&encoded, &codegen, &blake3::hash(b"modified executable")));
        assert!(!matches(&[encoded.as_slice(), b"\n"].concat(), &codegen, &exact_binary));

        codegen.builder.args.swap(0, 1);
        assert!(!matches(&encoded, &codegen, &exact_binary));
        codegen.builder.args.swap(0, 1);
        claim.roots.patch_stacks.push_str("-other");
        assert!(!matches(&claim.canonical_bytes().unwrap(), &codegen, &exact_binary));
        claim.roots.patch_stacks = roots.patch_stacks.clone();
        claim.key = blake3::hash(b"alternate IR").to_hex().to_string();
        assert!(!matches(&claim.canonical_bytes().unwrap(), &codegen, &exact_binary));

        let extra = [b"{\"unexpected\":1,".as_slice(), &encoded[1..]].concat();
        assert!(ArtifactProvenanceClaim::matches_selected(&extra, &roots, &codegen, &exact_binary).is_err());
    }

    #[test]
    fn streamed_artifact_key_is_byte_compatible_with_v1_owned_encoding() {
        let (roots, codegen) = (roots(), codegen());
        let old = blake3::Hasher::new_derive_key("Wosy local artifact key v1")
            .update(&serde_json::to_vec(&(&roots, &codegen)).unwrap())
            .finalize();
        assert_eq!(ArtifactKey::from_selected_inputs(&roots, &codegen).unwrap().digest(), &old);
    }
}
