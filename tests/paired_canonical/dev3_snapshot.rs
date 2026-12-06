// Integration fixture only: compiled inside a temporary copy of the pinned Dev3 CLI.
// It exposes exactly the existing Check loader's graph/text pair, and runs no evaluator.
pub(super) fn emit(root: &std::path::Path, target: &str, profile: &str) -> Result<(), String> {
    use wosy_project::{ProjectConfiguration, ProjectContext};
    let (cfg, manifest) = ProjectConfiguration::load_with_manifest(root)?;
    let project = ProjectContext::from_manifest(root, target, manifest.as_table())?;
    let (_, _, artifact, _) = cfg.artifact_profile(target, profile)?;
    let layout = artifact.target_layout()?;
    let input = super::load_canonical_project_inputs(root, &project, &cfg,
        super::CanonicalLoadPurpose::LocalProofs).map_err(|e| e.report("canonical graph"))?;
    let ordered_texts = input.graph.nodes.iter().map(|n| input.texts.get(&n.source)
        .ok_or_else(|| format!("missing selected source: {:?}", n.source))).collect::<Result<Vec<_>, _>>()?;
    serde_json::to_writer(std::io::stdout().lock(), &(input.graph, ordered_texts, target, profile, layout, project.comment_categories))
        .map_err(|e| e.to_string())
}
