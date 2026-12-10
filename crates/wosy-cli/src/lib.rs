//! Client-side connections for the compiler daemon.

#[cfg(unix)]
pub mod daemon_client;

pub mod cst_store;

pub mod source_plan;

#[cfg(unix)]
pub mod retention;

#[cfg(unix)]
pub mod incremental_session;

#[cfg(unix)]
pub mod workspace_observer;

pub mod artifact_selection;

pub mod comptime_runner;

#[cfg(unix)]
pub mod incremental_project;

#[cfg(unix)]
pub mod artifact_materialization;

#[cfg(unix)]
pub mod project_sources;

pub mod git_observation;
#[cfg(unix)]
pub mod target_manifest;
