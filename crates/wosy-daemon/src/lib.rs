//! Canonical daemon-side compiler graph. Database access remains internal to the daemon.
#![forbid(unsafe_code)]

pub mod graph;

#[cfg(feature = "compiler-kernel")]
pub mod semantic;

#[cfg(unix)]
pub mod transport;

#[cfg(feature = "compiler-kernel")]
pub mod prepare;

pub mod artifact;

pub mod comptime;

pub mod resources;

pub mod source_revision;

pub mod projection;

#[cfg(feature = "compiler-kernel")]
pub mod session;

pub mod local;

pub mod partition;

#[cfg(feature = "compiler-kernel")]
pub mod canonical_build;

#[cfg(feature = "compiler-kernel")]
pub mod project_route;

pub mod witness;

#[cfg(feature = "compiler-kernel")]
pub mod canonical_check;

#[cfg(all(unix, feature = "compiler-kernel"))]
pub mod unix_host;

#[cfg(feature = "compiler-kernel")]
pub mod project_session;

#[cfg(feature = "compiler-kernel")]
pub mod source_metadata;
