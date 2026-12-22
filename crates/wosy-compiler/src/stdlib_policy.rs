//! Effective standard-library source inputs. Source selection is not
//! tied to a backend; Prepare and Check need the same resolved revision.
/// Source and identity of a policy module from the project's resolved `std`.
pub struct StdlibPolicySource {
    pub identity: wosy_syntax::SourceIdentity,
    pub text: String,
    pub comment_categories: Vec<String>,
    pub used: std::sync::atomic::AtomicBool,
}

#[derive(Clone, Copy, Default)]
pub struct ResolvedStdlibPolicies<'a> {
    pub checked_access: Option<&'a StdlibPolicySource>,
    pub integer_modes: Option<&'a StdlibPolicySource>,
}
