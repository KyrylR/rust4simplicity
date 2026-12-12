// SPDX-License-Identifier: MIT OR Apache-2.0

use super::{JetEnvironment, JetFailed, Run, init::core::Core};

/// Type alias for the Core jet environment.
#[derive(Default, Debug)]
pub struct CoreEnv {
    _inner: (),
}

impl CoreEnv {
    pub fn new() -> Self {
        Self::default()
    }
}

impl JetEnvironment for CoreEnv {
    type Jet = Core;
}

impl super::Environment for CoreEnv {
    fn with_run<R>(&self, f: impl FnOnce(Run<'_>) -> R) -> Result<R, JetFailed> {
        Ok(f(Run::Core(self)))
    }
}
