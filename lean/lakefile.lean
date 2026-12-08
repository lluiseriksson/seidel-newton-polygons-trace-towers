import Lake
open Lake DSL

package «SeidelNewton» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «SeidelNewton» where
  roots := #[`SeidelNewton]
