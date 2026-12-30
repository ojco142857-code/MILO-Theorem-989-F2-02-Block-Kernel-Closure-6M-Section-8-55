import Lake
open Lake DSL

package teorema_989_f2_02 where
  leanOptions := #[]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib Teorema989F202 where
  roots := #[`Teorema989F202]

lean_lib Teorema989F202Verificado where
  roots := #[`Teorema989F202Verificado]
