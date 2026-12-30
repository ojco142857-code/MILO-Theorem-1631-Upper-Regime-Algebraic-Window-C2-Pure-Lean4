import Lake
open Lake DSL

package «Teorema1631Ventana» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema1631Ventana»

lean_lib «Teorema1631VentanaVerificado»
