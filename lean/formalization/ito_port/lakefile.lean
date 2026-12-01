import Lake
open Lake DSL

package ito_port

require switching from "../lean"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "5ed2965256430c3649e86755f9576b54eca72435"

lean_lib KolmogorovExtension4

lean_lib BrownianMotion where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`weak.linter.flexible, true⟩,
    ⟨`weak.linter.mathlibStandardSet, true⟩,
    ⟨`linter.style.header, false⟩
  ]

lean_lib MathFin where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib ItoPort
