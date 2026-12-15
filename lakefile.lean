import Lake
open Lake DSL

-- The Lean project of lean/, built from the root so that Submission.lean
-- can sit at the root (MathDB's "Lean proof on GitHub" field asks for it).
-- lean/lakefile.lean builds the same files from inside lean/.
package «lean-golden-window» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.15.0"

@[default_target]
lean_lib GoldenWindow where
  srcDir := "lean"

@[default_target]
lean_lib Submission where
