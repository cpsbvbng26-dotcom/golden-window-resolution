import GoldenWindow

/-!
# Audit of the axioms

Run with `lake env lean Audit.lean` after `lake build`.  It fails
(an error, non-zero exit) when

* some declaration under `GoldenWindow` depends on `sorryAx`;
* the declared axioms are not exactly the four known results below;
* the main theorem `theorem_3_2_3_along_curve` depends on an axiom
  other than the three standard ones, `zStar_spec` and the
  dimension formula.

The four axioms are known results (Lu–Steiner–Zou and the reduction
`S = δ⁻¹K`), stated as axioms so that `#print axioms` shows them.
-/

open Lean Elab Command

/-- The axioms this formalisation declares, all known results. -/
def expectedDeclared : List Name :=
  [`GoldenWindow.survivorS_eq_image_survivorK,
   `GoldenWindow.zStar_spec,
   `GoldenWindow.known_lu_steiner_zou_measure_zero,
   `GoldenWindow.known_lu_steiner_zou_dimension_formula]

/-- What the main theorem may depend on. -/
def allowedMain : List Name :=
  [`propext, `Classical.choice, `Quot.sound,
   `GoldenWindow.zStar_spec,
   `GoldenWindow.known_lu_steiner_zou_dimension_formula]

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut n := 0
  let mut withSorry : Array Name := #[]
  let mut declared : Array Name := #[]
  for (c, ci) in env.constants.toList do
    if (`GoldenWindow).isPrefixOf c && !c.isInternal then
      n := n + 1
      if let .axiomInfo _ := ci then declared := declared.push c
      let axs ← liftCoreM (Lean.collectAxioms c)
      if axs.contains ``sorryAx then withSorry := withSorry.push c
  if !withSorry.isEmpty then
    throwError m!"sorryAx in {withSorry}"
  let sameSet := declared.all (expectedDeclared.contains ·)
    && expectedDeclared.all (declared.contains ·)
  if !sameSet then
    throwError m!"declared axioms {declared}, expected {expectedDeclared}"
  let mainAx ← liftCoreM
    (Lean.collectAxioms `GoldenWindow.theorem_3_2_3_along_curve)
  let extra := mainAx.filter (fun a => !allowedMain.contains a)
  if !extra.isEmpty then
    throwError m!"the main theorem depends on {extra}"
  logInfo m!"{n} declarations, none with sorryAx; declared axioms: {declared}; the main theorem depends on {mainAx}"
