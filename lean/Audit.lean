import GoldenWindow

/-!
# Audit of the axioms

Run with `lake env lean Audit.lean` after `lake build`.  It fails
(an error, non-zero exit) when

* some declaration under `GoldenWindow` depends on `sorryAx`;
* the declared axioms are not exactly the four in `expectedDeclared`;
* a theorem named in the table of `lean/README.md` depends on other
  axioms of this formalisation than the ones listed for it in
  `expectedDeps` below (the three standard axioms `propext`,
  `Classical.choice` and `Quot.sound` are not listed).

None of the four axioms is a new result of the paper.  Two are
special cases of Lu–Steiner–Zou, one is the change of variables
`S = δ⁻¹K` of §2.2, and one is the defining property of `z*(δ)` of
§2.3.  They are stated as axioms so that `#print axioms` shows them.
-/

open Lean Elab Command

/-- The axioms this formalisation declares. -/
def expectedDeclared : List Name :=
  [`GoldenWindow.survivorS_eq_image_survivorK,
   `GoldenWindow.zStar_spec,
   `GoldenWindow.known_lu_steiner_zou_measure_zero,
   `GoldenWindow.known_lu_steiner_zou_dimension_formula]

/-- For each theorem named in `lean/README.md`, the axioms of this
formalisation it depends on (`zStar` = `zStar_spec`, `dim` =
`known_lu_steiner_zou_dimension_formula`). -/
def expectedDeps : List (Name × List Name) :=
  [(`GoldenWindow.theorem_3_2_3_along_curve, [`dim, `zStar]),
   (`GoldenWindow.theoremA_one, [`dim, `zStar]),
   (`GoldenWindow.theoremA_two, []),
   (`GoldenWindow.theoremA_two_three, [`dim, `zStar]),
   (`GoldenWindow.AStar_eq_returnSet, []),
   (`GoldenWindow.tsum_pow_AStar, []),
   (`GoldenWindow.M_pos, []),
   (`GoldenWindow.C_pos, []),
   (`GoldenWindow.M_eq_tsum_betaTransform, []),
   (`GoldenWindow.theoremB, [`dim, `zStar]),
   (`GoldenWindow.isOpen_plateauU, []),
   (`GoldenWindow.theoremC1_component, [`zStar]),
   (`GoldenWindow.theoremC2, [`dim, `zStar]),
   (`GoldenWindow.theoremC3_proved_part, [`zStar]),
   (`GoldenWindow.hasDerivAt_h_eq_zero_ae, [`dim, `zStar]),
   (`GoldenWindow.theoremC4_unconditional, [`dim, `zStar]),
   (`GoldenWindow.theoremC5_unconditional, [`dim, `zStar]),
   (`GoldenWindow.TheoremD.theoremD, []),
   (`GoldenWindow.Defense.dimH_survivorS_ne_top, []),
   (`GoldenWindow.Defense.zStar_spec_of_dimension_formula, [`dim]),
   (`GoldenWindow.Defense.measure_zero_of_dimension_formula, [`dim]),
   (`GoldenWindow.Defense.dimH_eq_and_null_of_affine_sandwich, [])]

/-- The short names used in `expectedDeps`. -/
def shortName (a : Name) : Name :=
  if a == `GoldenWindow.zStar_spec then `zStar
  else if a == `GoldenWindow.known_lu_steiner_zou_dimension_formula then `dim
  else if a == `GoldenWindow.known_lu_steiner_zou_measure_zero then `measureZero
  else if a == `GoldenWindow.survivorS_eq_image_survivorK then `reduction
  else a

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
  for (c, want) in expectedDeps do
    if !env.contains c then
      throwError m!"{c} is not declared"
    let axs ← liftCoreM (Lean.collectAxioms c)
    let std := [`propext, `Classical.choice, `Quot.sound]
    let got := (axs.filter (fun a => !std.contains a)).toList.map shortName
    let same := got.all (want.contains ·) && want.all (got.contains ·)
    if !same then
      throwError m!"{c} depends on {got}, expected {want}"
  logInfo m!"{n} declarations, none with sorryAx; declared axioms: {declared}; the {expectedDeps.length} theorems of the README depend on the axioms listed for them"
