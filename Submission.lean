import GoldenWindow

/-!
# Submission (MathDB): the golden-window conjecture, for the survivor set `S`

Paper: Takuya Nemoto, *Resolution of the Golden-Window Conjecture and
Related Results on β-Transformations with a Hole and on the
Trinity-Infinity Series II Game*, 18 November 2026,
Figshare DOI 10.6084/m9.figshare.35050300.  The formalisation is in
`lean/` of this repository; `lean/README.md` says what it proves,
what it assumes and what it leaves out.

The problem is about the set `Tδ` of pure-strategy equilibrium
payoffs on one edge, for `1/φ < δ < 2/3`: Lebesgue measure zero,
and a dimension in `(0,1)` that is continuous, non-decreasing and
runs from `0` to `1` across the window.  The paper reduces `Tδ` to
the survivor set `S = survivorS δ` of a β-transformation with a hole
(`Tδ` lies in two affine images of `S` and contains one), so `Tδ`
and `S` have the same null status and the same dimension.  That step
is in the paper only: `Tδ` is not defined here, and every statement
below is about `S`.

What is assumed, as explicit axioms (`#print axioms` at the end,
fixed by `#guard_msgs`, so the build fails if they change):

* `known_lu_steiner_zou_dimension_formula`: a special case of
  Lu–Steiner–Zou (Theorem 1.2 with Lemma 2.7, and Proposition 2.5);
  the paper gives an elementary proof and credits the statement to
  them.  `measure_zero` and `dim_mem_Ioo` below rest on it alone.
* `zStar_spec`: the root of `Gδ(z) = 1` in `(0,1)` that defines
  `z*(δ)` exists.  `dim_along_curve` uses it as received;
  `GoldenWindow.Defense.zStar_spec_of_dimension_formula` proves the
  same statement from the dimension formula, so it adds no
  assumption beyond that one.

`dim_along_curve` is the new part (Theorem 3.2(3) of the paper):
strict monotonicity, continuity and the two end limits of
`δ ↦ dim δ` on the window, where
`dim δ = (dimH (survivorS δ)).toReal` (`dimH (survivorS δ)` is never
`⊤`: `GoldenWindow.Defense.dimH_survivorS_ne_top`).
-/

open Filter Topology MeasureTheory

namespace GoldenWindowSubmission

open GoldenWindow

/-- Measure zero (Theorem 3.1), derived from the dimension-formula
axiom: `dimH S < 1` (`GoldenWindow.Defense.measure_zero_of_dimension_formula`). -/
theorem measure_zero {δ : ℝ} (hδ : δ ∈ window) :
    volume (survivorS δ) = 0 :=
  Defense.measure_zero_of_dimension_formula hδ

/-- The dimension lies in `(0,1)` (Theorem 3.2(1)(2)).  Assumed:
part of the axiom `known_lu_steiner_zou_dimension_formula`, a known
result. -/
theorem dim_mem_Ioo {δ : ℝ} (hδ : δ ∈ window) :
    dim δ ∈ Set.Ioo 0 1 :=
  (known_lu_steiner_zou_dimension_formula hδ).2.2.1

/-- Theorem 3.2(3), the new part: on the window `1/φ < δ < 2/3`,
`δ ↦ dim δ` is strictly increasing (in particular non-decreasing)
and continuous, with limit `0` at `1/φ` and limit `1` at `2/3`.
Proved (`theorem_3_2_3_along_curve`); it depends on the axioms
`zStar_spec` and `known_lu_steiner_zou_dimension_formula`. -/
theorem dim_along_curve :
    StrictMonoOn dim window
      ∧ ContinuousOn dim window
      ∧ Tendsto dim (𝓝[>] (1 / φ)) (𝓝 0)
      ∧ Tendsto dim (𝓝[<] (2 / 3 : ℝ)) (𝓝 1) :=
  theorem_3_2_3_along_curve

end GoldenWindowSubmission

/--
info: 'GoldenWindowSubmission.measure_zero' depends on axioms: [propext,
 Classical.choice,
 GoldenWindow.known_lu_steiner_zou_dimension_formula,
 Quot.sound]
-/
#guard_msgs in
#print axioms GoldenWindowSubmission.measure_zero

/--
info: 'GoldenWindowSubmission.dim_mem_Ioo' depends on axioms: [propext,
 Classical.choice,
 GoldenWindow.known_lu_steiner_zou_dimension_formula,
 Quot.sound]
-/
#guard_msgs in
#print axioms GoldenWindowSubmission.dim_mem_Ioo

/--
info: 'GoldenWindowSubmission.dim_along_curve' depends on axioms: [propext,
 Classical.choice,
 GoldenWindow.known_lu_steiner_zou_dimension_formula,
 GoldenWindow.zStar_spec,
 Quot.sound]
-/
#guard_msgs in
#print axioms GoldenWindowSubmission.dim_along_curve
