import GoldenWindow

/-!
# Submission: the golden-window conjecture (MathDB)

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

What is assumed, as explicit axioms (`#print axioms` at the end):

* `known_lu_steiner_zou_measure_zero` and
  `known_lu_steiner_zou_dimension_formula`: special cases of
  Lu–Steiner–Zou (Theorem 1.2 with Lemma 2.7, and Proposition 2.5);
  the paper gives elementary proofs and credits the statements to them.
* `zStar_spec`: the root of `Gδ(z) = 1` in `(0,1)` that defines
  `z*(δ)` exists.

What is proved without further assumptions: strict monotonicity,
continuity and the two end limits of `δ ↦ dim δ` on the window
(Theorem 3.2(3) of the paper, its new part), where
`dim δ = (dimH (survivorS δ)).toReal`.
-/

open Filter Topology MeasureTheory

namespace GoldenWindowSubmission

open GoldenWindow

/-- Measure zero (Theorem 3.1).  Assumed: this is the axiom
`known_lu_steiner_zou_measure_zero`, a known result. -/
theorem measure_zero {δ : ℝ} (hδ : δ ∈ window) :
    volume (survivorS δ) = 0 :=
  known_lu_steiner_zou_measure_zero hδ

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

#print axioms GoldenWindowSubmission.measure_zero
#print axioms GoldenWindowSubmission.dim_mem_Ioo
#print axioms GoldenWindowSubmission.dim_along_curve
