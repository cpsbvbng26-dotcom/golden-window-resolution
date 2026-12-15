import GoldenWindow.Basic

/-!
# Answers to points of attack (2026-12-15)

Written with Claude Code (Anthropic) after the formalisation of
stages 1–9 was received.  Each theorem answers a point a sceptical
reader could raise against the trust chain of `GoldenWindow.Basic`.
No new axioms; `lean/Audit.lean` checks the dependencies.

1. `dim δ` is `(dimH (survivorS δ)).toReal`.  If `dimH` were `⊤`,
   `toReal` would silently give `0`.  `dimH_survivorS_ne_top` shows
   that this never happens, for every `δ`: the set lies in `ℝ`,
   whose dimension is `1`.
2. `zStar_spec` and `known_lu_steiner_zou_measure_zero` are stated
   as axioms.  `zStar_spec_of_dimension_formula` and
   `measure_zero_of_dimension_formula` prove the same statements from
   the dimension-formula axiom alone (the root is `z = δ ^ dim δ`;
   `dimH S < 1` makes `S` null), so neither adds anything that the
   dimension formula does not already give.  The axioms are kept as
   received, so `#print axioms` still lists them.
3. The conjecture is about the payoff set `Tδ`, which is not defined
   here; the paper puts `Tδ` between affine images of `S`.
   `dimH_eq_and_null_of_affine_sandwich` proves the transfer step:
   any set squeezed between affine images of `S`
   has the dimension of `S`, and is null when `S` is.  What remains
   outside Lean is only the two inclusions for `Tδ` themselves.
-/

open Set MeasureTheory

namespace GoldenWindow

namespace Defense

/-- Every subset of `ℝ` has Hausdorff dimension at most `1`; in
particular `survivorS δ`, for every `δ`. -/
theorem dimH_survivorS_le_one (δ : ℝ) : dimH (survivorS δ) ≤ 1 :=
  (dimH_mono (subset_univ _)).trans_eq Real.dimH_univ

/-- `dimH (survivorS δ)` is never `⊤`, so `dim δ` (its `toReal`)
loses nothing. -/
theorem dimH_survivorS_ne_top (δ : ℝ) : dimH (survivorS δ) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (dimH_survivorS_le_one δ)

/-- `dim δ` is exactly the Hausdorff dimension, read back in `ℝ≥0∞`. -/
theorem ofReal_dim (δ : ℝ) : ENNReal.ofReal (dim δ) = dimH (survivorS δ) :=
  ENNReal.ofReal_toReal (dimH_survivorS_ne_top δ)

/-- The dimension-formula axiom alone gives a root of `Gδ = 1` in
`(0,1)`: `z = δ ^ dim δ`. -/
theorem exists_root_of_dimension_formula {δ : ℝ} (hδ : δ ∈ window) :
    ∃ z ∈ Ioo (0 : ℝ) 1, G δ z = 1 := by
  obtain ⟨-, -, hdim, hsum, -⟩ := known_lu_steiner_zou_dimension_formula hδ
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  refine ⟨δ ^ dim δ, ⟨Real.rpow_pos_of_pos hδ0 _,
    Real.rpow_lt_one hδ0.le hδ1 hdim.1⟩, ?_⟩
  unfold G
  rw [← hsum]
  congr 1
  ext n
  rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0.le, mul_comm]

/-- `zStar_spec`, proved from the dimension-formula axiom (without
the axiom `zStar_spec`). -/
theorem zStar_spec_of_dimension_formula {δ : ℝ} (hδ : δ ∈ window) :
    zStar δ ∈ Ioo 0 1 ∧ G δ (zStar δ) = 1 := by
  have hex := exists_root_of_dimension_formula hδ
  simp only [zStar, dif_pos hex]
  exact Classical.choose_spec hex

/-- `known_lu_steiner_zou_measure_zero`, proved from the
dimension-formula axiom (without the axiom itself): `dimH S < 1`,
so the `1`-dimensional Hausdorff measure of `S`, which is Lebesgue
measure on `ℝ`, vanishes. -/
theorem measure_zero_of_dimension_formula {δ : ℝ} (hδ : δ ∈ window) :
    volume (survivorS δ) = 0 := by
  obtain ⟨-, hlt, -⟩ := known_lu_steiner_zou_dimension_formula hδ
  have hdim : dimH (survivorS δ) < ((1 : NNReal) : ENNReal) := by
    rw [← ofReal_dim, ENNReal.coe_one, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hlt
  have h0 := hausdorffMeasure_of_dimH_lt hdim
  rw [NNReal.coe_one, hausdorffMeasure_real] at h0
  exact h0

/-- The affine map `x ↦ a x + b` is Lipschitz with constant `|a|`. -/
theorem lipschitzWith_affine (a b : ℝ) :
    LipschitzWith ‖a‖₊ (fun x : ℝ => a * x + b) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simp only [Real.dist_eq, coe_nnnorm, Real.norm_eq_abs]
    rw [show a * x + b - (a * y + b) = a * (x - y) by ring, abs_mul]

/-- For `a ≠ 0`, `x ↦ a x + b` is antilipschitz with constant `|a|⁻¹`. -/
theorem antilipschitzWith_affine {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    AntilipschitzWith ‖a‖₊⁻¹ (fun x : ℝ => a * x + b) :=
  AntilipschitzWith.of_le_mul_dist fun x y => by
    have hpos : 0 < |a| := abs_pos.2 ha
    simp only [Real.dist_eq, NNReal.coe_inv, coe_nnnorm, Real.norm_eq_abs]
    rw [show a * x + b - (a * y + b) = a * (x - y) by ring, abs_mul,
      ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- The transfer step from `S` to a set `T` squeezed between affine
images of `S`: `T` lies in the union of two affine images (any
slopes) and contains an affine image with non-zero slope.  Then `T`
has the Hausdorff dimension of `S`, and `T` is Lebesgue-null when
`S` is. -/
theorem dimH_eq_and_null_of_affine_sandwich {S T : Set ℝ}
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (ha₃ : a₃ ≠ 0)
    (hsub : T ⊆ (fun x => a₁ * x + b₁) '' S ∪ (fun x => a₂ * x + b₂) '' S)
    (hsup : (fun x => a₃ * x + b₃) '' S ⊆ T) :
    dimH T = dimH S ∧ (volume S = 0 → volume T = 0) := by
  refine ⟨le_antisymm ?_ ?_, fun hS => ?_⟩
  · calc dimH T ≤ dimH ((fun x => a₁ * x + b₁) '' S ∪ (fun x => a₂ * x + b₂) '' S) :=
          dimH_mono hsub
      _ = max (dimH ((fun x => a₁ * x + b₁) '' S)) (dimH ((fun x => a₂ * x + b₂) '' S)) :=
          dimH_union _ _
      _ ≤ dimH S := max_le ((lipschitzWith_affine a₁ b₁).dimH_image_le S)
          ((lipschitzWith_affine a₂ b₂).dimH_image_le S)
  · calc dimH S ≤ dimH ((fun x => a₃ * x + b₃) '' S) :=
          (antilipschitzWith_affine ha₃ b₃).le_dimH_image S
      _ ≤ dimH T := dimH_mono hsup
  · rw [← hausdorffMeasure_real] at hS ⊢
    have h₁ : μH[1] ((fun x => a₁ * x + b₁) '' S) = 0 := by
      refine le_antisymm ?_ (zero_le _)
      calc μH[1] ((fun x => a₁ * x + b₁) '' S)
          ≤ (‖a₁‖₊ : ENNReal) ^ (1 : ℝ) * μH[1] S :=
            (lipschitzWith_affine a₁ b₁).hausdorffMeasure_image_le zero_le_one S
        _ = 0 := by rw [hS, mul_zero]
    have h₂ : μH[1] ((fun x => a₂ * x + b₂) '' S) = 0 := by
      refine le_antisymm ?_ (zero_le _)
      calc μH[1] ((fun x => a₂ * x + b₂) '' S)
          ≤ (‖a₂‖₊ : ENNReal) ^ (1 : ℝ) * μH[1] S :=
            (lipschitzWith_affine a₂ b₂).hausdorffMeasure_image_le zero_le_one S
        _ = 0 := by rw [hS, mul_zero]
    exact measure_mono_null hsub (measure_union_null h₁ h₂)

end Defense

end GoldenWindow
