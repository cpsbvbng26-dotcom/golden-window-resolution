import GoldenWindow.TheoremBC

/-!
# Golden-window conjecture: formalisation, stage 9 (part):
# Theorem C(2), second part — `E` is Lebesgue-null

Source: Takuya Nemoto, *Resolution of the Golden-Window Conjecture and
Related Results on β-Transformations with a Hole and on the
Trinity-Infinity Series II Game*, 18 November 2026,
Figshare DOI 10.6084/m9.figshare.35050300, §4.3, Theorem C(2).

The paper's proof sketch for "`E` is Lebesgue-null" goes through the
density theorem: on a parameter interval with fixed digits
`d₀, …, d_{k-1}` one has `sₖ = βᵏ (X - ∑_{j<k} dⱼ δʲ)` and the
transversality estimate (Lemma T) `sₖ' = βᵏ Bₖ - kβ sₖ` with
`Bₖ = X' - ∑_{j<k} j dⱼ δ^{j-1} ≥ 1 + β²`.  The formalisation here
uses the same transversality input in the following
measure-contraction form, which avoids the density theorem and the
construction of the parameter intervals `Jₖ`:

Fix a compact subinterval `[a, b]` of the window.  For each `k`, the
set `E ∩ [a, b]` is covered by the cylinders indexed by the words
`u` of length `k` occurring in the coding set `Ω_b` (the complement
of the forced digits at any `δ ∈ E ∩ [a, b]` is such a word, by
monotonicity of `Ω_δ` in `δ`).  There are `wordCount b k` such
cylinders.  On the cylinder with digit word `cⱼ = 1 - uⱼ`, the
function `G(δ) = X(δ) - ∑_{j<k} cⱼ δʲ` satisfies
`G(δ) = δᵏ sₖ(δ) ∈ [0, bᵏ X(b)]` (digit expansion of `X`), while
`G'(δ) = 1/(1-δ)² + 1/δ² - ∑_{j<k} j cⱼ δ^{j-1} ≥ 1/b²` on
`[a, b]`, since `∑_{j<k} j cⱼ δ^{j-1} ≤ ∑_{j≥0} j δ^{j-1}
= 1/(1-δ)²` for binary `cⱼ` (this is the `Bₖ ≥ β²` part of
Lemma T; the paper's sharper `1 + β²` uses `d₁ = 0` and is not
needed here).  Hence each cylinder has diameter, and therefore
measure, at most `b² · bᵏ X(b)`.  Since
`(log (wordCount b k))/k → entropy b = h(b) < log (1/b)`
(the entropy identification of stage 6 and `dim b < 1`), one has
`wordCount b k · bᵏ → 0`, so `E ∩ [a, b]` is null.  Exhausting the
window by rational-endpoint compact subintervals gives `E` null,
and the conditional results of `GoldenWindow.TheoremBC` then give
Theorem C(2) in full (`U` open, dense, of full measure) and the
almost-everywhere clauses of Theorem C(3) and C(5) unconditionally.
-/

open Set MeasureTheory Filter Topology

namespace GoldenWindow

/-! ## The forced digits of a never-stopping parameter lie in the
`a`-coding -/

/-- The real digit `digit δ k` is the cast of the natural forced
digit `forcedDigit δ k`. -/
theorem digit_eq_forcedDigit_cast (δ : ℝ) (k : ℕ) :
    digit δ k = (forcedDigit δ k : ℝ) := by
  unfold digit forcedDigit
  split <;> simp

/-- Digit expansion of a general state `s_t` along the forced path:
`s_t = ∑_{i<N} d_{t+i} δⁱ + δᴺ s_{t+N}`.  This is
`X_eq_sum_digit` started at index `t` instead of `0`. -/
theorem forcedPath_eq_sum_digit_shift {δ : ℝ} (hδ0 : δ ≠ 0)
    (t N : ℕ) :
    forcedPath δ t
      = (∑ i ∈ Finset.range N, digit δ (t + i) * δ ^ i)
        + δ ^ N * forcedPath δ (t + N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih,
      forcedPath_eq_digit_add hδ0 (t + N)]
    have hidx : t + (N + 1) = (t + N) + 1 := by omega
    rw [hidx]
    ring

/-- If `δ ∈ E` (the forced path never stops), then the forced digit
sequence lies in the `a`-coding set at `δ`: every tail value
`∑ᵢ d_{t+i} δⁱ` is at most `s_t ≤ X` by the digit expansion and
(F2). -/
theorem forcedDigit_mem_aCodingSet_of_neverStop {δ : ℝ}
    (hδ : δ ∈ neverStopE) :
    (fun j => forcedDigit δ j) ∈ aCodingSet δ := by
  obtain ⟨hδw, hnever⟩ := hδ
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδw
  refine ⟨fun j => forcedDigit_le_one δ j, fun t => ?_⟩
  have hguard : ∀ j, ∀ i < j,
      forcedPath δ i ∉ Set.Ico (δ * X δ) 1 :=
    fun j i _ => hnever i
  have hs_t : forcedPath δ t ≤ X δ :=
    (forcedPath_nonneg_le_X hδw (hguard t)).2
  apply Real.tsum_le_of_sum_range_le
  · intro i
    positivity
  · intro N
    have hexp := forcedPath_eq_sum_digit_shift hδ0.ne' t N
    have hs_nonneg : 0 ≤ forcedPath δ (t + N) :=
      (forcedPath_nonneg_le_X hδw (hguard (t + N))).1
    have hsum_eq : (∑ i ∈ Finset.range N,
          ((forcedDigit δ (t + i) : ℕ) : ℝ) * δ ^ i)
        = ∑ i ∈ Finset.range N, digit δ (t + i) * δ ^ i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [digit_eq_forcedDigit_cast]
    rw [hsum_eq]
    have hterm : 0 ≤ δ ^ N * forcedPath δ (t + N) :=
      mul_nonneg (pow_nonneg hδ0.le N) hs_nonneg
    linarith

/-- If `δ ∈ E`, the complementary digit sequence `1 - dⱼ` lies in
the coding set `Ω_δ` (via `mem_codingSet_compl_iff`). -/
theorem compl_forcedDigit_mem_codingSet_of_neverStop {δ : ℝ}
    (hδ : δ ∈ neverStopE) :
    (fun j => 1 - forcedDigit δ j) ∈ codingSet δ := by
  have he : ∀ i, (fun j => 1 - forcedDigit δ j) i ≤ 1 :=
    fun i => Nat.sub_le 1 _
  rw [mem_codingSet_compl_iff hδ.1 he]
  have hfun : (fun i => 1 - (fun j => 1 - forcedDigit δ j) i)
      = fun j => forcedDigit δ j := by
    funext i
    have hi := forcedDigit_le_one δ i
    simp only []
    omega
  rw [hfun]
  exact forcedDigit_mem_aCodingSet_of_neverStop hδ

/-- The complementary forced-digit word of length `k` at a point
`δ ∈ E` with `δ ≤ b < 1` is a word of `Ω_b`: it is a word of `Ω_δ`
by the previous lemma, and `Ω_δ ⊆ Ω_b` (`codingSet_mono`).  This
bounds the number of cylinders needed to cover `E ∩ [a, b]` by
`wordCount b k`. -/
theorem compl_forcedDigit_word_mem_wordSet {δ b : ℝ}
    (hδ : δ ∈ neverStopE) (hδb : δ ≤ b) (hb1 : b < 1) (k : ℕ) :
    (fun j : Fin k => 1 - forcedDigit δ j) ∈ wordSet b k := by
  refine ⟨fun j => 1 - forcedDigit δ j, ?_, fun j => rfl⟩
  exact codingSet_mono (window_bounds hδ.1).1.le hδb hb1
    (compl_forcedDigit_mem_codingSet_of_neverStop hδ)

/-! ## The transversality function `G(δ) = X(δ) - ∑ cⱼ δʲ` -/

/-- `X` is non-decreasing on `(0, 1)`: `X(δ) = 1/(1-δ) - 1/δ` and
both terms are non-decreasing. -/
theorem X_le_X_of_le {δ b : ℝ} (hδ0 : 0 < δ) (hδb : δ ≤ b)
    (hb1 : b < 1) : X δ ≤ X b := by
  rw [X_eq hδ0.ne' (ne_of_lt (lt_of_le_of_lt hδb hb1)),
    X_eq (ne_of_gt (lt_of_lt_of_le hδ0 hδb)) (ne_of_lt hb1)]
  have h1 : (1 : ℝ) / (1 - δ) ≤ 1 / (1 - b) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have h2 : (1 : ℝ) / b ≤ 1 / δ :=
    one_div_le_one_div_of_le hδ0 hδb
  linarith

/-- Derivative of `X` on `(0, 1)`: from `X(δ) = 1/(1-δ) - 1/δ`,
`X'(δ) = 1/(1-δ)² + 1/δ²`. -/
theorem hasDerivAt_X {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    HasDerivAt X (1 / (1 - δ) ^ 2 + 1 / δ ^ 2) δ := by
  have hev : (fun δ' => 1 / (1 - δ') - 1 / δ') =ᶠ[𝓝 δ] X := by
    filter_upwards [eventually_ne_nhds hδ0.ne',
      eventually_ne_nhds (ne_of_lt hδ1)] with δ' h0 h1
    exact (X_eq h0 h1).symm
  apply HasDerivAt.congr_of_eventuallyEq _ hev.symm
  have h1 : HasDerivAt (fun δ' : ℝ => (1 - δ')⁻¹)
      (1 / (1 - δ) ^ 2) δ := by
    have h := ((hasDerivAt_id δ).const_sub 1).inv
      (sub_ne_zero.2 (ne_of_gt hδ1))
    convert h using 1
    field_simp
  have h2 : HasDerivAt (fun δ' : ℝ => δ'⁻¹) (-(1 / δ ^ 2)) δ := by
    have h := hasDerivAt_inv hδ0.ne'
    convert h using 1
    rw [one_div]
  have h := h1.sub h2
  convert h using 1
  · ext δ'
    rw [one_div, one_div]
  · ring

/-- The derivative bound behind Lemma T, in the form needed here:
for `0 < δ < 1` and any `k`,
`∑_{j<k} j δ^{j-1} ≤ 1/(1-δ)²`, since the full series
`∑_{j≥0} j δ^{j-1} = (1/δ) ∑_{j≥0} j δʲ = 1/(1-δ)²`.  Hence for
binary coefficients `cⱼ`, `∑_{j<k} j cⱼ δ^{j-1} ≤ 1/(1-δ)²` and
the derivative of `X(δ) - ∑_{j<k} cⱼ δʲ` is at least `1/δ²`. -/
theorem sum_mul_pow_sub_one_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (k : ℕ) :
    (∑ j ∈ Finset.range k, (j : ℝ) * δ ^ (j - 1))
      ≤ 1 / (1 - δ) ^ 2 := by
  have hterm : ∀ j : ℕ, (j : ℝ) * δ ^ (j - 1)
      = ((j : ℝ) * δ ^ j) / δ := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [pow_succ]
      field_simp
      ring
  have hsumm : Summable (fun j : ℕ => (j : ℝ) * δ ^ j) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 1
      (r := δ) (by rw [Real.norm_eq_abs, abs_of_pos hδ0]; exact hδ1)
    simpa using h
  have hsum_le : (∑ j ∈ Finset.range k, (j : ℝ) * δ ^ j)
      ≤ δ / (1 - δ) ^ 2 := by
    rw [← tsum_coe_mul_geometric_of_norm_lt_one
      (r := δ) (by rw [Real.norm_eq_abs, abs_of_pos hδ0]; exact hδ1)]
    exact sum_le_tsum _ (fun j _ => by positivity) hsumm
  calc (∑ j ∈ Finset.range k, (j : ℝ) * δ ^ (j - 1))
      = (∑ j ∈ Finset.range k, (j : ℝ) * δ ^ j) / δ := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun j _ => hterm j)
    _ ≤ (δ / (1 - δ) ^ 2) / δ :=
        div_le_div_of_nonneg_right hsum_le hδ0.le
    _ = 1 / (1 - δ) ^ 2 := by
        field_simp [hδ0.ne', sub_ne_zero_of_ne (ne_of_gt hδ1)]
        ring

/-- The transversality function attached to a digit word
`c : Fin k → ℝ`: `G(δ) = X(δ) - ∑_{j<k} cⱼ δʲ`.  On the cylinder
where the forced digits equal `c`, `G(δ) = δᵏ sₖ(δ)`. -/
noncomputable def transvFun {k : ℕ} (c : Fin k → ℝ) (δ : ℝ) : ℝ :=
  X δ - ∑ j : Fin k, c j * δ ^ (j : ℕ)

/-- Derivative of the transversality function on `(0, 1)`. -/
theorem hasDerivAt_transvFun {k : ℕ} (c : Fin k → ℝ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    HasDerivAt (transvFun c)
      (1 / (1 - δ) ^ 2 + 1 / δ ^ 2
        - ∑ j : Fin k, c j * ((j : ℕ) : ℝ) * δ ^ ((j : ℕ) - 1)) δ := by
  unfold transvFun
  apply HasDerivAt.sub (hasDerivAt_X hδ0 hδ1)
  apply HasDerivAt.sum
  intro j _
  have h := (hasDerivAt_pow (j : ℕ) δ).const_mul (c j)
  convert h using 1
  ring

/-- Transversality lower bound (Lemma T, `Bₖ ≥ β²` part): for
binary coefficients `c` and `δ ∈ [a, b] ⊆ (0, 1)`, the derivative
of `transvFun c` at `δ` is at least `1 / b²`. -/
theorem one_div_sq_le_deriv_transvFun {k : ℕ} {c : Fin k → ℝ}
    (hc : ∀ j, 0 ≤ c j ∧ c j ≤ 1)
    {a b δ : ℝ} (ha0 : 0 < a) (hδa : a ≤ δ) (hδb : δ ≤ b)
    (hb1 : b < 1) :
    1 / b ^ 2 ≤ deriv (transvFun c) δ := by
  have hδ0 : 0 < δ := lt_of_lt_of_le ha0 hδa
  have hδ1 : δ < 1 := lt_of_le_of_lt hδb hb1
  rw [(hasDerivAt_transvFun c hδ0 hδ1).deriv]
  have hsum_le : (∑ j : Fin k,
        c j * ((j : ℕ) : ℝ) * δ ^ ((j : ℕ) - 1))
      ≤ 1 / (1 - δ) ^ 2 := by
    refine le_trans ?_ (sum_mul_pow_sub_one_le hδ0 hδ1 k)
    rw [← Fin.sum_univ_eq_sum_range
      (fun j => (j : ℝ) * δ ^ (j - 1)) k]
    apply Finset.sum_le_sum
    intro j _
    have hterm_nonneg : (0 : ℝ)
        ≤ ((j : ℕ) : ℝ) * δ ^ ((j : ℕ) - 1) := by positivity
    calc c j * ((j : ℕ) : ℝ) * δ ^ ((j : ℕ) - 1)
        ≤ 1 * (((j : ℕ) : ℝ) * δ ^ ((j : ℕ) - 1)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (hc j).2 hterm_nonneg
      _ = ((j : ℕ) : ℝ) * δ ^ ((j : ℕ) - 1) := one_mul _
  have hb0 : 0 < b := lt_of_lt_of_le hδ0 hδb
  have hδb2 : (1 : ℝ) / b ^ 2 ≤ 1 / δ ^ 2 := by
    apply one_div_le_one_div_of_le (pow_pos hδ0 2)
    exact pow_le_pow_left₀ hδ0.le hδb 2
  linarith

/-! ## Cylinders and their measure bound -/

/-- The cylinder of `E ∩ [a, b]` with complementary digit word
`u : Fin k → ℕ`: parameters in `E ∩ [a, b]` whose first `k` forced
digits are `1 - uⱼ`. -/
def neverStopCylinder (a b : ℝ) {k : ℕ} (u : Fin k → ℕ) : Set ℝ :=
  {δ | δ ∈ neverStopE ∧ δ ∈ Set.Icc a b ∧
    ∀ j : Fin k, forcedDigit δ j = 1 - u j}

/-- On its cylinder, the transversality function with coefficients
`cⱼ = 1 - uⱼ` equals `δᵏ sₖ(δ)`, by the digit expansion of `X`. -/
theorem transvFun_eq_pow_mul_forcedPath_of_mem_cylinder
    {a b δ : ℝ} {k : ℕ} {u : Fin k → ℕ}
    (hδ : δ ∈ neverStopCylinder a b u) :
    transvFun (fun j => ((1 - u j : ℕ) : ℝ)) δ
      = δ ^ k * forcedPath δ k := by
  obtain ⟨hδE, -, hdig⟩ := hδ
  have hδ0 : δ ≠ 0 := (window_bounds hδE.1).1.ne'
  have hsum : (∑ j : Fin k, ((1 - u j : ℕ) : ℝ) * δ ^ (j : ℕ))
      = ∑ j ∈ Finset.range k, digit δ j * δ ^ j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => digit δ j * δ ^ j) k]
    apply Finset.sum_congr rfl
    intro j _
    rw [digit_eq_forcedDigit_cast, hdig j]
  unfold transvFun
  rw [hsum, X_eq_sum_digit hδ0 k]
  ring

/-- On its cylinder (with `[a, b]` inside the window), the
transversality function takes values in `[0, bᵏ X(b)]`:
`δᵏ sₖ(δ)` with `0 ≤ sₖ(δ) ≤ X(δ) ≤ X(b)` by (F2) and monotonicity
of `X`. -/
theorem transvFun_mem_Icc_of_mem_cylinder
    {a b δ : ℝ} (ha : 1 / φ < a) (hab : a ≤ b) (hb : b < 2 / 3)
    {k : ℕ} {u : Fin k → ℕ}
    (hδ : δ ∈ neverStopCylinder a b u) :
    transvFun (fun j => ((1 - u j : ℕ) : ℝ)) δ
      ∈ Set.Icc 0 (b ^ k * X b) := by
  have hδcyl := hδ
  obtain ⟨hδE, hδIcc, -⟩ := hδ
  have hbw : b ∈ window := ⟨lt_of_lt_of_le ha hab, hb⟩
  have hδ0 : 0 < δ := (window_bounds hδE.1).1
  have hs := forcedPath_nonneg_le_X hδE.1
    (fun j _ => hδE.2 j) (k := k)
  rw [transvFun_eq_pow_mul_forcedPath_of_mem_cylinder hδcyl]
  refine ⟨mul_nonneg (pow_nonneg hδ0.le k) hs.1, ?_⟩
  apply mul_le_mul (pow_le_pow_left₀ hδ0.le hδIcc.2 k)
    (le_trans hs.2 (X_le_X_of_le hδ0 hδIcc.2
      (lt_trans hb (by norm_num)))) hs.1
    (pow_nonneg (le_trans hδ0.le hδIcc.2) k)

/-- Expansion of the transversality function on `[a, b]`
(mean value theorem applied to the derivative lower bound
`1 / b²`): for binary coefficients `c` and `x ≤ y` in `[a, b]`,
`(y - x) / b² ≤ G(y) - G(x)`. -/
theorem transvFun_expansion {k : ℕ} {c : Fin k → ℝ}
    (hc : ∀ j, 0 ≤ c j ∧ c j ≤ 1)
    {a b : ℝ} (ha0 : 0 < a) (hb1 : b < 1)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
    (hxy : x ≤ y) :
    (1 / b ^ 2) * (y - x) ≤ transvFun c y - transvFun c x := by
  have hderiv_at : ∀ z ∈ Set.Icc a b,
      HasDerivAt (transvFun c)
        (1 / (1 - z) ^ 2 + 1 / z ^ 2
          - ∑ j : Fin k, c j * ((j : ℕ) : ℝ) * z ^ ((j : ℕ) - 1)) z :=
    fun z hz => hasDerivAt_transvFun c
      (lt_of_lt_of_le ha0 hz.1) (lt_of_le_of_lt hz.2 hb1)
  exact (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
    (fun z hz => (hderiv_at z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hderiv_at z (interior_subset hz)).differentiableAt
      |>.differentiableWithinAt)
    (fun z hz => one_div_sq_le_deriv_transvFun hc ha0
      (interior_subset hz).1 (interior_subset hz).2 hb1)
    x hx y hy hxy

/-- Measure bound for one cylinder: its diameter is at most
`b² · bᵏ X(b)` (the transversality function expands by `1 / b²`
and takes values in an interval of length `bᵏ X(b)` on the
cylinder), so its measure is at most `2 b² bᵏ X(b)`. -/
theorem volume_neverStopCylinder_le
    {a b : ℝ} (ha : 1 / φ < a) (hab : a ≤ b) (hb : b < 2 / 3)
    {k : ℕ} (u : Fin k → ℕ) :
    volume (neverStopCylinder a b u)
      ≤ ENNReal.ofReal (2 * (b ^ 2 * (b ^ k * X b))) := by
  by_cases hempty : ∃ δ₀, δ₀ ∈ neverStopCylinder a b u
  · obtain ⟨δ₀, hδ₀⟩ := hempty
    have hbw : b ∈ window := ⟨lt_of_lt_of_le ha hab, hb⟩
    have hb0 : 0 < b := (window_bounds hbw).1
    have hXb : 0 < X b := by
      have h := (window_X_bounds hbw).2.2
      linarith
    set M : ℝ := b ^ k * X b with hM
    have hM_nonneg : 0 ≤ M :=
      mul_nonneg (pow_nonneg hb0.le k) hXb.le
    have hc : ∀ j : Fin k,
        0 ≤ ((1 - u j : ℕ) : ℝ) ∧ ((1 - u j : ℕ) : ℝ) ≤ 1 := by
      intro j
      constructor
      · positivity
      · exact_mod_cast Nat.sub_le 1 (u j)
    have ha0 : 0 < a := lt_trans inv_phi_pos ha
    have hb1 : b < 1 := lt_trans hb (by norm_num)
    -- Every point of the cylinder is within `b ^ 2 * M` of `δ₀`.
    have hdist : ∀ δ ∈ neverStopCylinder a b u,
        |δ - δ₀| ≤ b ^ 2 * M := by
      intro δ hδ
      have hGδ := transvFun_mem_Icc_of_mem_cylinder ha hab hb hδ
      have hGδ₀ := transvFun_mem_Icc_of_mem_cylinder ha hab hb hδ₀
      have hexp : (1 / b ^ 2) * |δ - δ₀| ≤ M := by
        rcases le_total δ δ₀ with hle | hle
        · have h := transvFun_expansion hc ha0 hb1 hδ.2.1 hδ₀.2.1 hle
          rw [abs_of_nonpos (by linarith : δ - δ₀ ≤ 0)]
          linarith [hGδ.1, hGδ₀.2]
        · have h := transvFun_expansion hc ha0 hb1 hδ₀.2.1 hδ.2.1 hle
          rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ δ - δ₀)]
          linarith [hGδ.2, hGδ₀.1]
      calc |δ - δ₀| = b ^ 2 * ((1 / b ^ 2) * |δ - δ₀|) := by
            field_simp
        _ ≤ b ^ 2 * M :=
            mul_le_mul_of_nonneg_left hexp (sq_nonneg b)
    have hsub : neverStopCylinder a b u
        ⊆ Set.Icc (δ₀ - b ^ 2 * M) (δ₀ + b ^ 2 * M) := by
      intro δ hδ
      have h := abs_le.1 (hdist δ hδ)
      constructor <;> linarith [h.1, h.2]
    calc volume (neverStopCylinder a b u)
        ≤ volume (Set.Icc (δ₀ - b ^ 2 * M) (δ₀ + b ^ 2 * M)) :=
          measure_mono hsub
      _ = ENNReal.ofReal (2 * (b ^ 2 * (b ^ k * X b))) := by
          rw [Real.volume_Icc]
          congr 1
          ring
  · push_neg at hempty
    have : neverStopCylinder a b u = ∅ :=
      Set.eq_empty_of_forall_not_mem hempty
    rw [this]
    simp

/-! ## Word-count growth versus cylinder shrinkage -/

/-- `wordCount b k · bᵏ → 0` for `b` in the window: the word count
grows like `exp (h(b) k)` (entropy identification
`entropy b = h b`, stage 6) and `h(b) < log (1/b)` since
`dim b < 1` (`h_lt_log_inv`).  This is what makes the total measure
of the `wordCount b k` cylinders, each of measure
`O(bᵏ)`, tend to `0`. -/
theorem tendsto_wordCount_mul_pow_zero {b : ℝ} (hb : b ∈ window) :
    Tendsto (fun k => (wordCount b k : ℝ) * b ^ k) atTop (𝓝 0) := by
  obtain ⟨θ, hθ1, hθ2⟩ := exists_between (h_lt_log_inv hb)
  have hb0 : 0 < b := (window_bounds hb).1
  have hb1 : b < 1 := (window_bounds hb).2.1
  have htend : Tendsto
      (fun k => Real.log (wordCount b k) / k) atTop (𝓝 (h b)) := by
    have h := tendsto_log_wordCount_div
      (half_lt_of_mem_window hb).le hb1
    rwa [entropy_eq_h hb] at h
  have hevent : ∀ᶠ k in atTop,
      Real.log (wordCount b k) / k < θ :=
    htend.eventually_lt_const hθ1
  have hr0 : (0 : ℝ) ≤ b * Real.exp θ :=
    mul_nonneg hb0.le (Real.exp_pos θ).le
  have hr1 : b * Real.exp θ < 1 := by
    have hexp : Real.exp θ < 1 / b := by
      have h := Real.exp_lt_exp.2 hθ2
      rwa [Real.exp_log (one_div_pos.2 hb0)] at h
    calc b * Real.exp θ < b * (1 / b) :=
          mul_lt_mul_of_pos_left hexp hb0
      _ = 1 := mul_one_div_cancel hb0.ne'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  · filter_upwards with k
    positivity
  · filter_upwards [hevent, eventually_ge_atTop 1] with k hk hk1
    have hNpos : (0 : ℝ) < wordCount b k := by
      exact_mod_cast wordCount_pos (half_lt_of_mem_window hb).le hb1 k
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hlog : Real.log (wordCount b k) < θ * k := by
      have h := (div_lt_iff₀ hkpos).1 hk
      linarith [h]
    have hN : (wordCount b k : ℝ) < Real.exp θ ^ k := by
      calc (wordCount b k : ℝ)
          = Real.exp (Real.log (wordCount b k)) :=
            (Real.exp_log hNpos).symm
        _ < Real.exp (θ * k) := Real.exp_lt_exp.2 hlog
        _ = Real.exp θ ^ k := by
            rw [mul_comm θ (k : ℝ), Real.exp_nat_mul]
    calc (wordCount b k : ℝ) * b ^ k
        ≤ Real.exp θ ^ k * b ^ k :=
          mul_le_mul_of_nonneg_right hN.le
            (pow_nonneg hb0.le k)
      _ = (b * Real.exp θ) ^ k := by
          rw [mul_pow]
          ring

/-! ## `E` is null on compact subintervals, hence null -/

/-- `E ∩ [a, b]` is Lebesgue-null for `[a, b]` inside the window:
for each `k` it is covered by the `wordCount b k` cylinders of
length-`k` words of `Ω_b`, each of measure at most
`2 b² bᵏ X(b)`, and `wordCount b k · bᵏ → 0`. -/
theorem volume_neverStopE_inter_Icc_eq_zero
    {a b : ℝ} (ha : 1 / φ < a) (hab : a ≤ b) (hb : b < 2 / 3) :
    volume (neverStopE ∩ Set.Icc a b) = 0 := by
  have hbw : b ∈ window := ⟨lt_of_lt_of_le ha hab, hb⟩
  have hb0 : 0 < b := (window_bounds hbw).1
  have hb1 : b < 1 := lt_trans hb (by norm_num)
  have hXb : 0 < X b := by
    have h := (window_X_bounds hbw).2.2
    linarith
  -- It suffices to bound the measure by every positive `ε`.
  apply le_antisymm _ (zero_le _)
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  set C : ℝ := 2 * b ^ 2 * X b with hC
  have htend : Tendsto
      (fun k => ((wordCount b k : ℝ) * b ^ k) * C) atTop (𝓝 0) := by
    have h := (tendsto_wordCount_mul_pow_zero hbw).mul_const C
    simpa using h
  obtain ⟨k, hk⟩ := (htend.eventually
    (Iio_mem_nhds (show (0 : ℝ) < ε by exact_mod_cast hε))).exists
  -- Cover by cylinders indexed by words of `Ω_b`.
  have hcover : neverStopE ∩ Set.Icc a b
      ⊆ ⋃ u ∈ (wordSet_finite b k).toFinset,
          neverStopCylinder a b u := by
    rintro δ ⟨hδE, hδIcc⟩
    refine Set.mem_iUnion₂.2
      ⟨fun j : Fin k => 1 - forcedDigit δ j, ?_, ?_⟩
    · rw [Finite.mem_toFinset]
      exact compl_forcedDigit_word_mem_wordSet hδE hδIcc.2 hb1 k
    · refine ⟨hδE, hδIcc, fun j => ?_⟩
      have hj := forcedDigit_le_one δ (j : ℕ)
      simp only []
      omega
  have hL_nonneg : (0 : ℝ) ≤ 2 * (b ^ 2 * (b ^ k * X b)) := by
    positivity
  calc volume (neverStopE ∩ Set.Icc a b)
      ≤ volume (⋃ u ∈ (wordSet_finite b k).toFinset,
          neverStopCylinder a b u) := measure_mono hcover
    _ ≤ ∑ u ∈ (wordSet_finite b k).toFinset,
          volume (neverStopCylinder a b u) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _u ∈ (wordSet_finite b k).toFinset,
          ENNReal.ofReal (2 * (b ^ 2 * (b ^ k * X b))) :=
        Finset.sum_le_sum
          (fun u _ => volume_neverStopCylinder_le ha hab hb u)
    _ = ENNReal.ofReal
          (((wordCount b k : ℝ) * b ^ k) * C) := by
        rw [Finset.sum_const, nsmul_eq_mul,
          ← ncard_eq_toFinset_card _ (wordSet_finite b k),
          ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤
            ((wordSet b k).ncard : ℝ))]
        congr 1
        unfold wordCount
        ring
    _ ≤ ENNReal.ofReal (ε : ℝ) :=
        ENNReal.ofReal_le_ofReal hk.le
    _ = 0 + (ε : ENNReal) := by
        rw [ENNReal.ofReal_coe_nnreal, zero_add]

/-- Theorem C(2), second part: `E` is Lebesgue-null.  Exhaust the
window by compact subintervals with rational endpoints. -/
theorem volume_neverStopE_eq_zero : volume neverStopE = 0 := by
  apply measure_mono_null _ (measure_iUnion_null (μ := volume)
    (s := fun p : ℚ × ℚ =>
      if 1 / φ < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ (p.2 : ℝ)
          ∧ (p.2 : ℝ) < 2 / 3
      then neverStopE ∩ Set.Icc (p.1 : ℝ) (p.2 : ℝ)
      else ∅) ?_)
  · intro δ hδ
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hδ.1.1
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hδ.1.2
    refine Set.mem_iUnion.2 ⟨(q, r), ?_⟩
    rw [if_pos ⟨hq1, le_of_lt (lt_trans hq2 hr1), hr2⟩]
    exact ⟨hδ, hq2.le, hr1.le⟩
  · intro p
    dsimp only
    by_cases hp : 1 / φ < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ (p.2 : ℝ)
        ∧ (p.2 : ℝ) < 2 / 3
    · rw [if_pos hp]
      exact volume_neverStopE_inter_Icc_eq_zero hp.1 hp.2.1 hp.2.2
    · rw [if_neg hp]
      simp

/-! ## Theorem C(2) in full and the a.e. clauses of C(3), C(5) -/

/-- Theorem C(2) in full: `D` is countable
(`exactHitD_countable`, stage 8), `E` is Lebesgue-null
(`volume_neverStopE_eq_zero`), and `U` is open, dense in the
window, and of full measure there. -/
theorem theoremC2 :
    exactHitD.Countable ∧ volume neverStopE = 0 ∧
    IsOpen plateauU ∧ window ⊆ closure plateauU ∧
    volume (window \ plateauU) = 0 :=
  ⟨exactHitD_countable, volume_neverStopE_eq_zero, isOpen_plateauU,
    window_subset_closure_plateauU volume_neverStopE_eq_zero,
    volume_window_diff_plateauU_eq_zero volume_neverStopE_eq_zero⟩

/-- Theorem C(3), last clause, unconditional: `h' = 0` almost
everywhere on the window (the devil's-staircase clause; continuity,
monotonicity and the end limits are `theoremC3_proved_part`). -/
theorem hasDerivAt_h_eq_zero_ae :
    ∀ᵐ δ ∂volume, δ ∈ window → HasDerivAt h 0 δ :=
  ae_hasDerivAt_h_eq_zero volume_neverStopE_eq_zero

/-- Theorem C(5), derivative clause, unconditional:
`dim' = h / (δ log²(1/δ)) > 0` almost everywhere on the window
(strict monotonicity is in `theoremC5_proved_part`; "not absolutely
continuous" is in `GoldenWindow.TheoremC45`). -/
theorem hasDerivAt_dim_ae :
    ∀ᵐ δ ∂volume, δ ∈ window →
      HasDerivAt dim (h δ / (δ * (Real.log (1 / δ)) ^ 2)) δ ∧
      0 < h δ / (δ * (Real.log (1 / δ)) ^ 2) :=
  ae_hasDerivAt_dim volume_neverStopE_eq_zero

end GoldenWindow
