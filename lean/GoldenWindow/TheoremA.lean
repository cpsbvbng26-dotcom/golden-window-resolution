import GoldenWindow.Basic

/-!
# Theorem A (§4.1, the lower end): formalisation, stages 8–9

Source: Takuya Nemoto, *Resolution of the Golden-Window Conjecture and
Related Results on β-Transformations with a Hole and on the
Trinity-Infinity Series II Game*, 18 November 2026,
Figshare DOI 10.6084/m9.figshare.35050300.

§4.1 puts `ε = δ - 1/φ`, `N = N(δ) = ⌈log(X/(X-1))/log β⌉` with
`β = 1/δ`, lets `ζN` be the root in `(0,1)` of `z + z^N = 1` and
`ηN` that of `z + z^N/(1 - z^(N-1)) = 1`, and writes `W` for
Lambert's function, `W e^W = x`.  Theorem A states:

(1) If `N ≥ 3`, then `min(Aδ \ {1}) = N` and consecutive elements of
    `Aδ \ {1}` differ by at least `N - 1`.  Hence
    `log(1/ζN)/log β ≤ dim(δ) ≤ log(1/ηN)/log β`, with equality on
    the left exactly when `Aδ = {1, N}`.
(2) `W(N) < N log(1/ζN) < W(N)/(1 - W(N)/N)` and
    `N log(1/ηN) = W(N)(1 + O(log N/N))`.
(3) As `ε ↓ 0`, with `L = log(1/ε)`,
    `dim(δ) = W(L/log φ)/L + O((log L)²/L²)`.  In particular
    `dim(δ) ∼ log log(1/ε)/log(1/ε)`.

What is proved in this file (no `sorry`, no new axioms; the only
axioms used are those already in `GoldenWindow.Basic`, notably the
dimension formula):

* the definitions `lowerN`, `zetaN`, `etaN`, `lambertW`, with
  existence/uniqueness of the roots and of `W` on `[0, ∞)`, their
  defining equations, and basic monotonicity of `W`;
* Theorem A(2), first part: both inequalities
  `W(N) < N log(1/ζN) < W(N)/(1 - W(N)/N)` for `N ≥ 1`;
* Theorem A(1): in the window `N(δ) ≥ 3` automatically, `N(δ) ∈ Aδ`,
  `min(Aδ \ {1}) = N(δ)` (as `IsLeast`), every two distinct return
  lengths differ by at least `N(δ) - 1` (in particular consecutive
  ones do), the two-sided bound
  `log(1/ζN)/log β ≤ dim(δ) ≤ log(1/ηN)/log β`, and equality on the
  left exactly when `Aδ = {1, N}`.

* large-argument bounds for `W` (`log x - log log x ≤ W x ≤ log x`
  for `x ≥ e`, `|W y - W x| ≤ |log y - log x|`, `W x ∼ log x`);
* Theorem A(2), second part, as `IsBigO` statements:
  `N log(1/ηN) - W(N) = O(W(N) log N / N)`, i.e. relative error
  `O(log N / N)` (`theoremA_two_eta_isBigO`,
  `theoremA_two_eta_ratio_isBigO`), with explicit constants;
* Theorem A(3): with `L = log(1/(δ-1/φ))` (`lowerL`),
  `dim δ - W(L/log φ)/L = O((log L)²/L²)` as `δ ↓ 1/φ`
  (`theoremA_three_isBigO`, via `N(δ) = L/log φ + O(1)`), and in
  particular `dim δ ∼ log L / L` (`theoremA_three_isEquivalent`).

Theorem A is complete in this file.
-/

open Set Filter Topology
open Classical

namespace GoldenWindow

/-! ## The integer `N(δ)` -/

/-- `N(δ) = ⌈log(X/(X-1))/log β⌉` with `β = 1/δ` (§4.1). -/
noncomputable def lowerN (δ : ℝ) : ℕ :=
  ⌈Real.log (X δ / (X δ - 1)) / Real.log (1 / δ)⌉₊

/-! ## The root `ζN` of `z + z^N = 1` -/

/-- Existence of the root of `z + z^N = 1` in `(0,1)` for `N ≥ 1`,
by the intermediate value theorem on `[0,1]`. -/
theorem exists_zetaRoot {N : ℕ} (hN : 1 ≤ N) :
    ∃ z : ℝ, z ∈ Set.Ioo 0 1 ∧ z + z ^ N = 1 := by
  have hcont : ContinuousOn (fun z : ℝ => z + z ^ N) (Set.Icc 0 1) :=
    (continuous_id.add (continuous_id.pow N)).continuousOn
  have hmem : (1 : ℝ) ∈ Set.Icc ((fun z : ℝ => z + z ^ N) 0)
      ((fun z : ℝ => z + z ^ N) 1) := by
    simp only []
    rw [zero_pow (by omega : N ≠ 0)]
    norm_num
  obtain ⟨z, hz, hfz⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
  refine ⟨z, ⟨?_, ?_⟩, hfz⟩
  · rcases hz.1.eq_or_lt with h | h
    · exfalso
      rw [← h] at hfz
      simp only [] at hfz
      rw [zero_pow (by omega : N ≠ 0)] at hfz
      norm_num at hfz
    · exact h
  · rcases hz.2.eq_or_lt with h | h
    · exfalso
      rw [h] at hfz
      simp only [] at hfz
      norm_num at hfz
    · exact h

/-- `ζN`, the root in `(0,1)` of `z + z^N = 1` (§4.1), chosen by
classical choice; the value for `N = 0` (where no such root exists)
is irrelevant. -/
noncomputable def zetaN (N : ℕ) : ℝ :=
  if h : ∃ z : ℝ, z ∈ Set.Ioo 0 1 ∧ z + z ^ N = 1 then Classical.choose h else 0

/-- Defining property of `ζN` for `N ≥ 1`. -/
theorem zetaN_spec {N : ℕ} (hN : 1 ≤ N) :
    zetaN N ∈ Set.Ioo 0 1 ∧ zetaN N + zetaN N ^ N = 1 := by
  unfold zetaN
  rw [dif_pos (exists_zetaRoot hN)]
  exact Classical.choose_spec (exists_zetaRoot hN)

/-- Uniqueness of the root of `z + z^N = 1` in `(0,1)` (`N ≥ 1`):
the left side is strictly increasing there. -/
theorem zetaN_unique {N : ℕ} (hN : 1 ≤ N) {z : ℝ}
    (hz : z ∈ Set.Ioo 0 1) (heq : z + z ^ N = 1) : z = zetaN N := by
  obtain ⟨hzeta, hzetaeq⟩ := zetaN_spec hN
  rcases lt_trichotomy z (zetaN N) with h | h | h
  · exfalso
    have hpow : z ^ N < zetaN N ^ N :=
      pow_lt_pow_left₀ h hz.1.le (by omega : N ≠ 0)
    linarith
  · exact h
  · exfalso
    have hpow : zetaN N ^ N < z ^ N :=
      pow_lt_pow_left₀ h hzeta.1.le (by omega : N ≠ 0)
    linarith

/-! ## The root `ηN` of `z + z^N/(1 - z^(N-1)) = 1`

For `z ∈ (0,1)` and `N ≥ 2` the equation is equivalent to
`z + z^(N-1) = 1`: indeed `1 - z^(N-1) = z` then gives
`z^N/(1 - z^(N-1)) = z^(N-1)`, and conversely clearing the
denominator gives `(1-z)(1-z^(N-1)) = z^N`, i.e. `z + z^(N-1) = 1`.
Hence `ηN = ζ_{N-1}`; existence and uniqueness are read off from
`ζ_{N-1}`. -/

/-- A root in `(0,1)` of the `ηN` equation satisfies
`z + z^(N-1) = 1` (clearing the denominator). -/
theorem etaRoot_eq {N : ℕ} (hN : 2 ≤ N) {z : ℝ}
    (hz : z ∈ Set.Ioo 0 1)
    (heq : z + z ^ N / (1 - z ^ (N - 1)) = 1) :
    z + z ^ (N - 1) = 1 := by
  have hpow1 : z ^ (N - 1) < 1 :=
    pow_lt_one₀ hz.1.le hz.2 (by omega : N - 1 ≠ 0)
  have hden : (0 : ℝ) < 1 - z ^ (N - 1) := by linarith
  have hclear : z ^ N = (1 - z) * (1 - z ^ (N - 1)) := by
    have h : z ^ N / (1 - z ^ (N - 1)) = 1 - z := by linarith [heq]
    rw [div_eq_iff hden.ne'] at h
    rw [h, mul_comm]
  have hzz : z * z ^ (N - 1) = z ^ N := by
    rw [← pow_succ']
    congr 1
    omega
  nlinarith [hclear, hzz]

/-- Existence of the root of `z + z^N/(1 - z^(N-1)) = 1` in `(0,1)`
for `N ≥ 2`: it is `ζ_{N-1}`. -/
theorem exists_etaRoot {N : ℕ} (hN : 2 ≤ N) :
    ∃ z : ℝ, z ∈ Set.Ioo 0 1 ∧ z + z ^ N / (1 - z ^ (N - 1)) = 1 := by
  obtain ⟨hz, heq⟩ := zetaN_spec (N := N - 1) (by omega)
  refine ⟨zetaN (N - 1), hz, ?_⟩
  have hden : 1 - zetaN (N - 1) ^ (N - 1) = zetaN (N - 1) := by linarith
  rw [hden]
  have hzz : zetaN (N - 1) ^ N
      = zetaN (N - 1) ^ (N - 1) * zetaN (N - 1) := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hzz, mul_div_cancel_right₀ _ hz.1.ne']
  exact heq

/-- `ηN`, the root in `(0,1)` of `z + z^N/(1 - z^(N-1)) = 1`
(§4.1), chosen by classical choice; values for `N < 2` are
irrelevant. -/
noncomputable def etaN (N : ℕ) : ℝ :=
  if h : ∃ z : ℝ, z ∈ Set.Ioo 0 1 ∧ z + z ^ N / (1 - z ^ (N - 1)) = 1
    then Classical.choose h else 0

/-- Defining property of `ηN` for `N ≥ 2`. -/
theorem etaN_spec {N : ℕ} (hN : 2 ≤ N) :
    etaN N ∈ Set.Ioo 0 1
      ∧ etaN N + etaN N ^ N / (1 - etaN N ^ (N - 1)) = 1 := by
  unfold etaN
  rw [dif_pos (exists_etaRoot hN)]
  exact Classical.choose_spec (exists_etaRoot hN)

/-- `ηN = ζ_{N-1}` for `N ≥ 2`, by the equivalence of the two
equations on `(0,1)` noted above. -/
theorem etaN_eq_zetaN {N : ℕ} (hN : 2 ≤ N) :
    etaN N = zetaN (N - 1) := by
  obtain ⟨heta, hetaeq⟩ := etaN_spec hN
  have h := etaRoot_eq hN heta hetaeq
  exact zetaN_unique (by omega) heta h

/-- Uniqueness of the root of the `ηN` equation in `(0,1)`
(`N ≥ 2`). -/
theorem etaN_unique {N : ℕ} (hN : 2 ≤ N) {z : ℝ}
    (hz : z ∈ Set.Ioo 0 1)
    (heq : z + z ^ N / (1 - z ^ (N - 1)) = 1) : z = etaN N := by
  rw [etaN_eq_zetaN hN]
  exact zetaN_unique (by omega) hz (etaRoot_eq hN hz heq)

/-! ## Lambert's `W` function on `[0, ∞)`

Mathlib has no Lambert `W`.  For `x ≥ 0` we define `W x` as the
unique `w ≥ 0` with `w * exp w = x` (the paper's `W e^W = x`);
existence is the intermediate value theorem applied to
`w ↦ w * exp w` on `[0, x+1]`, uniqueness its strict monotonicity
on `[0, ∞)`. -/

/-- `w ↦ w * exp w` is strictly monotone on `[0, ∞)`. -/
theorem strictMonoOn_mul_exp :
    StrictMonoOn (fun w : ℝ => w * Real.exp w) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  simp only []
  rcases ha.eq_or_lt with rfl | ha0
  · simp only [zero_mul]
    exact mul_pos hab (Real.exp_pos b)
  · calc a * Real.exp a < a * Real.exp b :=
        mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 hab) ha0
      _ < b * Real.exp b :=
        mul_lt_mul_of_pos_right hab (Real.exp_pos b)

/-- Existence and uniqueness of `w ≥ 0` with `w * exp w = x`,
for `x ≥ 0`. -/
theorem existsUnique_mul_exp_eq {x : ℝ} (hx : 0 ≤ x) :
    ∃! w : ℝ, 0 ≤ w ∧ w * Real.exp w = x := by
  have hcont : ContinuousOn (fun w : ℝ => w * Real.exp w)
      (Set.Icc 0 (x + 1)) :=
    (continuous_id.mul Real.continuous_exp).continuousOn
  have hexp : (1 : ℝ) ≤ Real.exp (x + 1) :=
    Real.one_le_exp_iff.2 (by linarith)
  have hmem : x ∈ Set.Icc ((fun w : ℝ => w * Real.exp w) 0)
      ((fun w : ℝ => w * Real.exp w) (x + 1)) := by
    simp only []
    constructor
    · simp [hx]
    · calc x ≤ x + 1 := by linarith
        _ = (x + 1) * 1 := by ring
        _ ≤ (x + 1) * Real.exp (x + 1) :=
            mul_le_mul_of_nonneg_left hexp (by linarith)
  obtain ⟨w, hw, hfw⟩ :=
    intermediate_value_Icc (by linarith : (0 : ℝ) ≤ x + 1) hcont hmem
  change w * Real.exp w = x at hfw
  refine ⟨w, ⟨hw.1, hfw⟩, ?_⟩
  rintro w' ⟨hw'0, hw'eq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := strictMonoOn_mul_exp hw'0 hw.1 h
    simp only [] at this
    rw [hw'eq, hfw] at this
    exact lt_irrefl x this
  · have := strictMonoOn_mul_exp hw.1 hw'0 h
    simp only [] at this
    rw [hfw, hw'eq] at this
    exact lt_irrefl x this

/-- Lambert's function `W` on `[0, ∞)`: `W x` is the unique
`w ≥ 0` with `w * exp w = x` (§4.1).  For `x < 0` the value is
irrelevant (set to `0`). -/
noncomputable def lambertW (x : ℝ) : ℝ :=
  if h : ∃ w : ℝ, 0 ≤ w ∧ w * Real.exp w = x
    then Classical.choose h else 0

/-- Defining property of `W` for `x ≥ 0`: `W x ≥ 0` and
`W x * exp (W x) = x`. -/
theorem lambertW_spec {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ lambertW x ∧ lambertW x * Real.exp (lambertW x) = x := by
  unfold lambertW
  rw [dif_pos (existsUnique_mul_exp_eq hx).exists]
  exact Classical.choose_spec (existsUnique_mul_exp_eq hx).exists

/-- Uniqueness characterisation of `W`: any `w ≥ 0` with
`w * exp w = x` equals `W x`. -/
theorem lambertW_unique {x w : ℝ} (hw : 0 ≤ w)
    (heq : w * Real.exp w = x) : w = lambertW x := by
  have hx : 0 ≤ x := heq ▸ mul_nonneg hw (Real.exp_pos w).le
  obtain ⟨hW0, hWeq⟩ := lambertW_spec hx
  rcases lt_trichotomy w (lambertW x) with h | h | h
  · exfalso
    have := strictMonoOn_mul_exp hw hW0 h
    simp only [] at this
    rw [heq, hWeq] at this
    exact lt_irrefl x this
  · exact h
  · exfalso
    have := strictMonoOn_mul_exp hW0 hw h
    simp only [] at this
    rw [hWeq, heq] at this
    exact lt_irrefl x this

/-- `W 0 = 0`. -/
theorem lambertW_zero : lambertW 0 = 0 := by
  have h := lambertW_unique (x := 0) (w := 0) le_rfl (by simp)
  exact h.symm

/-- `W x > 0` for `x > 0`. -/
theorem lambertW_pos {x : ℝ} (hx : 0 < x) : 0 < lambertW x := by
  obtain ⟨hW0, hWeq⟩ := lambertW_spec hx.le
  rcases hW0.eq_or_lt with h | h
  · exfalso
    rw [← h] at hWeq
    simp at hWeq
    linarith
  · exact h

/-- `W` is strictly monotone on `[0, ∞)`. -/
theorem strictMonoOn_lambertW :
    StrictMonoOn lambertW (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  by_contra hnot
  push_neg at hnot
  obtain ⟨hWx0, hWxeq⟩ := lambertW_spec hx
  obtain ⟨hWy0, hWyeq⟩ := lambertW_spec hy
  rcases hnot.eq_or_lt with h | h
  · have hxy' : x = y := by rw [← hWxeq, ← hWyeq, h]
    linarith
  · have := strictMonoOn_mul_exp hWy0 hWx0 h
    simp only [] at this
    rw [hWyeq, hWxeq] at this
    linarith

/-- Comparison principle for `W`: for `x ≥ 0` and `a ≥ 0`,
`W x ≤ a ↔ x ≤ a * exp a`. -/
theorem lambertW_le_iff {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) :
    lambertW x ≤ a ↔ x ≤ a * Real.exp a := by
  obtain ⟨hW0, hWeq⟩ := lambertW_spec hx
  constructor
  · intro h
    rw [← hWeq]
    exact mul_le_mul h (Real.exp_le_exp.2 h) (Real.exp_pos _).le ha
  · intro h
    by_contra hnot
    push_neg at hnot
    have := strictMonoOn_mul_exp ha hW0 hnot
    simp only [] at this
    rw [hWeq] at this
    linarith

/-- Comparison principle for `W`, other direction: for `x ≥ 0`
and `a ≥ 0`, `a ≤ W x ↔ a * exp a ≤ x`. -/
theorem le_lambertW_iff {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) :
    a ≤ lambertW x ↔ a * Real.exp a ≤ x := by
  obtain ⟨hW0, hWeq⟩ := lambertW_spec hx
  constructor
  · intro h
    rw [← hWeq]
    exact mul_le_mul h (Real.exp_le_exp.2 h) (Real.exp_pos _).le hW0
  · intro h
    by_contra hnot
    push_neg at hnot
    have := strictMonoOn_mul_exp hW0 ha hnot
    simp only [] at this
    rw [hWeq] at this
    linarith


/-! ## Theorem A(2): the two-sided estimate for `N log(1/ζN)`

Paper's proof: put `u = 1 - ζN = ζN^N`, `v = N u` and
`ℓ = N log(1/ζN)`.  Then `exp ℓ = 1/u = N/v`, so
`ℓ = log N - log v`, and `-log ζN > 1 - ζN = u` gives `ℓ > v`.
Hence `v * exp v < N`, so `v < W(N)` and
`ℓ = log N - log v > log N - log W(N) = W(N)`.
For the upper bound, `log(1/ζN) ≤ 1/ζN - 1 = u/(1-u)` gives
`ℓ ≤ v/(1-u)`, and `u = exp(-ℓ) < exp(-W(N)) = W(N)/N` together
with `v < W(N)` gives `v/(1-u) < W(N)/(1 - W(N)/N)`. -/

/-- Theorem A(2), first part: for `N ≥ 1`,
`W(N) < N log(1/ζN) < W(N)/(1 - W(N)/N)`. -/
theorem theoremA_two {N : ℕ} (hN : 1 ≤ N) :
    lambertW N < N * Real.log (1 / zetaN N)
      ∧ N * Real.log (1 / zetaN N)
          < lambertW N / (1 - lambertW N / N) := by
  obtain ⟨hz, heq⟩ := zetaN_spec hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set ζ : ℝ := zetaN N with hζdef
  set u : ℝ := 1 - ζ with hudef
  set v : ℝ := N * u with hvdef
  set ℓ : ℝ := (N : ℝ) * Real.log (1 / ζ) with hℓdef
  have hu_eq : u = ζ ^ N := by rw [hudef]; linarith [heq]
  have hu0 : 0 < u := by rw [hudef]; linarith [hz.2]
  have hu1 : u < 1 := by rw [hudef]; linarith [hz.1]
  have hv0 : 0 < v := mul_pos hNpos hu0
  have hℓ_eq : ℓ = (N : ℝ) * (-Real.log ζ) := by
    rw [hℓdef, one_div, Real.log_inv]
  -- `ℓ > v`, from `-log ζ > 1 - ζ`.
  have hlogζ : Real.log ζ < ζ - 1 :=
    Real.log_lt_sub_one_of_pos hz.1 hz.2.ne
  have hℓv : v < ℓ := by
    rw [hℓ_eq, hvdef, hudef]
    have h : u < -Real.log ζ := by rw [hudef]; linarith [hlogζ]
    exact mul_lt_mul_of_pos_left h hNpos
  -- `exp ℓ = N / v`.
  have hexpℓ : Real.exp ℓ = (N : ℝ) / v := by
    have h1 : Real.exp ℓ = (1 / ζ) ^ N := by
      rw [hℓdef, Real.exp_nat_mul, Real.exp_log (div_pos one_pos hz.1)]
    rw [h1, hvdef, hu_eq, div_pow, one_pow,
      ← mul_div_mul_left (1 : ℝ) (ζ ^ N) hNpos.ne', mul_one]
  -- Hence `v * exp v < N` and `v < W(N)`.
  have hvexp : v * Real.exp v < N := by
    have h2 : Real.exp v < Real.exp ℓ := Real.exp_lt_exp.2 hℓv
    rw [hexpℓ] at h2
    have h3 := mul_lt_mul_of_pos_left h2 hv0
    rwa [mul_div_cancel₀ _ hv0.ne'] at h3
  obtain ⟨hW0, hWeq⟩ := lambertW_spec (x := (N : ℝ)) hNpos.le
  have hWpos : 0 < lambertW N := lambertW_pos hNpos
  have hvW : v < lambertW N := by
    by_contra hnot
    push_neg at hnot
    have hle : lambertW N * Real.exp (lambertW N)
        ≤ v * Real.exp v :=
      mul_le_mul hnot (Real.exp_le_exp.2 hnot) (Real.exp_pos _).le hv0.le
    rw [hWeq] at hle
    linarith [hvexp]
  -- `ℓ = log N - log v > W(N)`.
  have hℓlog : ℓ = Real.log N - Real.log v := by
    have h : Real.log (Real.exp ℓ) = Real.log ((N : ℝ) / v) := by
      rw [hexpℓ]
    rw [Real.log_exp, Real.log_div hNpos.ne' hv0.ne'] at h
    exact h
  have hlogN : Real.log (N : ℝ)
      = Real.log (lambertW N) + lambertW N := by
    nth_rewrite 1 [← hWeq]
    rw [Real.log_mul hWpos.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hleft : lambertW N < ℓ := by
    rw [hℓlog, hlogN]
    have hlogv : Real.log v < Real.log (lambertW N) :=
      Real.log_lt_log hv0 hvW
    linarith
  refine ⟨hleft, ?_⟩
  -- Upper bound: `ℓ ≤ v / (1 - u)`.
  have hℓle : ℓ ≤ v / (1 - u) := by
    have hlogle : Real.log (1 / ζ) ≤ 1 / ζ - 1 :=
      Real.log_le_sub_one_of_pos (div_pos one_pos hz.1)
    have h1 : ℓ ≤ (N : ℝ) * (u / ζ) := by
      rw [hℓdef]
      apply mul_le_mul_of_nonneg_left _ hNpos.le
      have h2 : (1 : ℝ) / ζ - 1 = u / ζ := by
        rw [hudef, sub_div, div_self hz.1.ne']
      rwa [h2] at hlogle
    have h3 : (N : ℝ) * (u / ζ) = v / (1 - u) := by
      have h1u : 1 - u = ζ := by rw [hudef]; ring
      rw [h1u, hvdef, ← mul_div_assoc]
    rwa [h3] at h1
  -- `u = exp (-ℓ) < exp (-W(N)) = W(N)/N`.
  have huW : u < lambertW N / N := by
    have hexp_neg : Real.exp (-ℓ) = u := by
      rw [Real.exp_neg, hexpℓ, inv_div, hvdef,
        mul_div_cancel_left₀ u hNpos.ne']
    have hWdiv : lambertW N / (N : ℝ) = Real.exp (-lambertW N) := by
      rw [Real.exp_neg]
      nth_rewrite 2 [← hWeq]
      field_simp [hWpos.ne']
    rw [← hexp_neg, hWdiv]
    exact Real.exp_lt_exp.2 (by linarith [hleft])
  have hWN1 : lambertW N / (N : ℝ) < 1 := by
    have hWdiv : lambertW N / (N : ℝ) = Real.exp (-lambertW N) := by
      rw [Real.exp_neg]
      nth_rewrite 2 [← hWeq]
      field_simp [hWpos.ne']
    rw [hWdiv]
    exact Real.exp_lt_one_iff.2 (by linarith [hWpos])
  calc ℓ ≤ v / (1 - u) := hℓle
    _ < lambertW N / (1 - u) :=
        (div_lt_div_iff_of_pos_right (by linarith [hu1])).2 hvW
    _ < lambertW N / (1 - lambertW N / N) :=
        div_lt_div_of_pos_left hWpos (by linarith [hWN1])
          (by linarith [huW])


/-! ## Theorem A(1): the return gap at the lower end

Throughout, `δ` is in the window, `β = 1/δ`, `N = lowerN δ` and
`r = X/(X-1)`.  The definition of `N` says `β^(N-1) < r ≤ β^N`.
Along the forced path, `s_k = (X-1)/δ^k` as long as the steps are
`L`-steps, and `s_k ≥ δX` iff `r ≤ β^(k+1)`; hence the first
return after `1` is exactly at `N`.  After any return the next
state is at most `s₁`, and states grow by at most a factor `β`
per step, so any two distinct return lengths differ by at least
`N - 1`. -/

/-- In the window, `β² < X/(X-1)` where `β = 1/δ`; hence
`log(X/(X-1))/log β > 2` and `N(δ) ≥ 3` automatically.  Algebra:
`X/(X-1) = (2δ-1)/(δ²+δ-1)`, and
`δ²(2δ-1) - (δ²+δ-1) = (1-δ)(1-2δ²) > 0` since `δ < 2/3`. -/
theorem inv_sq_lt_ratio {δ : ℝ} (hδ : δ ∈ window) :
    (1 / δ) ^ 2 < X δ / (X δ - 1) := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  have hquad : 0 < δ ^ 2 + δ - 1 := quad_pos_of_mem_window hδ
  have hXm1 : X δ - 1 = (δ ^ 2 + δ - 1) / (δ * (1 - δ)) := by
    unfold X
    field_simp [hδ0.ne', (sub_pos.2 hδ1).ne']
    ring
  have hratio : X δ / (X δ - 1) = (2 * δ - 1) / (δ ^ 2 + δ - 1) := by
    rw [hXm1]
    unfold X
    field_simp [hδ0.ne', (sub_pos.2 hδ1).ne', hquad.ne']
  rw [hratio, div_pow, one_pow, div_lt_div_iff₀ (pow_pos hδ0 2) hquad]
  have h1 : (0 : ℝ) < 1 - 2 * δ ^ 2 := by nlinarith [hδ.2, hδ0]
  nlinarith [mul_pos (sub_pos.2 hδ1) h1]

/-- The defining inequalities of `N = lowerN δ` in the window:
`X/(X-1) ≤ β^N`, `β^(N-1) < X/(X-1)` with `β = 1/δ`, and
`N ≥ 3`. -/
theorem lowerN_pow_bounds {δ : ℝ} (hδ : δ ∈ window) :
    X δ / (X δ - 1) ≤ (1 / δ) ^ (lowerN δ)
      ∧ (1 / δ) ^ (lowerN δ - 1) < X δ / (X δ - 1)
      ∧ 3 ≤ lowerN δ := by
  obtain ⟨hδ0, hδ1, hlogβ⟩ := window_bounds hδ
  have hX : 1 < X δ := (window_X_bounds hδ).2.2
  have hβ0 : (0 : ℝ) < 1 / δ := by positivity
  have hr1 : 1 < X δ / (X δ - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hlogr : 0 < Real.log (X δ / (X δ - 1)) := Real.log_pos hr1
  set a : ℝ := Real.log (X δ / (X δ - 1)) / Real.log (1 / δ) with hadef
  have ha0 : 0 ≤ a := div_nonneg hlogr.le hlogβ.le
  have ha_le : a ≤ lowerN δ := Nat.le_ceil a
  have ha_gt : (lowerN δ : ℝ) < a + 1 := Nat.ceil_lt_add_one ha0
  have hlogr_eq : Real.log (X δ / (X δ - 1))
      = a * Real.log (1 / δ) := by
    rw [hadef, div_mul_cancel₀ _ hlogβ.ne']
  -- `N ≥ 3`, since `a > 2` by `inv_sq_lt_ratio`.
  have ha2 : 2 < a := by
    have h2 : Real.log ((1 / δ) ^ 2)
        < Real.log (X δ / (X δ - 1)) :=
      Real.log_lt_log (by positivity) (inv_sq_lt_ratio hδ)
    rw [Real.log_pow] at h2
    rw [hlogr_eq] at h2
    have h3 : (2 : ℝ) * Real.log (1 / δ) < a * Real.log (1 / δ) := by
      push_cast at h2
      linarith [h2]
    exact (mul_lt_mul_right hlogβ).1 h3
  have hN3 : 3 ≤ lowerN δ := by
    have h : (2 : ℝ) < lowerN δ := lt_of_lt_of_le ha2 ha_le
    have h2 : 2 < lowerN δ := by exact_mod_cast h
    omega
  refine ⟨?_, ?_, hN3⟩
  · -- `r ≤ β^N` from `log r ≤ N log β`.
    have hle : Real.log (X δ / (X δ - 1))
        ≤ (lowerN δ : ℝ) * Real.log (1 / δ) := by
      rw [hlogr_eq]
      exact mul_le_mul_of_nonneg_right ha_le hlogβ.le
    calc X δ / (X δ - 1)
        = Real.exp (Real.log (X δ / (X δ - 1))) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((lowerN δ : ℝ) * Real.log (1 / δ)) :=
          Real.exp_le_exp.2 hle
      _ = (1 / δ) ^ (lowerN δ) := by
          rw [Real.exp_nat_mul, Real.exp_log hβ0]
  · -- `β^(N-1) < r` from `(N-1) log β < log r`.
    have hlt : ((lowerN δ - 1 : ℕ) : ℝ) * Real.log (1 / δ)
        < Real.log (X δ / (X δ - 1)) := by
      have hcast : ((lowerN δ - 1 : ℕ) : ℝ) = (lowerN δ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ lowerN δ), Nat.cast_one]
      rw [hcast, hlogr_eq]
      apply mul_lt_mul_of_pos_right _ hlogβ
      linarith [ha_gt]
    calc (1 / δ) ^ (lowerN δ - 1)
        = Real.exp (((lowerN δ - 1 : ℕ) : ℝ)
            * Real.log (1 / δ)) := by
          rw [Real.exp_nat_mul, Real.exp_log hβ0]
      _ < Real.exp (Real.log (X δ / (X δ - 1))) :=
          Real.exp_lt_exp.2 hlt
      _ = X δ / (X δ - 1) := Real.exp_log (by positivity)

/-- Comparison of a state `(X-1)/δ^m` with the hole end `δX`,
in terms of the ratio `X/(X-1)` and `β = 1/δ`:
`δX ≤ (X-1)/δ^m ↔ X/(X-1) ≤ β^(m+1)`. -/
theorem delta_mul_X_le_iff {δ : ℝ} (hδ : δ ∈ window) (m : ℕ) :
    δ * X δ ≤ (X δ - 1) / δ ^ m
      ↔ X δ / (X δ - 1) ≤ (1 / δ) ^ (m + 1) := by
  obtain ⟨hδ0, -, -⟩ := window_bounds hδ
  have hX : 1 < X δ := (window_X_bounds hδ).2.2
  have hpow : (0 : ℝ) < δ ^ (m + 1) := pow_pos hδ0 _
  rw [le_div_iff₀ (pow_pos hδ0 m), div_pow, one_pow,
    div_le_div_iff₀ (by linarith : (0 : ℝ) < X δ - 1) hpow]
  constructor
  · intro h
    have h2 : δ * X δ * δ ^ m = X δ * δ ^ (m + 1) := by
      rw [pow_succ']; ring
    rw [h2] at h
    linarith [h]
  · intro h
    have h2 : δ * X δ * δ ^ m = X δ * δ ^ (m + 1) := by
      rw [pow_succ']; ring
    rw [h2]
    linarith [h]

/-- Strict version of `delta_mul_X_le_iff`:
`(X-1)/δ^m < δX ↔ β^(m+1) < X/(X-1)`. -/
theorem lt_delta_mul_X_iff {δ : ℝ} (hδ : δ ∈ window) (m : ℕ) :
    (X δ - 1) / δ ^ m < δ * X δ
      ↔ (1 / δ) ^ (m + 1) < X δ / (X δ - 1) := by
  obtain ⟨hδ0, -, -⟩ := window_bounds hδ
  have hX : 1 < X δ := (window_X_bounds hδ).2.2
  have hpow : (0 : ℝ) < δ ^ (m + 1) := pow_pos hδ0 _
  rw [div_lt_iff₀ (pow_pos hδ0 m), div_pow, one_pow,
    div_lt_div_iff₀ hpow (by linarith : (0 : ℝ) < X δ - 1)]
  constructor
  · intro h
    have h2 : δ * X δ * δ ^ m = X δ * δ ^ (m + 1) := by
      rw [pow_succ']; ring
    nlinarith [h, h2]
  · intro h
    have h2 : δ * X δ * δ ^ m = X δ * δ ^ (m + 1) := by
      rw [pow_succ']; ring
    nlinarith [h, h2]

/-- The initial segment of the forced path: for `1 ≤ k ≤ N-1`
(`N = lowerN δ`), `s_k = (X-1)/δ^k`; moreover `s_k < δX` for
`k ≤ N-2` and `δX ≤ s_{N-1}`.  So the path climbs by `L`-steps
from `s₁` and first reaches the hole end exactly at index `N-1`. -/
theorem forcedPath_lowerN {δ : ℝ} (hδ : δ ∈ window)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ lowerN δ - 1) :
    forcedPath δ k = (X δ - 1) / δ ^ k
      ∧ (k ≤ lowerN δ - 2 → forcedPath δ k < δ * X δ)
      ∧ (k = lowerN δ - 1 → δ * X δ ≤ forcedPath δ k) := by
  obtain ⟨hδ0, -, -⟩ := window_bounds hδ
  obtain ⟨hr_le, hr_gt, hN3⟩ := lowerN_pow_bounds hδ
  have hβ1 : (1 : ℝ) ≤ 1 / δ := by
    rw [le_div_iff₀ hδ0]
    have := (window_bounds hδ).2.1
    linarith
  induction k with
  | zero => omega
  | succ k ih =>
    -- The formula for `s_{k+1}`.
    have hformula : forcedPath δ (k + 1) = (X δ - 1) / δ ^ (k + 1) := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [forcedPath_one hδ, pow_one]
      · have ih' := ih hkpos (by omega)
        have hL : forcedPath δ k < δ * X δ := ih'.2.1 (by omega)
        rw [forcedPath_succ_of_lt_delta_mul_X hδ hL, ih'.1,
          pow_succ, div_div]
    refine ⟨hformula, fun hk2 => ?_, fun hk_eq => ?_⟩
    · rw [hformula, lt_delta_mul_X_iff hδ]
      calc (1 / δ) ^ (k + 1 + 1) ≤ (1 / δ) ^ (lowerN δ - 1) :=
            pow_le_pow_right₀ hβ1 (by omega)
        _ < X δ / (X δ - 1) := hr_gt
    · rw [hformula, delta_mul_X_le_iff hδ]
      have hexp : k + 1 + 1 = lowerN δ := by omega
      rw [hexp]
      exact hr_le

/-- `N(δ) ∈ Aδ` in the window: the first return after `1`. -/
theorem lowerN_mem_returnSet {δ : ℝ} (hδ : δ ∈ window) :
    lowerN δ ∈ returnSet δ := by
  obtain ⟨-, -, hN3⟩ := lowerN_pow_bounds hδ
  have hX : 1 < X δ := (window_X_bounds hδ).2.2
  refine ⟨lowerN δ - 1, by omega, ?_, fun j hj => ?_⟩
  · exact (forcedPath_lowerN hδ (by omega) le_rfl).2.2 rfl
  · rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · intro hmem
      have h0 : forcedPath δ 0 = X δ := rfl
      rw [h0] at hmem
      linarith [hmem.2]
    · intro hmem
      have hlt : forcedPath δ j < δ * X δ :=
        (forcedPath_lowerN hδ hjpos (by omega)).2.1 (by omega)
      linarith [hmem.1]

/-- `min(Aδ \ {1}) = N(δ)` in the window, as `IsLeast`. -/
theorem isLeast_returnSet_diff_one {δ : ℝ} (hδ : δ ∈ window) :
    IsLeast (returnSet δ \ {1}) (lowerN δ) := by
  obtain ⟨-, -, hN3⟩ := lowerN_pow_bounds hδ
  refine ⟨⟨lowerN_mem_returnSet hδ, by simp; omega⟩, ?_⟩
  intro n hn
  obtain ⟨hnA, hn1⟩ := hn
  simp only [Set.mem_singleton_iff] at hn1
  by_contra hnot
  push_neg at hnot
  obtain ⟨k, rfl, hge, -⟩ := hnA
  have hk1 : 1 ≤ k := by omega
  have hlt : forcedPath δ k < δ * X δ :=
    (forcedPath_lowerN hδ hk1 (by omega)).2.1 (by omega)
  linarith

/-- One forced-path step grows the state by at most a factor
`β = 1/δ`: `s_{k+1} ≤ s_k / δ` (with equality for an `L`-step). -/
theorem forcedPath_succ_le_div {δ : ℝ} (hδ : δ ∈ window) (k : ℕ) :
    forcedPath δ (k + 1) ≤ forcedPath δ k / δ := by
  have hδ0 : 0 < δ := (window_bounds hδ).1
  rcases le_or_lt 1 (forcedPath δ k) with hR | hL
  · rw [forcedPath_succ_of_ge_one hR]
    exact (div_le_div_iff_of_pos_right hδ0).2 (by linarith)
  · rw [forcedPath_succ_of_lt_one hL]

/-- Return gap: any two distinct return lengths in the window
differ by at least `N(δ) - 1`.  In particular consecutive
elements of `Aδ \ {1}` do (Theorem A(1)).  Proof: after a return
at length `m` the next state is at most `s₁` (the return state
must be an `R`-state, else the path stops and there is no later
return), states grow by at most `β` per step, and reaching `δX`
again needs `β^(n-m+1) ≥ X/(X-1)`, i.e. `n - m + 1 ≥ N`. -/
theorem returnSet_gap_lowerN {δ : ℝ} (hδ : δ ∈ window)
    {m n : ℕ} (hm : m ∈ returnSet δ) (hn : n ∈ returnSet δ)
    (hlt : m < n) : lowerN δ - 1 ≤ n - m := by
  obtain ⟨hδ0, -, -⟩ := window_bounds hδ
  obtain ⟨hr_le, hr_gt, hN3⟩ := lowerN_pow_bounds hδ
  obtain ⟨k, rfl, hge_m, hguard_m⟩ := hm
  obtain ⟨l, rfl, hge_n, hguard_n⟩ := hn
  have hkl : k < l := by omega
  -- The return state `s_k` is an `R`-state.
  have hs_k : 1 ≤ forcedPath δ k := by
    by_contra hnot
    push_neg at hnot
    exact hguard_n k hkl ⟨hge_m, hnot⟩
  have hs_next : forcedPath δ (k + 1) ≤ forcedPath δ 1 :=
    forcedPath_succ_le_one_of_ge_one hδ hguard_m hs_k
  -- Growth bound over `t` steps.
  have hgrowth : ∀ t : ℕ,
      forcedPath δ (k + 1 + t) ≤ forcedPath δ (k + 1) / δ ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hstep : forcedPath δ (k + 1 + (t + 1))
          ≤ forcedPath δ (k + 1 + t) / δ := by
        have h := forcedPath_succ_le_div hδ (k + 1 + t)
        have hidx : k + 1 + t + 1 = k + 1 + (t + 1) := by omega
        rwa [hidx] at h
      calc forcedPath δ (k + 1 + (t + 1))
          ≤ forcedPath δ (k + 1 + t) / δ := hstep
        _ ≤ (forcedPath δ (k + 1) / δ ^ t) / δ :=
            (div_le_div_iff_of_pos_right hδ0).2 ih
        _ = forcedPath δ (k + 1) / δ ^ (t + 1) := by
            rw [pow_succ, div_div]
  -- Hence `δX ≤ s_l ≤ (X-1)/δ^(l-k)`.
  have hle : δ * X δ ≤ (X δ - 1) / δ ^ (l - k) := by
    have ht : k + 1 + (l - (k + 1)) = l := by omega
    have h1 : forcedPath δ l
        ≤ forcedPath δ (k + 1) / δ ^ (l - (k + 1)) := by
      have h := hgrowth (l - (k + 1))
      rwa [ht] at h
    have h2 : forcedPath δ (k + 1) / δ ^ (l - (k + 1))
        ≤ (X δ - 1) / δ ^ (l - k) := by
      rw [forcedPath_one hδ] at hs_next
      have hexp : l - k = 1 + (l - (k + 1)) := by omega
      calc forcedPath δ (k + 1) / δ ^ (l - (k + 1))
          ≤ ((X δ - 1) / δ) / δ ^ (l - (k + 1)) :=
            (div_le_div_iff_of_pos_right (pow_pos hδ0 _)).2 hs_next
        _ = (X δ - 1) / δ ^ (l - k) := by
            rw [hexp, pow_add, pow_one, div_div]
    exact le_trans hge_n (le_trans h1 h2)
  -- So `X/(X-1) ≤ β^(l-k+1)`, forcing `l - k + 1 ≥ N`.
  have hratio_le : X δ / (X δ - 1) ≤ (1 / δ) ^ (l - k + 1) :=
    (delta_mul_X_le_iff hδ (l - k)).1 hle
  by_contra hnot
  push_neg at hnot
  have hβ1 : (1 : ℝ) ≤ 1 / δ := by
    rw [le_div_iff₀ hδ0]
    have := (window_bounds hδ).2.1
    linarith
  have hlt2 : (1 / δ) ^ (l - k + 1) < X δ / (X δ - 1) :=
    lt_of_le_of_lt (pow_le_pow_right₀ hβ1 (by omega)) hr_gt
  linarith [hratio_le]


/-! ## Bounds for `Gδ` from the return gap, and the dimension bounds -/

/-- Lower bound for `Gδ`: the terms `n = 1` and `n = N(δ)` alone
give `z + z^N ≤ Gδ(z)` for `0 ≤ z < 1`. -/
theorem add_pow_le_G {δ z : ℝ} (hδ : δ ∈ window)
    (hz0 : 0 ≤ z) (hz1 : z < 1) :
    z + z ^ (lowerN δ) ≤ G δ z := by
  obtain ⟨-, -, hN3⟩ := lowerN_pow_bounds hδ
  have h := sum_pow_finset_returnSet_le_G (δ := δ) hz0 hz1
    (F := {1, lowerN δ}) (by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact one_mem_returnSet hδ
      · exact lowerN_mem_returnSet hδ)
  rwa [Finset.sum_pair (by omega : (1 : ℕ) ≠ lowerN δ), pow_one] at h

/-- Upper bound for `Gδ` from the return gap: distinct return
lengths differ by at least `N-1`, so `Aδ` injects into the
arithmetic progression `1, N, 2N-1, …` via
`n ↦ (n-1)/(N-1)`, and `Gδ(z) ≤ z/(1 - z^(N-1))` for
`0 ≤ z < 1`. -/
theorem G_le_of_gap_lowerN {δ z : ℝ} (hδ : δ ∈ window)
    (hz0 : 0 ≤ z) (hz1 : z < 1) :
    G δ z ≤ z / (1 - z ^ (lowerN δ - 1)) := by
  obtain ⟨-, -, hN3⟩ := lowerN_pow_bounds hδ
  set d : ℕ := lowerN δ - 1 with hddef
  have hd : 2 ≤ d := by omega
  set g : ℕ → ℝ := fun j => z ^ (1 + j * d) with hgdef
  have hg_eq : g = fun j => z * (z ^ d) ^ j := by
    funext j
    simp only [hgdef, pow_add, pow_one, ← pow_mul, mul_comm j d]
  have hq0 : 0 ≤ z ^ d := pow_nonneg hz0 d
  have hq1 : z ^ d < 1 := pow_lt_one₀ hz0 hz1 (by omega : d ≠ 0)
  have hgsumm : Summable g := by
    rw [hg_eq]
    exact (summable_geometric_of_lt_one hq0 hq1).mul_left z
  have hbound : G δ z ≤ ∑' j, g j := by
    unfold G
    apply tsum_le_tsum_of_inj
      (fun n : returnSet δ => ((n : ℕ) - 1) / d)
    · -- Injectivity, from the return gap.
      intro a b hab
      apply Subtype.ext
      have ha1 : 1 ≤ (a : ℕ) := returnSet_pos a.2
      have hb1 : 1 ≤ (b : ℕ) := returnSet_pos b.2
      have hdiv_bounds : ∀ n : ℕ,
          d * ((n - 1) / d) ≤ n - 1
            ∧ n - 1 < d * ((n - 1) / d) + d := by
        intro n
        have hmod : (n - 1) % d < d := Nat.mod_lt _ (by omega)
        have hdm := Nat.div_add_mod (n - 1) d
        constructor <;> omega
      obtain ⟨ha_lo, ha_hi⟩ := hdiv_bounds (a : ℕ)
      obtain ⟨hb_lo, hb_hi⟩ := hdiv_bounds (b : ℕ)
      simp only [] at hab
      rw [hab] at ha_lo ha_hi
      rcases lt_trichotomy (a : ℕ) (b : ℕ) with h | h | h
      · exfalso
        have hgap := returnSet_gap_lowerN hδ a.2 b.2 h
        omega
      · exact h
      · exfalso
        have hgap := returnSet_gap_lowerN hδ b.2 a.2 h
        omega
    · intro c _
      exact pow_nonneg hz0 _
    · intro n
      have hn1 : 1 ≤ (n : ℕ) := returnSet_pos n.2
      have hle : ((n : ℕ) - 1) / d * d ≤ (n : ℕ) - 1 :=
        Nat.div_mul_le_self _ _
      have hexp : 1 + ((n : ℕ) - 1) / d * d ≤ (n : ℕ) := by omega
      exact pow_le_pow_of_le_one hz0 hz1.le hexp
    · exact summable_G hz0 hz1
    · exact hgsumm
  refine le_trans hbound ?_
  have hsum : (∑' j, g j) = z / (1 - z ^ d) := by
    rw [hg_eq, tsum_mul_left,
      tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
  rw [hsum]

/-- The two-sided dimension bound of Theorem A(1): in the window,
with `N = lowerN δ` and `β = 1/δ`,
`log(1/ζN)/log β ≤ dim(δ) ≤ log(1/ηN)/log β`.
Via `dim = h/log β` (dimension formula) it is enough that
`ηN ≤ z*(δ) ≤ ζN`: `Gδ(ζN) ≥ ζN + ζN^N = 1 = Gδ(z*)` gives
`z* ≤ ζN`, and `Gδ(ηN) ≤ ηN/(1-ηN^(N-1)) = 1` gives `ηN ≤ z*`. -/
theorem theoremA_one_dim_bounds {δ : ℝ} (hδ : δ ∈ window) :
    Real.log (1 / zetaN (lowerN δ)) / Real.log (1 / δ) ≤ dim δ
      ∧ dim δ
          ≤ Real.log (1 / etaN (lowerN δ)) / Real.log (1 / δ) := by
  obtain ⟨-, -, hN3⟩ := lowerN_pow_bounds hδ
  obtain ⟨hδ0, -, hlogβ⟩ := window_bounds hδ
  obtain ⟨hzstar, hGstar⟩ := zStar_spec hδ
  obtain ⟨hzeta, hzetaeq⟩ := zetaN_spec (N := lowerN δ) (by omega)
  obtain ⟨heta, hetaeq⟩ := etaN_spec (N := lowerN δ) (by omega)
  -- `z*(δ) ≤ ζN`.
  have hz_le_zeta : zStar δ ≤ zetaN (lowerN δ) := by
    by_contra hnot
    push_neg at hnot
    have h1 : G δ (zetaN (lowerN δ)) < 1 :=
      G_lt_one_of_lt_zStar hδ hzeta.1.le hnot
    have h2 := add_pow_le_G hδ hzeta.1.le hzeta.2
    rw [hzetaeq] at h2
    linarith
  -- `ηN ≤ z*(δ)`.
  have heta_le_z : etaN (lowerN δ) ≤ zStar δ := by
    by_contra hnot
    push_neg at hnot
    have h1 : 1 < G δ (etaN (lowerN δ)) :=
      one_lt_G_of_zStar_lt hδ hnot heta.2
    have h2 := G_le_of_gap_lowerN hδ heta.1.le heta.2
    have htrans : etaN (lowerN δ)
        + etaN (lowerN δ) ^ (lowerN δ - 1) = 1 :=
      etaRoot_eq (by omega) heta hetaeq
    have hden : 1 - etaN (lowerN δ) ^ (lowerN δ - 1)
        = etaN (lowerN δ) := by linarith
    rw [hden, div_self heta.1.ne'] at h2
    linarith
  -- Convert to `h` and divide by `log β`.
  have hformula := (known_lu_steiner_zou_dimension_formula hδ).1
  have hlow : Real.log (1 / zetaN (lowerN δ)) ≤ h δ := by
    rw [one_div, Real.log_inv]
    unfold h
    have hlog : Real.log (zStar δ) ≤ Real.log (zetaN (lowerN δ)) :=
      Real.log_le_log hzstar.1 hz_le_zeta
    linarith
  have hhigh : h δ ≤ Real.log (1 / etaN (lowerN δ)) := by
    rw [one_div, Real.log_inv]
    unfold h
    have hlog : Real.log (etaN (lowerN δ)) ≤ Real.log (zStar δ) :=
      Real.log_le_log heta.1 heta_le_z
    linarith
  constructor
  · rw [hformula]
    exact (div_le_div_iff_of_pos_right hlogβ).2 hlow
  · rw [hformula]
    exact (div_le_div_iff_of_pos_right hlogβ).2 hhigh

/-- Equality on the left in Theorem A(1) holds exactly when
`Aδ = {1, N}`: equality forces `z*(δ) = ζN`, hence
`Gδ(ζN) = 1 = ζN + ζN^N`, leaving no room for a third return
length; conversely if `Aδ = {1, N}` then `Gδ(z) = z + z^N`, so
`z*(δ)` is the root `ζN`. -/
theorem theoremA_one_eq_iff {δ : ℝ} (hδ : δ ∈ window) :
    Real.log (1 / zetaN (lowerN δ)) / Real.log (1 / δ) = dim δ
      ↔ returnSet δ = {1, lowerN δ} := by
  obtain ⟨-, -, hN3⟩ := lowerN_pow_bounds hδ
  obtain ⟨hδ0, -, hlogβ⟩ := window_bounds hδ
  obtain ⟨hzstar, hGstar⟩ := zStar_spec hδ
  obtain ⟨hzeta, hzetaeq⟩ := zetaN_spec (N := lowerN δ) (by omega)
  have hformula := (known_lu_steiner_zou_dimension_formula hδ).1
  constructor
  · intro heq
    -- Equality gives `z*(δ) = ζN`.
    have hlog_eq : Real.log (1 / zetaN (lowerN δ)) = h δ := by
      rw [hformula] at heq
      exact mul_right_cancel₀ hlogβ.ne'
        ((div_eq_div_iff hlogβ.ne' hlogβ.ne').1 heq)
    have hz_eq : zStar δ = zetaN (lowerN δ) := by
      have h1 : Real.log (zStar δ)
          = Real.log (zetaN (lowerN δ)) := by
        rw [one_div, Real.log_inv] at hlog_eq
        unfold h at hlog_eq
        linarith
      have h2 := congrArg Real.exp h1
      rwa [Real.exp_log hzstar.1, Real.exp_log hzeta.1] at h2
    have hGzeta : G δ (zetaN (lowerN δ)) = 1 := by
      rw [← hz_eq]; exact hGstar
    -- No third return length.
    apply Set.Subset.antisymm
    · intro n hn
      by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hnot
      push_neg at hnot
      obtain ⟨hn1, hnN⟩ := hnot
      have hsum := sum_pow_finset_returnSet_le_G (δ := δ)
        hzeta.1.le hzeta.2 (F := {1, lowerN δ, n}) (by
          intro m hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact one_mem_returnSet hδ
          · exact lowerN_mem_returnSet hδ
          · exact hn)
      rw [hGzeta] at hsum
      have hsum_eq : (∑ m ∈ ({1, lowerN δ, n} : Finset ℕ),
            zetaN (lowerN δ) ^ m)
          = zetaN (lowerN δ) + zetaN (lowerN δ) ^ (lowerN δ)
            + zetaN (lowerN δ) ^ n := by
        rw [Finset.sum_insert (by
              simp only [Finset.mem_insert, Finset.mem_singleton]
              push_neg
              exact ⟨by omega, hn1.symm⟩),
          Finset.sum_pair (by
            intro h; exact hnN h.symm), pow_one]
        ring
      rw [hsum_eq, hzetaeq] at hsum
      have hpow : 0 < zetaN (lowerN δ) ^ n := pow_pos hzeta.1 n
      linarith
    · intro n hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl
      · exact one_mem_returnSet hδ
      · exact lowerN_mem_returnSet hδ
  · intro hA
    -- `Gδ(z) = z + z^N`, so `z*(δ) = ζN` by uniqueness.
    have hG : ∀ z : ℝ, G δ z = z + z ^ (lowerN δ) := by
      intro z
      unfold G
      have htsum : (∑' n : returnSet δ, z ^ (n : ℕ))
          = ∑ n ∈ ({⟨1, one_mem_returnSet hδ⟩,
              ⟨lowerN δ, lowerN_mem_returnSet hδ⟩}
              : Finset (returnSet δ)), z ^ (n : ℕ) := by
        apply tsum_eq_sum
        intro b hb
        exfalso
        apply hb
        have hbA : (b : ℕ) ∈ ({1, lowerN δ} : Set ℕ) := by
          rw [← hA]; exact b.2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hbA
        rcases hbA with h | h
        · have : b = ⟨1, one_mem_returnSet hδ⟩ := Subtype.ext h
          rw [this]
          simp
        · have : b = ⟨lowerN δ, lowerN_mem_returnSet hδ⟩ :=
            Subtype.ext h
          rw [this]
          simp
      rw [htsum, Finset.sum_pair (by
        intro h
        have h1 : (1 : ℕ) = lowerN δ := congrArg Subtype.val h
        omega)]
      simp [pow_one]
    have hz_eq : zStar δ = zetaN (lowerN δ) := by
      apply zetaN_unique (by omega) hzstar
      rw [← hGstar, hG]
    rw [hformula]
    congr 1
    rw [one_div, Real.log_inv, ← hz_eq]
    rfl

/-- Theorem A(1), assembled.  The paper assumes `N ≥ 3`; in the
window this is automatic (`lowerN_pow_bounds`), so the hypothesis
is not needed for the proof.  "Consecutive elements differ by at
least `N-1`" is stated in the stronger form that any two distinct
return lengths do. -/
theorem theoremA_one {δ : ℝ} (hδ : δ ∈ window)
    (_hN : 3 ≤ lowerN δ) :
    IsLeast (returnSet δ \ {1}) (lowerN δ)
      ∧ (∀ m ∈ returnSet δ, ∀ n ∈ returnSet δ, m < n →
          lowerN δ - 1 ≤ n - m)
      ∧ Real.log (1 / zetaN (lowerN δ)) / Real.log (1 / δ) ≤ dim δ
      ∧ dim δ
          ≤ Real.log (1 / etaN (lowerN δ)) / Real.log (1 / δ)
      ∧ (Real.log (1 / zetaN (lowerN δ)) / Real.log (1 / δ) = dim δ
          ↔ returnSet δ = {1, lowerN δ}) :=
  ⟨isLeast_returnSet_diff_one hδ,
   fun _ hm _ hn hlt => returnSet_gap_lowerN hδ hm hn hlt,
   (theoremA_one_dim_bounds hδ).1,
   (theoremA_one_dim_bounds hδ).2,
   theoremA_one_eq_iff hδ⟩

/-! ## Large-argument bounds for Lambert's `W`

The equation `W x * exp (W x) = x` gives, for `x > 0`,
`log x = W x + log (W x)`.  All the large-argument estimates below
are read off from this identity and monotonicity; no derivative of
`W` is needed.  In particular
`log x - log log x ≤ W x ≤ log x` for `x ≥ e`, and
`|W y - W x| ≤ |log y - log x|` for `x, y > 0`. -/

/-- For `x > 0`, `log x = log (W x) + W x`. -/
theorem log_lambertW_add {x : ℝ} (hx : 0 < x) :
    Real.log x = Real.log (lambertW x) + lambertW x := by
  obtain ⟨-, hWeq⟩ := lambertW_spec hx.le
  nth_rewrite 1 [← hWeq]
  rw [Real.log_mul (lambertW_pos hx).ne' (Real.exp_pos _).ne',
    Real.log_exp]

/-- `W x ≥ 1` for `x ≥ e`. -/
theorem one_le_lambertW {x : ℝ} (hx : Real.exp 1 ≤ x) :
    1 ≤ lambertW x := by
  have hx0 : 0 ≤ x := le_trans (Real.exp_pos 1).le hx
  exact (le_lambertW_iff hx0 zero_le_one).2 (by simpa using hx)

/-- Upper bound `W x ≤ log x` for `x ≥ e`. -/
theorem lambertW_le_log {x : ℝ} (hx : Real.exp 1 ≤ x) :
    lambertW x ≤ Real.log x := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hlogW : 0 ≤ Real.log (lambertW x) :=
    Real.log_nonneg (one_le_lambertW hx)
  have h := log_lambertW_add hx0
  linarith

/-- Lower bound `log x - log log x ≤ W x` for `x ≥ e`.  Together
with `lambertW_le_log` this is the usual two-sided large-argument
estimate for `W`. -/
theorem log_sub_log_log_le_lambertW {x : ℝ} (hx : Real.exp 1 ≤ x) :
    Real.log x - Real.log (Real.log x) ≤ lambertW x := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hlogW : Real.log (lambertW x) ≤ Real.log (Real.log x) :=
    Real.log_le_log (lambertW_pos hx0) (lambertW_le_log hx)
  have h := log_lambertW_add hx0
  linarith

/-- `W x ≤ x / 2` for `x ≥ 2`, by the comparison principle:
`(x/2) * exp (x/2) ≥ (x/2) * 2 = x`. -/
theorem lambertW_le_half {x : ℝ} (hx : 2 ≤ x) :
    lambertW x ≤ x / 2 := by
  apply (lambertW_le_iff (by linarith) (by linarith)).2
  have hexp : (2 : ℝ) ≤ Real.exp (x / 2) := by
    calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      _ ≤ Real.exp (x / 2) := Real.exp_le_exp.2 (by linarith)
  calc x = (x / 2) * 2 := by ring
    _ ≤ (x / 2) * Real.exp (x / 2) := by
        apply mul_le_mul_of_nonneg_left hexp (by linarith)

/-- `W` is 1-Lipschitz with respect to `log` on `(0, ∞)`:
`|W y - W x| ≤ |log y - log x|`.  Indeed
`log y - log x = (W y - W x) + (log (W y) - log (W x))` and the
two summands have the same sign. -/
theorem abs_lambertW_sub_le_abs_log_sub {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    |lambertW y - lambertW x| ≤ |Real.log y - Real.log x| := by
  have key : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      lambertW b - lambertW a ≤ Real.log b - Real.log a := by
    intro a b ha hab
    have hWmono : lambertW a ≤ lambertW b :=
      strictMonoOn_lambertW.monotoneOn ha.le (le_trans ha.le hab) hab
    have hlogW : Real.log (lambertW a) ≤ Real.log (lambertW b) :=
      Real.log_le_log (lambertW_pos ha) hWmono
    have h1 := log_lambertW_add ha
    have h2 := log_lambertW_add (lt_of_lt_of_le ha hab)
    linarith
  rcases le_total x y with hxy | hyx
  · have hWmono : lambertW x ≤ lambertW y :=
      strictMonoOn_lambertW.monotoneOn hx.le hy.le hxy
    have hlogmono : Real.log x ≤ Real.log y := Real.log_le_log hx hxy
    rw [abs_of_nonneg (sub_nonneg.2 hWmono),
      abs_of_nonneg (sub_nonneg.2 hlogmono)]
    exact key hx hxy
  · have hWmono : lambertW y ≤ lambertW x :=
      strictMonoOn_lambertW.monotoneOn hy.le hx.le hyx
    have hlogmono : Real.log y ≤ Real.log x := Real.log_le_log hy hyx
    rw [abs_of_nonpos (sub_nonpos.2 hWmono),
      abs_of_nonpos (sub_nonpos.2 hlogmono)]
    have h := key hy hyx
    linarith

/-- `W x → ∞` as `x → ∞`. -/
theorem tendsto_lambertW_atTop :
    Tendsto lambertW atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro a
  filter_upwards [eventually_ge_atTop
      (max a 0 * Real.exp (max a 0))] with x hx
  have hb : 0 ≤ max a 0 := le_max_right a 0
  have hx0 : 0 ≤ x :=
    le_trans (mul_nonneg hb (Real.exp_pos _).le) hx
  have hle : max a 0 ≤ lambertW x := (le_lambertW_iff hx0 hb).2 hx
  exact le_trans (le_max_left a 0) hle

/-- `W x ∼ log x` as `x → ∞`, from
`log x - log log x ≤ W x ≤ log x`. -/
theorem isEquivalent_lambertW_log :
    Asymptotics.IsEquivalent atTop lambertW Real.log := by
  apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).2
  · have hratio0 : Tendsto
        (fun x : ℝ => Real.log (Real.log x) / Real.log x)
        atTop (𝓝 0) := by
      have h := (Real.isLittleO_log_id_atTop.comp_tendsto
        Real.tendsto_log_atTop).tendsto_div_nhds_zero
      simpa [Function.comp_def] using h
    have hleft : Tendsto
        (fun x : ℝ => 1 - Real.log (Real.log x) / Real.log x)
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hratio0
    have hsqueeze : Tendsto
        (fun x : ℝ => lambertW x / Real.log x) atTop (𝓝 1) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft
        tendsto_const_nhds
      · filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
        have hlogx : 1 ≤ Real.log x :=
          (Real.le_log_iff_exp_le
            (lt_of_lt_of_le (Real.exp_pos 1) hx)).2 hx
        have h := (div_le_div_iff_of_pos_right
          (by linarith : (0 : ℝ) < Real.log x)).2
          (log_sub_log_log_le_lambertW hx)
        have heq : (Real.log x - Real.log (Real.log x)) / Real.log x
            = 1 - Real.log (Real.log x) / Real.log x := by
          rw [sub_div, div_self (by linarith : Real.log x ≠ 0)]
        rwa [heq] at h
      · filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
        have hlogx : 1 ≤ Real.log x :=
          (Real.le_log_iff_exp_le
            (lt_of_lt_of_le (Real.exp_pos 1) hx)).2 hx
        exact (div_le_one (by linarith)).2 (lambertW_le_log hx)
    simpa [Pi.div_apply] using hsqueeze
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (Real.log_pos hx).ne'

/-! ## Quantitative form of Theorem A(2)

`theoremA_two` gives `W(N) < N log(1/ζN) < W(N)/(1-W(N)/N)`.
Since `W(N) ≤ log N` and `W(N) ≤ N/2`, the gap to `W(N)` is at
most a constant multiple of `W(N) log N / N`; the same holds for
`ηN = ζ_{N-1}` after rescaling by `N/(N-1)`.  This is the
`O(log N / N)` relative error in Theorem A(2), with an explicit
constant. -/

/-- The gap `w/(1-w/m) - w ≤ 2w²/m` when `0 ≤ w ≤ m/2`. -/
theorem div_one_sub_sub_le {w m : ℝ} (_hw : 0 ≤ w) (hm : 0 < m)
    (hwm : w ≤ m / 2) :
    w / (1 - w / m) - w ≤ 2 * w ^ 2 / m := by
  have hmw : m / 2 ≤ m - w := by linarith
  have heq : w / (1 - w / m) - w = w ^ 2 / (m - w) := by
    have hne : m - w ≠ 0 := by linarith
    field_simp
    ring
  rw [heq]
  calc w ^ 2 / (m - w)
      ≤ w ^ 2 / (m / 2) :=
        div_le_div_of_nonneg_left (sq_nonneg w) (by linarith) hmw
    _ = 2 * w ^ 2 / m := by ring

/-- Quantitative bound for `ζN`: for `N ≥ 3`,
`|N log(1/ζN) - W(N)| ≤ 10 W(N) (log N / N)`
(the constant `10` is crude and shared with the `ηN` bound). -/
theorem abs_nat_mul_log_inv_zetaN_sub_lambertW_le {N : ℕ}
    (hN : 3 ≤ N) :
    |(N : ℝ) * Real.log (1 / zetaN N) - lambertW N|
      ≤ 10 * lambertW N * (Real.log N / N) := by
  obtain ⟨hlow, hhigh⟩ := theoremA_two (by omega : 1 ≤ N)
  have hNreal : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hexpN : Real.exp 1 ≤ (N : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  have hW1 : 1 ≤ lambertW N := one_le_lambertW hexpN
  have hWlelog : lambertW N ≤ Real.log N := lambertW_le_log hexpN
  have hlog1 : 1 ≤ Real.log N :=
    (Real.le_log_iff_exp_le (by linarith)).2 hexpN
  have hWhalf : lambertW N ≤ (N : ℝ) / 2 :=
    lambertW_le_half (by linarith)
  have hrhs : 0 ≤ 10 * lambertW N * (Real.log N / N) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith))
      (div_nonneg (by linarith) (by linarith))
  have hupper : (N : ℝ) * Real.log (1 / zetaN N) - lambertW N
      ≤ 10 * lambertW N * (Real.log N / N) := by
    have hgap := div_one_sub_sub_le (by linarith : (0:ℝ) ≤ lambertW N)
      (by linarith : (0:ℝ) < N) hWhalf
    have h2 : 2 * lambertW N ^ 2 / N
        ≤ 10 * lambertW N * (Real.log N / N) := by
      rw [show 2 * lambertW N ^ 2 / (N : ℝ)
          = 2 * lambertW N * (lambertW N / N) by ring]
      have hdiv : lambertW N / (N : ℝ) ≤ Real.log N / N :=
        (div_le_div_iff_of_pos_right (by linarith)).2 hWlelog
      nlinarith [mul_le_mul_of_nonneg_left hdiv
        (by linarith : (0:ℝ) ≤ 2 * lambertW N),
        mul_nonneg (by linarith : (0:ℝ) ≤ lambertW N)
          (div_nonneg (by linarith : (0:ℝ) ≤ Real.log N)
            (by linarith : (0:ℝ) ≤ N))]
    linarith [hhigh, hgap, h2]
  rw [abs_le]
  constructor <;> linarith [hlow, hupper, hrhs]

/-- The increment `W(N) - W(N-1)` is at most
`2 W(N) (log N / N)` for `N ≥ 4`: by
`|W y - W x| ≤ |log y - log x|` and `log N - log (N-1) ≤ 1/(N-1)`. -/
theorem lambertW_nat_sub_pred_le {N : ℕ} (hN : 4 ≤ N) :
    lambertW N - lambertW ((N : ℝ) - 1)
      ≤ 2 * lambertW N * (Real.log N / N) := by
  have hNreal : (4 : ℝ) ≤ N := by exact_mod_cast hN
  set M : ℝ := (N : ℝ) - 1 with hMdef
  have hM3 : 3 ≤ M := by rw [hMdef]; linarith
  have hMN : M ≤ N := by rw [hMdef]; linarith
  have hMhalf : (N : ℝ) / 2 ≤ M := by rw [hMdef]; linarith
  have hexpN : Real.exp 1 ≤ (N : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  have hWN1 : 1 ≤ lambertW N := one_le_lambertW hexpN
  have hlogN1 : 1 ≤ Real.log N :=
    (Real.le_log_iff_exp_le (by linarith)).2 hexpN
  have hWMleWN : lambertW M ≤ lambertW N :=
    strictMonoOn_lambertW.monotoneOn
      (by simp only [Set.mem_Ici]; linarith)
      (by simp only [Set.mem_Ici]; linarith) hMN
  have h1 : lambertW N - lambertW M ≤ Real.log N - Real.log M := by
    have h := abs_lambertW_sub_le_abs_log_sub
      (x := M) (y := (N : ℝ)) (by linarith) (by linarith)
    have hlogmono : Real.log M ≤ Real.log N :=
      Real.log_le_log (by linarith) hMN
    rwa [abs_of_nonneg (sub_nonneg.2 hWMleWN),
      abs_of_nonneg (sub_nonneg.2 hlogmono)] at h
  have h2 : Real.log N - Real.log M ≤ 1 / M := by
    have heq : Real.log N - Real.log M = Real.log ((N : ℝ) / M) :=
      (Real.log_div (by linarith) (by linarith)).symm
    rw [heq]
    have h := Real.log_le_sub_one_of_pos
      (x := (N : ℝ) / M) (by
        apply div_pos (by linarith) (by linarith))
    have h3 : (N : ℝ) / M - 1 = 1 / M := by
      rw [hMdef]
      field_simp
    linarith [h, h3.le]
  have h3 : (1 : ℝ) / M ≤ 2 / N := by
    rw [div_le_div_iff₀ (by linarith : (0:ℝ) < M)
      (by linarith : (0:ℝ) < N)]
    linarith [hMhalf]
  have h4 : (2 : ℝ) / N ≤ 2 * lambertW N * (Real.log N / N) := by
    have h : (1 : ℝ) ≤ lambertW N * Real.log N :=
      one_le_mul_of_one_le_of_one_le hWN1 hlogN1
    rw [show 2 * lambertW N * (Real.log N / (N : ℝ))
        = (2 / N) * (lambertW N * Real.log N) by ring]
    calc (2 : ℝ) / N = (2 / N) * 1 := by ring
      _ ≤ (2 / N) * (lambertW N * Real.log N) :=
          mul_le_mul_of_nonneg_left h
            (div_nonneg (by norm_num) (by linarith))
  linarith [h1, h2, h3, h4]

/-- Quantitative bound for `ηN`: for `N ≥ 4`,
`|N log(1/ηN) - W(N)| ≤ 100 W(N) (log N / N)`
(the constant is crude).  Via `ηN = ζ_{N-1}`, the `ζ` bound at
`N-1`, and `N log(1/ηN) = (N-1) log(1/ζ_{N-1}) + log(1/ζ_{N-1})`. -/
theorem abs_nat_mul_log_inv_etaN_sub_lambertW_le {N : ℕ}
    (hN : 4 ≤ N) :
    |(N : ℝ) * Real.log (1 / etaN N) - lambertW N|
      ≤ 100 * lambertW N * (Real.log N / N) := by
  have hNreal : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hMreal : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  set M : ℝ := (N : ℝ) - 1 with hMdef
  have hM3 : 3 ≤ M := by rw [hMdef]; linarith
  have hMN : M ≤ N := by rw [hMdef]; linarith
  have hMhalf : (N : ℝ) / 2 ≤ M := by rw [hMdef]; linarith
  rw [etaN_eq_zetaN (by omega : 2 ≤ N)]
  set ℓ : ℝ := Real.log (1 / zetaN (N - 1)) with hℓdef
  have hℓpos : 0 < ℓ := by
    rw [hℓdef]
    apply Real.log_pos
    have hz := (zetaN_spec (N := N - 1) (by omega)).1
    rw [lt_div_iff₀ hz.1]
    linarith [hz.2]
  have hexpM : Real.exp 1 ≤ M := by linarith [Real.exp_one_lt_d9]
  have hexpN : Real.exp 1 ≤ (N : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  have hWM1 : 1 ≤ lambertW M := one_le_lambertW hexpM
  have hWN1 : 1 ≤ lambertW N := one_le_lambertW hexpN
  have hWMleWN : lambertW M ≤ lambertW N :=
    strictMonoOn_lambertW.monotoneOn
      (by simp only [Set.mem_Ici]; linarith)
      (by simp only [Set.mem_Ici]; linarith) hMN
  have hlogN1 : 1 ≤ Real.log N :=
    (Real.le_log_iff_exp_le (by linarith)).2 hexpN
  have hlogM1 : 1 ≤ Real.log M :=
    (Real.le_log_iff_exp_le (by linarith)).2 hexpM
  set u : ℝ := lambertW N * (Real.log N / N) with hudef
  have hu0 : 0 ≤ u :=
    mul_nonneg (by linarith)
      (div_nonneg (by linarith) (by linarith))
  -- The `ζ` bound at `N - 1`, rescaled to the unit `u`.
  have hzeta := abs_nat_mul_log_inv_zetaN_sub_lambertW_le
    (N := N - 1) (by omega : 3 ≤ N - 1)
  rw [hMreal] at hzeta
  have hblog : |M * ℓ - lambertW M| ≤ 20 * u := by
    refine le_trans hzeta ?_
    have hlogdiv : Real.log M / M ≤ 2 * (Real.log N / N) := by
      calc Real.log M / M ≤ Real.log N / ((N : ℝ) / 2) :=
            div_le_div₀ (by linarith)
              (Real.log_le_log (by linarith) hMN)
              (by linarith) hMhalf
        _ = 2 * (Real.log N / N) := by ring
    have hmul : lambertW M * (Real.log M / M) ≤ 2 * u := by
      rw [hudef]
      calc lambertW M * (Real.log M / M)
          ≤ lambertW N * (2 * (Real.log N / N)) :=
            mul_le_mul hWMleWN hlogdiv
              (div_nonneg (by linarith) (by linarith))
              (by linarith)
        _ = 2 * (lambertW N * (Real.log N / N)) := by ring
    linarith [hmul]
  -- The extra term `ℓ = (Mℓ)/M`.
  have hℓle : ℓ ≤ 22 * u := by
    have hb : M * ℓ ≤ lambertW N + 20 * u := by
      have h := abs_le.1 hblog
      linarith [h.2, hWMleWN]
    have hℓ_eq : ℓ = (M * ℓ) / M := by field_simp
    rw [hℓ_eq]
    calc (M * ℓ) / M ≤ (lambertW N + 20 * u) / M :=
          (div_le_div_iff_of_pos_right
            (by linarith : (0:ℝ) < M)).2 hb
      _ = lambertW N / M + 20 * u / M := by ring
      _ ≤ 2 * u + 20 * u := by
          have h1 : lambertW N / M ≤ 2 * u := by
            rw [hudef]
            calc lambertW N / M ≤ lambertW N / ((N : ℝ) / 2) :=
                  div_le_div_of_nonneg_left (by linarith)
                    (by linarith) hMhalf
              _ = 2 * (lambertW N / N) := by ring
              _ ≤ 2 * (lambertW N * (Real.log N / N)) := by
                  have h : lambertW N / (N : ℝ)
                      ≤ lambertW N * (Real.log N / N) := by
                    rw [show lambertW N * (Real.log N / (N : ℝ))
                        = (lambertW N / N) * Real.log N by ring]
                    calc lambertW N / (N : ℝ)
                        = (lambertW N / N) * 1 := by ring
                      _ ≤ (lambertW N / N) * Real.log N :=
                          mul_le_mul_of_nonneg_left hlogN1
                            (div_nonneg (by linarith) (by linarith))
                  linarith [h]
          have h2 : 20 * u / M ≤ 20 * u := by
            rw [div_le_iff₀ (by linarith : (0:ℝ) < M)]
            nlinarith [hu0, hM3]
          linarith [h1, h2]
      _ = 22 * u := by ring
  -- Assemble by the triangle inequality.
  have hWdiff : lambertW N - lambertW M
      ≤ 2 * lambertW N * (Real.log N / N) :=
    lambertW_nat_sub_pred_le hN
  have hdecomp : (N : ℝ) * ℓ - lambertW N
      = (M * ℓ - lambertW M) + (lambertW M - lambertW N) + ℓ := by
    rw [hMdef]; ring
  calc |(N : ℝ) * ℓ - lambertW N|
      ≤ |M * ℓ - lambertW M| + |lambertW M - lambertW N| + |ℓ| := by
        rw [hdecomp]
        exact le_trans (abs_add _ _)
          (add_le_add_right (abs_add _ _) _)
    _ ≤ 20 * u + 2 * u + 22 * u := by
        have h1 : |lambertW M - lambertW N| ≤ 2 * u := by
          rw [abs_of_nonpos (sub_nonpos.2 hWMleWN), hudef]
          linarith [hWdiff]
        have h2 : |ℓ| ≤ 22 * u := by
          rw [abs_of_pos hℓpos]
          exact hℓle
        linarith [hblog, h1, h2]
    _ ≤ 100 * lambertW N * (Real.log N / N) := by
        rw [hudef]
        nlinarith [hu0]

/-- Theorem A(2), second part, in `IsBigO` form:
`N log(1/ηN) - W(N) = O(W(N) log N / N)` as `N → ∞`, i.e.
`N log(1/ηN) = W(N) (1 + O(log N / N))`. -/
theorem theoremA_two_eta_isBigO :
    (fun N : ℕ => (N : ℝ) * Real.log (1 / etaN N) - lambertW N)
      =O[atTop]
      (fun N : ℕ => lambertW N * (Real.log N / N)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨100, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with N hN
  have h := abs_nat_mul_log_inv_etaN_sub_lambertW_le hN
  have hNreal : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hexpN : Real.exp 1 ≤ (N : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  have hW1 : 1 ≤ lambertW N := one_le_lambertW hexpN
  have hlog1 : 1 ≤ Real.log N :=
    (Real.le_log_iff_exp_le (by linarith)).2 hexpN
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by linarith)
      (div_nonneg (by linarith) (by linarith)) : (0:ℝ) ≤
      lambertW N * (Real.log N / N))]
  calc |(N : ℝ) * Real.log (1 / etaN N) - lambertW N|
      ≤ 100 * lambertW N * (Real.log N / N) := h
    _ = 100 * (lambertW N * (Real.log N / N)) := by ring

/-- Theorem A(2), second part, as a relative error:
`(N log(1/ηN)) / W(N) - 1 = O(log N / N)` as `N → ∞`. -/
theorem theoremA_two_eta_ratio_isBigO :
    (fun N : ℕ => (N : ℝ) * Real.log (1 / etaN N) / lambertW N - 1)
      =O[atTop] (fun N : ℕ => Real.log N / N) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨100, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with N hN
  have h := abs_nat_mul_log_inv_etaN_sub_lambertW_le hN
  have hNreal : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hexpN : Real.exp 1 ≤ (N : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  have hW1 : 1 ≤ lambertW N := one_le_lambertW hexpN
  have hlog1 : 1 ≤ Real.log N :=
    (Real.le_log_iff_exp_le (by linarith)).2 hexpN
  have heq : (N : ℝ) * Real.log (1 / etaN N) / lambertW N - 1
      = ((N : ℝ) * Real.log (1 / etaN N) - lambertW N)
        / lambertW N := by
    field_simp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, heq, abs_div,
    abs_of_pos (by linarith : (0:ℝ) < lambertW N),
    abs_of_nonneg (div_nonneg (by linarith) (by linarith) :
      (0:ℝ) ≤ Real.log N / N)]
  rw [div_le_iff₀ (by linarith : (0:ℝ) < lambertW N)]
  calc |(N : ℝ) * Real.log (1 / etaN N) - lambertW N|
      ≤ 100 * lambertW N * (Real.log N / N) := h
    _ = 100 * (Real.log N / N) * lambertW N := by ring


/-! ## Theorem A(3): the lower-end asymptotics

Put `ε = δ - 1/φ` and `L = log(1/ε)` (`lowerL` below).  The
paper's proof: `X/(X-1) = (2δ-1)/((δ-1/φ)(δ+φ))`, so
`log(X/(X-1)) = L + O(1)`, hence `N(δ) log β = L + O(1)` and
`N(δ) = L/log φ + O(1)`.  Combined with the dimension bounds of
A(1) and the quantitative A(2) bounds above, this gives
`dim δ = W(L/log φ)/L + O((log L)²/L²)`. -/

/-- `L = log(1/ε)` with `ε = δ - 1/φ` (§4.1). -/
noncomputable def lowerL (δ : ℝ) : ℝ :=
  Real.log (1 / (δ - 1 / φ))

/-- `8/5 < φ < 5/3`. -/
theorem phi_bounds : 8 / 5 < φ ∧ φ < 5 / 3 := by
  have h1 : (11 : ℝ) / 5 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2 : Real.sqrt 5 < 7 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  simp only [φ, goldenRatio]
  constructor <;> linarith

/-- `1/3 ≤ log φ ≤ 1`. -/
theorem log_phi_bounds : 1 / 3 ≤ Real.log φ ∧ Real.log φ ≤ 1 := by
  obtain ⟨hφ1, hφ2⟩ := phi_bounds
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos phi_pos
    have hinv : φ⁻¹ ≤ 2 / 3 := by
      rw [inv_le_iff_one_le_mul₀ phi_pos]
      linarith
    linarith
  · calc Real.log φ ≤ Real.log 2 :=
        Real.log_le_log phi_pos (by linarith)
      _ ≤ 1 := by
          have h := Real.log_le_sub_one_of_pos
            (x := (2 : ℝ)) (by norm_num)
          linarith

/-- In the window, `1/3 ≤ log(1/δ) ≤ 1` (since `3/2 < 1/δ < 2`). -/
theorem log_inv_delta_bounds {δ : ℝ} (hδ : δ ∈ window) :
    1 / 3 ≤ Real.log (1 / δ) ∧ Real.log (1 / δ) ≤ 1 := by
  obtain ⟨hδ0, -, -⟩ := window_bounds hδ
  have hhalf : 1 / 2 < δ := half_lt_of_mem_window hδ
  constructor
  · have h1 : Real.log (3 / 2 : ℝ) ≤ Real.log (1 / δ) := by
      apply Real.log_le_log (by norm_num)
      rw [le_div_iff₀ hδ0]
      linarith [hδ.2]
    have h2 := Real.one_sub_inv_le_log_of_pos
      (x := (3 : ℝ) / 2) (by norm_num)
    norm_num at h2
    linarith
  · calc Real.log (1 / δ) ≤ Real.log 2 := by
          apply Real.log_le_log (by positivity)
          rw [div_le_iff₀ hδ0]
          linarith
      _ ≤ 1 := by
          have h := Real.log_le_sub_one_of_pos
            (x := (2 : ℝ)) (by norm_num)
          linarith

/-- `L = log(1/(δ-1/φ)) → ∞` as `δ ↓ 1/φ`. -/
theorem tendsto_lowerL :
    Tendsto lowerL (𝓝[>] (1 / φ)) atTop := by
  have hε : Tendsto (fun δ : ℝ => δ - 1 / φ)
      (𝓝[>] (1 / φ)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h : Tendsto (fun δ : ℝ => δ - 1 / φ)
          (𝓝 (1 / φ)) (𝓝 0) := by
        have hcont : ContinuousAt (fun δ : ℝ => δ - 1 / φ)
            (1 / φ) :=
          continuousAt_id.sub continuousAt_const
        have h2 : Tendsto (fun δ : ℝ => δ - 1 / φ)
            (𝓝 (1 / φ)) (𝓝 ((1 / φ) - 1 / φ)) := hcont
        rwa [sub_self] at h2
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      simp only [Set.mem_Ioi] at hδ ⊢
      linarith
  have h := Real.tendsto_log_atTop.comp
    (tendsto_inv_nhdsGT_zero.comp hε)
  convert h using 1
  ext δ
  simp [lowerL, one_div]

/-- Eventually (as `δ ↓ 1/φ`) `δ` is in the window. -/
theorem eventually_mem_window :
    ∀ᶠ δ in 𝓝[>] (1 / φ), δ ∈ window := by
  filter_upwards [nhdsWithin_le_nhds
      (Iio_mem_nhds inv_phi_lt_two_thirds),
    self_mem_nhdsWithin] with δ hδ hgt
  exact ⟨hgt, hδ⟩

/-- `log(X/(X-1)) = L + O(1)` in the window, with explicit
constant: `|log(X/(X-1)) - L| ≤ 14`.  Indeed
`X/(X-1) = (2δ-1)/((δ-1/φ)(δ+φ))` and the factor
`(2δ-1)/(δ+φ)` lies in `(1/12, 1)` in the window. -/
theorem abs_log_ratio_sub_lowerL_le {δ : ℝ} (hδ : δ ∈ window) :
    |Real.log (X δ / (X δ - 1)) - lowerL δ| ≤ 14 := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  obtain ⟨hφ1, hφ2⟩ := phi_bounds
  have hδ35 : 3 / 5 < δ := by
    have h : (1 : ℝ) / (5 / 3) < 1 / φ :=
      one_div_lt_one_div_of_lt phi_pos hφ2
    norm_num at h
    linarith [hδ.1]
  have hε : 0 < δ - 1 / φ := sub_pos.2 hδ.1
  have hquad : δ ^ 2 + δ - 1 = (δ - 1 / φ) * (δ + φ) := by
    have hφinv : 1 / φ = φ - 1 := by
      rw [div_eq_iff phi_pos.ne']
      have hsq : φ ^ 2 = φ + 1 := gold_sq
      nlinarith [hsq]
    rw [hφinv]
    linear_combination gold_sq
  have hratio : X δ / (X δ - 1)
      = ((2 * δ - 1) / (δ + φ)) * (1 / (δ - 1 / φ)) := by
    have hXm1 : X δ - 1 = (δ ^ 2 + δ - 1) / (δ * (1 - δ)) := by
      unfold X
      field_simp [hδ0.ne', (sub_pos.2 hδ1).ne']
      ring
    have hquadpos : 0 < δ ^ 2 + δ - 1 :=
      quad_pos_of_mem_window hδ
    calc X δ / (X δ - 1) = (2 * δ - 1) / (δ ^ 2 + δ - 1) := by
          rw [hXm1]
          unfold X
          field_simp [hδ0.ne', (sub_pos.2 hδ1).ne',
            hquadpos.ne']
      _ = (2 * δ - 1) / ((δ - 1 / φ) * (δ + φ)) := by
          rw [hquad]
      _ = ((2 * δ - 1) / (δ + φ)) * (1 / (δ - 1 / φ)) := by
          rw [div_mul_div_comm, mul_one, mul_comm (δ + φ)]
  set f : ℝ := (2 * δ - 1) / (δ + φ) with hfdef
  have hf1 : 1 / 12 < f := by
    rw [hfdef, lt_div_iff₀ (by linarith : (0:ℝ) < δ + φ)]
    linarith [hδ35, hφ2]
  have hf2 : f < 1 := by
    rw [hfdef, div_lt_one (by linarith : (0:ℝ) < δ + φ)]
    linarith [hδ.2, hφ1]
  have hlog : Real.log (X δ / (X δ - 1)) - lowerL δ
      = Real.log f := by
    rw [hratio, Real.log_mul (by linarith : f ≠ 0)
      (by positivity : (1 : ℝ) / (δ - 1 / φ) ≠ 0)]
    simp [lowerL]
  rw [hlog, abs_le]
  constructor
  · have h := Real.log_le_sub_one_of_pos
      (x := f⁻¹) (by positivity)
    rw [Real.log_inv] at h
    have hinv : f⁻¹ < 12 := by
      rw [inv_lt_iff_one_lt_mul₀ (by linarith : (0:ℝ) < f)]
      linarith [hf1]
    linarith
  · have h : Real.log f ≤ 0 :=
      Real.log_nonpos (by linarith) hf2.le
    linarith

/-- `N(δ) log β = L + O(1)` in the window:
`|N(δ) log(1/δ) - L| ≤ 15`. -/
theorem abs_lowerN_mul_log_sub_lowerL_le {δ : ℝ}
    (hδ : δ ∈ window) :
    |(lowerN δ : ℝ) * Real.log (1 / δ) - lowerL δ| ≤ 15 := by
  obtain ⟨hb1, hb2⟩ := log_inv_delta_bounds hδ
  have hb : 0 < Real.log (1 / δ) := by linarith
  have hX : 1 < X δ := (window_X_bounds hδ).2.2
  have hratio1 : 1 < X δ / (X δ - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hlogr : 0 < Real.log (X δ / (X δ - 1)) :=
    Real.log_pos hratio1
  set a : ℝ := Real.log (X δ / (X δ - 1)) / Real.log (1 / δ)
    with hadef
  have ha0 : 0 ≤ a := div_nonneg hlogr.le hb.le
  have hceil1 : a ≤ lowerN δ := Nat.le_ceil a
  have hceil2 : (lowerN δ : ℝ) < a + 1 :=
    Nat.ceil_lt_add_one ha0
  have hD1 : Real.log (X δ / (X δ - 1))
      ≤ (lowerN δ : ℝ) * Real.log (1 / δ) := by
    have h := mul_le_mul_of_nonneg_right hceil1 hb.le
    rwa [hadef, div_mul_cancel₀ _ hb.ne'] at h
  have hD2 : (lowerN δ : ℝ) * Real.log (1 / δ)
      < Real.log (X δ / (X δ - 1)) + 1 := by
    have h := mul_lt_mul_of_pos_right hceil2 hb
    rw [hadef, add_mul, div_mul_cancel₀ _ hb.ne', one_mul] at h
    linarith [h, hb2]
  have h := abs_le.1 (abs_log_ratio_sub_lowerL_le hδ)
  rw [abs_le]
  constructor <;> linarith [h.1, h.2, hD1, hD2]

/-- `N(δ) = L/log φ + O(1)` in the window:
`|N(δ) - L/log φ| ≤ 100`. -/
theorem abs_lowerN_sub_lowerL_div_log_phi_le {δ : ℝ}
    (hδ : δ ∈ window) :
    |(lowerN δ : ℝ) - lowerL δ / Real.log φ| ≤ 100 := by
  obtain ⟨hb1, hb2⟩ := log_inv_delta_bounds hδ
  obtain ⟨hc1, hc2⟩ := log_phi_bounds
  have hb : 0 < Real.log (1 / δ) := by linarith
  have hc : 0 < Real.log φ := by linarith
  obtain ⟨hδ0, -, -⟩ := window_bounds hδ
  -- `ε = δ - 1/φ`, `L ≥ 0` and `ε * L ≤ 1`.
  have hε : 0 < δ - 1 / φ := sub_pos.2 hδ.1
  have hε1 : δ - 1 / φ < 1 := by
    have h1 : (1 : ℝ) / 2 < 1 / φ := by
      have h := one_div_lt_one_div_of_lt phi_pos phi_bounds.2
      norm_num at h
      linarith
    linarith [hδ.2]
  have hL0 : 0 ≤ lowerL δ := by
    unfold lowerL
    apply Real.log_nonneg
    rw [le_div_iff₀ hε]
    linarith
  have hεL : (δ - 1 / φ) * lowerL δ ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos
      (x := 1 / (δ - 1 / φ)) (by positivity)
    have hL : lowerL δ ≤ 1 / (δ - 1 / φ) - 1 := h
    have h2 := mul_le_mul_of_nonneg_left hL hε.le
    rw [mul_sub, mul_one_div_cancel hε.ne'] at h2
    linarith
  -- `0 ≤ log φ - log(1/δ) = log(φδ) = log(1 + φε) ≤ 2ε`.
  have hdiff : 0 ≤ Real.log φ - Real.log (1 / δ)
      ∧ Real.log φ - Real.log (1 / δ) ≤ 2 * (δ - 1 / φ) := by
    have heq : Real.log φ - Real.log (1 / δ)
        = Real.log (1 + φ * (δ - 1 / φ)) := by
      rw [one_div, Real.log_inv]
      have h1 : Real.log φ + Real.log δ = Real.log (φ * δ) :=
        (Real.log_mul phi_pos.ne' hδ0.ne').symm
      have h2 : φ * δ = 1 + φ * (δ - 1 / φ) := by
        field_simp
        ring
      rw [sub_neg_eq_add, h1, h2]
    rw [heq]
    constructor
    · apply Real.log_nonneg
      have h : 0 ≤ φ * (δ - 1 / φ) :=
        mul_nonneg phi_pos.le hε.le
      linarith
    · have h := Real.log_le_sub_one_of_pos
        (x := 1 + φ * (δ - 1 / φ)) (by
          have h2 : 0 ≤ φ * (δ - 1 / φ) :=
            mul_nonneg phi_pos.le hε.le
          linarith)
      have hφ2 : φ ≤ 2 := by linarith [phi_bounds.2]
      nlinarith [h, hε, hφ2, phi_pos]
  -- Decomposition and triangle inequality.
  have hD := abs_lowerN_mul_log_sub_lowerL_le hδ
  have heq : (lowerN δ : ℝ) - lowerL δ / Real.log φ
      = ((lowerN δ : ℝ) * Real.log (1 / δ) - lowerL δ)
          / Real.log (1 / δ)
        + lowerL δ * (Real.log φ - Real.log (1 / δ))
          / (Real.log (1 / δ) * Real.log φ) := by
    field_simp
    ring
  calc |(lowerN δ : ℝ) - lowerL δ / Real.log φ|
      ≤ |((lowerN δ : ℝ) * Real.log (1 / δ) - lowerL δ)
            / Real.log (1 / δ)|
        + |lowerL δ * (Real.log φ - Real.log (1 / δ))
            / (Real.log (1 / δ) * Real.log φ)| := by
        rw [heq]
        exact abs_add _ _
    _ ≤ 45 + 18 := by
        have h1 : |((lowerN δ : ℝ) * Real.log (1 / δ)
              - lowerL δ) / Real.log (1 / δ)| ≤ 45 := by
          rw [abs_div, abs_of_pos hb]
          calc |(lowerN δ : ℝ) * Real.log (1 / δ) - lowerL δ|
                / Real.log (1 / δ)
              ≤ 15 / (1 / 3) :=
                div_le_div₀ (by norm_num) hD (by norm_num) hb1
            _ = 45 := by norm_num
        have h2 : |lowerL δ * (Real.log φ - Real.log (1 / δ))
              / (Real.log (1 / δ) * Real.log φ)| ≤ 18 := by
          rw [abs_div, abs_of_pos (mul_pos hb hc),
            abs_of_nonneg (mul_nonneg hL0 hdiff.1)]
          have hnum : lowerL δ * (Real.log φ - Real.log (1 / δ))
              ≤ 2 := by
            have h3 : lowerL δ
                * (Real.log φ - Real.log (1 / δ))
                ≤ 2 * ((δ - 1 / φ) * lowerL δ) := by
              have h4 := mul_le_mul_of_nonneg_left hdiff.2 hL0
              linarith [h4]
            linarith [h3, hεL]
          have hden : (1 : ℝ) / 9
              ≤ Real.log (1 / δ) * Real.log φ := by
            have h4 := mul_le_mul hb1 hc1 (by norm_num)
              (by linarith)
            norm_num at h4 ⊢
            linarith [h4]
          calc lowerL δ * (Real.log φ - Real.log (1 / δ))
                / (Real.log (1 / δ) * Real.log φ)
              ≤ 2 / (1 / 9) :=
                div_le_div₀ (by norm_num) hnum (by norm_num) hden
            _ = 18 := by norm_num
        linarith [h1, h2]
    _ ≤ 100 := by norm_num

/-- `|log y - log x| ≤ |y - x| / min x y` for `x, y > 0`. -/
theorem abs_log_sub_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |Real.log y - Real.log x| ≤ |y - x| / min x y := by
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, abs_of_nonneg
        (sub_nonneg.2 (Real.log_le_log hx hxy)),
      abs_of_nonneg (sub_nonneg.2 hxy)]
    have heq : Real.log y - Real.log x = Real.log (y / x) :=
      (Real.log_div hy.ne' hx.ne').symm
    rw [heq]
    have h := Real.log_le_sub_one_of_pos
      (x := y / x) (div_pos hy hx)
    have h2 : y / x - 1 = (y - x) / x := by
      field_simp
    linarith [h, h2.le]
  · rw [min_eq_right hyx, abs_of_nonpos
        (sub_nonpos.2 (Real.log_le_log hy hyx)),
      abs_of_nonpos (sub_nonpos.2 hyx)]
    have heq : Real.log x - Real.log y = Real.log (x / y) :=
      (Real.log_div hx.ne' hy.ne').symm
    have h := Real.log_le_sub_one_of_pos
      (x := x / y) (div_pos hx hy)
    have h2 : x / y - 1 = (x - y) / y := by
      field_simp
    have heq2 : -(Real.log y - Real.log x)
        = Real.log x - Real.log y := by ring
    have heq3 : (-(y - x)) / y = (x - y) / y := by
      rw [neg_sub]
    rw [heq2, heq3, heq]
    linarith [h, h2.le]

/-- Helper: `|a / d| ≤ A / d₀` if `|a| ≤ A` and `0 < d₀ ≤ d`. -/
theorem abs_div_le_of_le {a A d d₀ : ℝ} (ha : |a| ≤ A)
    (hd₀ : 0 < d₀) (hd : d₀ ≤ d) :
    |a / d| ≤ A / d₀ := by
  rw [abs_div, abs_of_pos (lt_of_lt_of_le hd₀ hd)]
  exact div_le_div₀ (le_trans (abs_nonneg a) ha) ha hd₀ hd

/-- Term 1 in the proof of A(3), as a generic estimate. -/
theorem abs_div_le_unit_of_le {e D L : ℝ} (hLpos : 0 < L)
    (hDhalf : L / 2 ≤ D)
    (he : |e| ≤ 400 * (Real.log L) ^ 2 / (L / 2)) :
    |e / D| ≤ 6400 * ((Real.log L) ^ 2 / L ^ 2) := by
  refine le_trans (abs_div_le_of_le he (by linarith) hDhalf) ?_
  rw [div_le_iff₀ (by linarith : (0:ℝ) < L / 2)]
  have heq : (6400 * ((Real.log L) ^ 2 / L ^ 2)) * (L / 2)
      = 3200 * (Real.log L) ^ 2 / L := by
    field_simp [hLpos.ne']
    ring
  rw [heq, div_le_div_iff₀ (by linarith : (0:ℝ) < L / 2) hLpos]
  nlinarith [sq_nonneg (Real.log L), hLpos]

/-- Term 2 in the proof of A(3), as a generic estimate. -/
theorem abs_div_le_unit_of_le' {w D L : ℝ} (hLpos : 0 < L)
    (hlogL3 : 3 ≤ Real.log L) (hDhalf : L / 2 ≤ D)
    (hw : |w| ≤ 200 / L) :
    |w / D| ≤ 400 * ((Real.log L) ^ 2 / L ^ 2) := by
  refine le_trans (abs_div_le_of_le hw (by linarith) hDhalf) ?_
  rw [div_le_iff₀ (by linarith : (0:ℝ) < L / 2)]
  have heq : (400 * ((Real.log L) ^ 2 / L ^ 2)) * (L / 2)
      = 200 * (Real.log L) ^ 2 / L := by
    field_simp [hLpos.ne']
    ring
  rw [heq, div_le_div_iff₀ hLpos hLpos]
  nlinarith [sq_nonneg (Real.log L), hlogL3, hLpos,
    mul_le_mul_of_nonneg_left
      (show (1:ℝ) ≤ (Real.log L) ^ 2 by nlinarith [hlogL3])
      hLpos.le]

/-- Term 3 in the proof of A(3), as a generic estimate. -/
theorem abs_mul_inv_sub_inv_le_unit {w D L : ℝ} (hLpos : 0 < L)
    (hlogL3 : 3 ≤ Real.log L) (hDhalf : L / 2 ≤ D)
    (hw0 : 0 ≤ w) (hw : w ≤ 2 * Real.log L)
    (hDL : |D - L| ≤ 15) :
    |w * (1 / D - 1 / L)|
      ≤ 60 * ((Real.log L) ^ 2 / L ^ 2) := by
  have hDpos : 0 < D := by linarith
  have hlogL0 : 0 ≤ Real.log L := by linarith
  have heq : w * (1 / D - 1 / L) = w * (L - D) / (D * L) := by
    field_simp [hDpos.ne', hLpos.ne']
  rw [heq, abs_div, abs_of_pos (mul_pos hDpos hLpos),
    abs_mul, abs_of_nonneg hw0]
  calc w * |L - D| / (D * L)
      ≤ (2 * Real.log L * 15) / ((L / 2) * L) := by
        have h1 : |L - D| ≤ 15 := by
          rw [abs_sub_comm]
          exact hDL
        have hnum : w * |L - D| ≤ 2 * Real.log L * 15 := by
          calc w * |L - D| ≤ (2 * Real.log L) * 15 :=
                mul_le_mul hw h1 (abs_nonneg _) (by linarith)
            _ = 2 * Real.log L * 15 := by ring
        exact div_le_div₀ (by
            have h2 := mul_nonneg hlogL0 (by norm_num : (0:ℝ) ≤ 15)
            linarith [h2]) hnum
          (mul_pos (by linarith) hLpos)
          (mul_le_mul hDhalf le_rfl hLpos.le (by linarith))
    _ = 60 * Real.log L / L ^ 2 := by
        field_simp [hLpos.ne']
        ring
    _ ≤ 60 * ((Real.log L) ^ 2 / L ^ 2) := by
        rw [show 60 * ((Real.log L) ^ 2 / L ^ 2)
            = (60 * (Real.log L) ^ 2) / L ^ 2 by ring]
        apply (div_le_div_iff_of_pos_right (pow_pos hLpos 2)).2
        nlinarith [hlogL3, hlogL0]


set_option maxHeartbeats 400000 in
/-- The error `D * dim δ - W(N)` in A(3), where
`D = N(δ) log β`: for `L ≥ 1000` it is at most
`400 (log L)²/(L/2)`.  From the A(1) dimension bounds and the
quantitative A(2) bounds for `ζN` and `ηN`. -/
theorem abs_mul_dim_sub_lambertW_lowerN_le {δ : ℝ}
    (hδ : δ ∈ window) (hL : 1000 ≤ lowerL δ) :
    |((lowerN δ : ℝ) * Real.log (1 / δ)) * dim δ
        - lambertW (lowerN δ)|
      ≤ 400 * (Real.log (lowerL δ)) ^ 2 / (lowerL δ / 2) := by
  obtain ⟨hb1, hb2⟩ := log_inv_delta_bounds hδ
  obtain ⟨hc1, hc2⟩ := log_phi_bounds
  have hb : 0 < Real.log (1 / δ) := by linarith
  have hc : 0 < Real.log φ := by linarith
  set L : ℝ := lowerL δ with hLdef
  set M : ℝ := L / Real.log φ with hMdef
  set N : ℝ := (lowerN δ : ℝ) with hNdef
  set D : ℝ := N * Real.log (1 / δ) with hDdef
  have hL1000 : 1000 ≤ L := hL
  have hLpos : 0 < L := by linarith
  -- `L ≤ M ≤ 3L`.
  have hM1 : L ≤ M := by
    rw [hMdef, le_div_iff₀ hc]
    have h := mul_le_mul_of_nonneg_left hc2 hLpos.le
    linarith [h]
  have hM2 : M ≤ 3 * L := by
    rw [hMdef, div_le_iff₀ hc]
    have h := mul_le_mul_of_nonneg_left hc1
      (show (0:ℝ) ≤ 3 * L by linarith)
    linarith [h]
  have hMpos : 0 < M := by linarith
  -- `|N - M| ≤ 100`, hence bounds for `N`.
  have hNM : |N - M| ≤ 100 :=
    abs_lowerN_sub_lowerL_div_log_phi_le hδ
  have hNM' := abs_le.1 hNM
  have hN900 : 900 ≤ N := by linarith [hNM'.1, hM1]
  have hNhalf : L / 2 ≤ N := by linarith [hNM'.1, hM1]
  have hN4L : N ≤ 4 * L := by linarith [hNM'.2, hM2]
  have hNpos : 0 < N := by linarith
  have hNnat : 4 ≤ lowerN δ := by
    have h : (900 : ℝ) ≤ (lowerN δ : ℝ) := hN900
    have h2 : 900 ≤ lowerN δ := by exact_mod_cast h
    omega
  -- `log L ≥ 3`.
  have hlogL3 : 3 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]
    have hexp1 : Real.exp 1 ≤ 3 := by
      linarith [Real.exp_one_lt_d9]
    have hexp3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hexp3]
    have hpow : (Real.exp 1) ^ 3 ≤ (3 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 3
    norm_num at hpow
    linarith [hpow, hL1000]
  have hlogL0 : 0 ≤ Real.log L := by linarith
  -- `log N ≤ 2 log L` and `W(M) ≤ 2 log L`.
  have hlogN : Real.log N ≤ 2 * Real.log L := by
    calc Real.log N ≤ Real.log (4 * L) :=
          Real.log_le_log hNpos hN4L
      _ = Real.log 4 + Real.log L := by
          rw [Real.log_mul (by norm_num) hLpos.ne']
      _ ≤ 2 * Real.log L := by
          have h : Real.log 4 ≤ 3 := by
            have h2 := Real.log_le_sub_one_of_pos
              (x := (4 : ℝ)) (by norm_num)
            linarith
          linarith
  have hlogN0 : 0 ≤ Real.log N :=
    Real.log_nonneg (by linarith)
  -- Dimension bounds multiplied by `D`.
  obtain ⟨hdim1, hdim2⟩ := theoremA_one_dim_bounds hδ
  have hDdim1 : N * Real.log (1 / zetaN (lowerN δ))
      ≤ D * dim δ := by
    have h := mul_le_mul_of_nonneg_left hdim1
      (mul_nonneg hNpos.le hb.le)
    rw [hDdef]
    have heq : N * Real.log (1 / δ)
        * (Real.log (1 / zetaN (lowerN δ)) / Real.log (1 / δ))
        = N * Real.log (1 / zetaN (lowerN δ)) := by
      field_simp [hb.ne']
      ring
    rwa [heq] at h
  have hDdim2 : D * dim δ
      ≤ N * Real.log (1 / etaN (lowerN δ)) := by
    have h := mul_le_mul_of_nonneg_left hdim2
      (mul_nonneg hNpos.le hb.le)
    rw [hDdef]
    have heq : N * Real.log (1 / δ)
        * (Real.log (1 / etaN (lowerN δ)) / Real.log (1 / δ))
        = N * Real.log (1 / etaN (lowerN δ)) := by
      field_simp [hb.ne']
      ring
    rwa [heq] at h
  -- The error `e = D * dim δ - W(N)`.
  have hWNlelog : lambertW N ≤ Real.log N := by
    apply lambertW_le_log
    linarith [Real.exp_one_lt_d9, hN900]
  have he : |D * dim δ - lambertW N|
      ≤ 400 * (Real.log L) ^ 2 / (L / 2) := by
    have hzeta : |N * Real.log (1 / zetaN (lowerN δ))
          - lambertW N|
        ≤ 10 * lambertW N * (Real.log N / N) :=
      abs_nat_mul_log_inv_zetaN_sub_lambertW_le (by omega : 3 ≤ lowerN δ)
    have heta : |N * Real.log (1 / etaN (lowerN δ))
          - lambertW N|
        ≤ 100 * lambertW N * (Real.log N / N) :=
      abs_nat_mul_log_inv_etaN_sub_lambertW_le hNnat
    have hbound : 100 * lambertW N * (Real.log N / N)
        ≤ 400 * (Real.log L) ^ 2 / (L / 2) := by
      have h1 : lambertW N * (Real.log N / N)
          ≤ 4 * (Real.log L) ^ 2 / (L / 2) := by
        rw [show lambertW N * (Real.log N / N)
            = (lambertW N * Real.log N) / N by ring,
          div_le_div_iff₀ hNpos (by linarith : (0:ℝ) < L / 2)]
        have h2 : lambertW N * Real.log N
            ≤ (2 * Real.log L) * (2 * Real.log L) :=
          mul_le_mul (le_trans hWNlelog hlogN) hlogN hlogN0 (by linarith)
        have h3 := mul_le_mul_of_nonneg_right h2
          (show (0:ℝ) ≤ L / 2 by linarith)
        have h4 := mul_le_mul_of_nonneg_left hNhalf
          (show (0:ℝ) ≤ 4 * (Real.log L) ^ 2 by
            have h5 := sq_nonneg (Real.log L)
            linarith)
        nlinarith [h3, h4]
      calc 100 * lambertW N * (Real.log N / N)
          = 100 * (lambertW N * (Real.log N / N)) := by ring
        _ ≤ 100 * (4 * (Real.log L) ^ 2 / (L / 2)) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = 400 * (Real.log L) ^ 2 / (L / 2) := by ring
    rw [abs_le]
    constructor
    · have h := abs_le.1 hzeta
      -- `N log(1/ζN)` is `N * log ...` with `N = ↑(lowerN δ)`.
      have h' : -(400 * (Real.log L) ^ 2 / (L / 2))
          ≤ N * Real.log (1 / zetaN (lowerN δ)) - lambertW N := by
        have h10 : (10 : ℝ) * lambertW N * (Real.log N / N)
            ≤ 100 * lambertW N * (Real.log N / N) := by
          have hnonneg : 0 ≤ lambertW N * (Real.log N / N) :=
            mul_nonneg (by
              have h3 := lambertW_pos hNpos
              linarith)
              (div_nonneg hlogN0 hNpos.le)
          linarith [hnonneg]
        linarith [h.1, h10, hbound]
      linarith [h', hDdim1]
    · have h := abs_le.1 heta
      linarith [h.2, hbound, hDdim2]
  exact he

set_option maxHeartbeats 400000 in
/-- Pointwise form of Theorem A(3): in the window, once
`L = log(1/(δ-1/φ)) ≥ 1000`,
`|dim δ - W(L/log φ)/L| ≤ 10000 (log L)²/L²`
(the constant is crude). -/
theorem abs_dim_sub_lambertW_div_lowerL_le {δ : ℝ}
    (hδ : δ ∈ window) (hL : 1000 ≤ lowerL δ) :
    |dim δ - lambertW (lowerL δ / Real.log φ) / lowerL δ|
      ≤ 10000 * (Real.log (lowerL δ)) ^ 2 / (lowerL δ) ^ 2 := by
  obtain ⟨hb1, hb2⟩ := log_inv_delta_bounds hδ
  obtain ⟨hc1, hc2⟩ := log_phi_bounds
  have hb : 0 < Real.log (1 / δ) := by linarith
  have hc : 0 < Real.log φ := by linarith
  set L : ℝ := lowerL δ with hLdef
  set M : ℝ := L / Real.log φ with hMdef
  set N : ℝ := (lowerN δ : ℝ) with hNdef
  set D : ℝ := N * Real.log (1 / δ) with hDdef
  have hL1000 : 1000 ≤ L := hL
  have hLpos : 0 < L := by linarith
  -- `L ≤ M ≤ 3L`.
  have hM1 : L ≤ M := by
    rw [hMdef, le_div_iff₀ hc]
    have h := mul_le_mul_of_nonneg_left hc2 hLpos.le
    linarith [h]
  have hM2 : M ≤ 3 * L := by
    rw [hMdef, div_le_iff₀ hc]
    have h := mul_le_mul_of_nonneg_left hc1
      (show (0:ℝ) ≤ 3 * L by linarith)
    linarith [h]
  have hMpos : 0 < M := by linarith
  -- `|N - M| ≤ 100`, hence bounds for `N`.
  have hNM : |N - M| ≤ 100 :=
    abs_lowerN_sub_lowerL_div_log_phi_le hδ
  have hNM' := abs_le.1 hNM
  have hN900 : 900 ≤ N := by linarith [hNM'.1, hM1]
  have hNhalf : L / 2 ≤ N := by linarith [hNM'.1, hM1]
  have hN4L : N ≤ 4 * L := by linarith [hNM'.2, hM2]
  have hNpos : 0 < N := by linarith
  have hNnat : 4 ≤ lowerN δ := by
    have h : (900 : ℝ) ≤ (lowerN δ : ℝ) := hN900
    have h2 : 900 ≤ lowerN δ := by exact_mod_cast h
    omega
  -- `log L ≥ 3`.
  have hlogL3 : 3 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]
    have hexp1 : Real.exp 1 ≤ 3 := by
      linarith [Real.exp_one_lt_d9]
    have hexp3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hexp3]
    have hpow : (Real.exp 1) ^ 3 ≤ (3 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 3
    norm_num at hpow
    linarith [hpow, hL1000]
  have hlogL0 : 0 ≤ Real.log L := by linarith
  -- `log N ≤ 2 log L` and `W(M) ≤ 2 log L`.
  have hlogN : Real.log N ≤ 2 * Real.log L := by
    calc Real.log N ≤ Real.log (4 * L) :=
          Real.log_le_log hNpos hN4L
      _ = Real.log 4 + Real.log L := by
          rw [Real.log_mul (by norm_num) hLpos.ne']
      _ ≤ 2 * Real.log L := by
          have h : Real.log 4 ≤ 3 := by
            have h2 := Real.log_le_sub_one_of_pos
              (x := (4 : ℝ)) (by norm_num)
            linarith
          linarith
  have hlogN0 : 0 ≤ Real.log N :=
    Real.log_nonneg (by linarith)
  have hWM : lambertW M ≤ 2 * Real.log L := by
    have hexpM : Real.exp 1 ≤ M := by
      linarith [Real.exp_one_lt_d9, hM1]
    calc lambertW M ≤ Real.log M := lambertW_le_log hexpM
      _ ≤ Real.log (3 * L) :=
          Real.log_le_log hMpos hM2
      _ = Real.log 3 + Real.log L := by
          rw [Real.log_mul (by norm_num) hLpos.ne']
      _ ≤ 2 * Real.log L := by
          have h : Real.log 3 ≤ 2 := by
            have h2 := Real.log_le_sub_one_of_pos
              (x := (3 : ℝ)) (by norm_num)
            linarith
          linarith
  have hWM0 : 0 ≤ lambertW M := by
    have h := lambertW_pos hMpos
    linarith
  -- `D = N log β`, `|D - L| ≤ 15`, `D ≥ L/2`.
  have hDL : |D - L| ≤ 15 :=
    abs_lowerN_mul_log_sub_lowerL_le hδ
  have hDL' := abs_le.1 hDL
  have hDhalf : L / 2 ≤ D := by linarith [hDL'.1]
  have hDpos : 0 < D := by linarith
  -- Dimension bounds multiplied by `D`.
  obtain ⟨hdim1, hdim2⟩ := theoremA_one_dim_bounds hδ
  have hDdim1 : N * Real.log (1 / zetaN (lowerN δ))
      ≤ D * dim δ := by
    have h := mul_le_mul_of_nonneg_left hdim1
      (mul_nonneg hNpos.le hb.le)
    rw [hDdef]
    have heq : N * Real.log (1 / δ)
        * (Real.log (1 / zetaN (lowerN δ)) / Real.log (1 / δ))
        = N * Real.log (1 / zetaN (lowerN δ)) := by
      field_simp [hb.ne']
      ring
    rwa [heq] at h
  have hDdim2 : D * dim δ
      ≤ N * Real.log (1 / etaN (lowerN δ)) := by
    have h := mul_le_mul_of_nonneg_left hdim2
      (mul_nonneg hNpos.le hb.le)
    rw [hDdef]
    have heq : N * Real.log (1 / δ)
        * (Real.log (1 / etaN (lowerN δ)) / Real.log (1 / δ))
        = N * Real.log (1 / etaN (lowerN δ)) := by
      field_simp [hb.ne']
      ring
    rwa [heq] at h
  -- The error `e = D * dim δ - W(N)`.
  have he : |D * dim δ - lambertW N|
      ≤ 400 * (Real.log L) ^ 2 / (L / 2) :=
    abs_mul_dim_sub_lambertW_lowerN_le hδ hL
  -- Decomposition of the difference.
  have hdecomp : dim δ - lambertW M / L
      = (D * dim δ - lambertW N) / D
        + (lambertW N - lambertW M) / D
        + lambertW M * (1 / D - 1 / L) := by
    field_simp [hDpos.ne', hLpos.ne']
    ring
  have hunit : 0 ≤ (Real.log L) ^ 2 / L ^ 2 :=
    div_nonneg (sq_nonneg _) (sq_nonneg _)
  -- Term 1.
  have hT1 : |(D * dim δ - lambertW N) / D|
      ≤ 6400 * ((Real.log L) ^ 2 / L ^ 2) :=
    abs_div_le_unit_of_le hLpos hDhalf he
  -- Term 2.
  have hT2 : |(lambertW N - lambertW M) / D|
      ≤ 400 * ((Real.log L) ^ 2 / L ^ 2) := by
    have hWdiff : |lambertW N - lambertW M| ≤ 200 / L := by
      calc |lambertW N - lambertW M|
          ≤ |Real.log N - Real.log M| :=
            abs_lambertW_sub_le_abs_log_sub hMpos hNpos
        _ ≤ |N - M| / min M N := abs_log_sub_le hMpos hNpos
        _ ≤ 100 / (L / 2) := by
            apply div_le_div₀ (by norm_num) hNM
              (by linarith)
            exact le_min (by linarith) hNhalf
        _ = 200 / L := by
            field_simp [hLpos.ne']
            norm_num
    exact abs_div_le_unit_of_le' hLpos hlogL3 hDhalf hWdiff
  -- Term 3.
  have hT3 : |lambertW M * (1 / D - 1 / L)|
      ≤ 60 * ((Real.log L) ^ 2 / L ^ 2) :=
    abs_mul_inv_sub_inv_le_unit hLpos hlogL3 hDhalf hWM0 hWM hDL
  calc |dim δ - lambertW M / L|
      ≤ |(D * dim δ - lambertW N) / D|
        + |(lambertW N - lambertW M) / D|
        + |lambertW M * (1 / D - 1 / L)| := by
        rw [hdecomp]
        exact le_trans (abs_add _ _)
          (add_le_add_right (abs_add _ _) _)
    _ ≤ 6400 * ((Real.log L) ^ 2 / L ^ 2)
        + 400 * ((Real.log L) ^ 2 / L ^ 2)
        + 60 * ((Real.log L) ^ 2 / L ^ 2) := by
        linarith [hT1, hT2, hT3]
    _ ≤ 10000 * (Real.log L) ^ 2 / L ^ 2 := by
        have heq : 10000 * (Real.log L) ^ 2 / L ^ 2
            = 10000 * ((Real.log L) ^ 2 / L ^ 2) := by ring
        rw [heq]
        nlinarith [hunit]

/-- Theorem A(3), main estimate, in `IsBigO` form:
`dim δ - W(L/log φ)/L = O((log L)²/L²)` as `δ ↓ 1/φ`,
where `L = log(1/(δ-1/φ))`. -/
theorem theoremA_three_isBigO :
    (fun δ : ℝ => dim δ
        - lambertW (lowerL δ / Real.log φ) / lowerL δ)
      =O[𝓝[>] (1 / φ)]
      (fun δ : ℝ => (Real.log (lowerL δ)) ^ 2 / (lowerL δ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨10000, ?_⟩
  filter_upwards [eventually_mem_window,
    tendsto_lowerL.eventually_ge_atTop 1000] with δ hδ hL
  have h := abs_dim_sub_lambertW_div_lowerL_le hδ hL
  have hnorm : ‖(Real.log (lowerL δ)) ^ 2 / (lowerL δ) ^ 2‖
      = (Real.log (lowerL δ)) ^ 2 / (lowerL δ) ^ 2 := by
    rw [Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  rw [Real.norm_eq_abs, hnorm]
  calc |dim δ - lambertW (lowerL δ / Real.log φ) / lowerL δ|
      ≤ 10000 * (Real.log (lowerL δ)) ^ 2 / (lowerL δ) ^ 2 := h
    _ = 10000 * ((Real.log (lowerL δ)) ^ 2 / (lowerL δ) ^ 2) := by
        ring

/-- Theorem A(3), in particular:
`dim δ ∼ log L / L = log log(1/ε) / log(1/ε)` as `δ ↓ 1/φ`. -/
theorem theoremA_three_isEquivalent :
    Asymptotics.IsEquivalent (𝓝[>] (1 / φ)) dim
      (fun δ : ℝ => Real.log (lowerL δ) / lowerL δ) := by
  have hc : 0 < Real.log φ := by
    have h := log_phi_bounds.1
    linarith
  have hMtop : Tendsto (fun δ : ℝ => lowerL δ / Real.log φ)
      (𝓝[>] (1 / φ)) atTop :=
    tendsto_lowerL.atTop_div_const hc
  -- `W(L/log φ) ∼ log(L/log φ)`.
  have hWlogM : Asymptotics.IsEquivalent (𝓝[>] (1 / φ))
      (fun δ : ℝ => lambertW (lowerL δ / Real.log φ))
      (fun δ : ℝ => Real.log (lowerL δ / Real.log φ)) := by
    have h := isEquivalent_lambertW_log.isLittleO.comp_tendsto hMtop
    exact h
  -- `log(L/log φ) ∼ log L` (they differ by a constant).
  have hlogMlogL : Asymptotics.IsEquivalent (𝓝[>] (1 / φ))
      (fun δ : ℝ => Real.log (lowerL δ / Real.log φ))
      (fun δ : ℝ => Real.log (lowerL δ)) := by
    have hconst : (fun _ : ℝ => -Real.log (Real.log φ))
        =o[𝓝[>] (1 / φ)] (fun δ : ℝ => Real.log (lowerL δ)) := by
      have h := (Real.isLittleO_const_log_atTop
        (c := -Real.log (Real.log φ))).comp_tendsto
        tendsto_lowerL
      exact h
    refine hconst.congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [tendsto_lowerL.eventually_ge_atTop 1]
      with δ hL
    simp only [Pi.sub_apply]
    rw [Real.log_div (by linarith : lowerL δ ≠ 0) hc.ne']
    ring
  have hWMlogL := hWlogM.trans hlogMlogL
  have hdiv : Asymptotics.IsEquivalent (𝓝[>] (1 / φ))
      (fun δ : ℝ => lambertW (lowerL δ / Real.log φ) / lowerL δ)
      (fun δ : ℝ => Real.log (lowerL δ) / lowerL δ) :=
    hWMlogL.div Asymptotics.IsEquivalent.refl
  -- `dim ∼ W(L/log φ)/L`, since the error is `o(W(L/log φ)/L)`.
  have hdimWM : Asymptotics.IsEquivalent (𝓝[>] (1 / φ)) dim
      (fun δ : ℝ => lambertW (lowerL δ / Real.log φ) / lowerL δ) := by
    have hsmall :
        (fun δ : ℝ => (Real.log (lowerL δ)) ^ 2 / (lowerL δ) ^ 2)
          =o[𝓝[>] (1 / φ)]
          (fun δ : ℝ =>
            lambertW (lowerL δ / Real.log φ) / lowerL δ) := by
      apply Asymptotics.isLittleO_of_tendsto'
      · filter_upwards [tendsto_lowerL.eventually_ge_atTop 1000]
          with δ hL
        intro hzero
        exfalso
        have hMpos : 0 < lowerL δ / Real.log φ :=
          div_pos (by linarith) hc
        have hWpos := lambertW_pos hMpos
        have hne : lambertW (lowerL δ / Real.log φ) / lowerL δ
            ≠ 0 :=
          div_ne_zero hWpos.ne' (by linarith)
        exact hne hzero
      · -- The ratio is `(log L)²/(L * W(L/log φ)) ≤ (log L)²/L → 0`.
        have hratio : Tendsto
            (fun δ : ℝ => (Real.log (lowerL δ)) ^ 2 / lowerL δ)
            (𝓝[>] (1 / φ)) (𝓝 0) := by
          have h := (Real.tendsto_pow_log_div_mul_add_atTop
            1 0 2 one_ne_zero).comp tendsto_lowerL
          simpa [Function.comp_def] using h
        apply squeeze_zero'
          (g := fun δ : ℝ => (Real.log (lowerL δ)) ^ 2 / lowerL δ)
        · filter_upwards [tendsto_lowerL.eventually_ge_atTop 1000]
            with δ hL
          have hMpos : 0 < lowerL δ / Real.log φ :=
            div_pos (by linarith) hc
          have hWpos := lambertW_pos hMpos
          apply div_nonneg (div_nonneg (sq_nonneg _)
            (sq_nonneg _))
          exact div_nonneg hWpos.le (by linarith)
        · filter_upwards [tendsto_lowerL.eventually_ge_atTop 1000]
            with δ hL
          have hLpos : 0 < lowerL δ := by linarith
          have hMpos : 0 < lowerL δ / Real.log φ :=
            div_pos hLpos hc
          have hW1 : 1 ≤ lambertW (lowerL δ / Real.log φ) := by
            apply one_le_lambertW
            have hcle : Real.log φ ≤ 1 := log_phi_bounds.2
            have hMge : lowerL δ ≤ lowerL δ / Real.log φ := by
              rw [le_div_iff₀ hc]
              have h := mul_le_mul_of_nonneg_left hcle hLpos.le
              linarith [h]
            linarith [Real.exp_one_lt_d9, hL, hMge]
          have heq : ((Real.log (lowerL δ)) ^ 2 / (lowerL δ) ^ 2)
              / (lambertW (lowerL δ / Real.log φ) / lowerL δ)
              = (Real.log (lowerL δ)) ^ 2
                / (lowerL δ
                  * lambertW (lowerL δ / Real.log φ)) := by
            field_simp [hLpos.ne', (by linarith :
              lambertW (lowerL δ / Real.log φ) ≠ 0)]
            ring
          rw [heq]
          calc (Real.log (lowerL δ)) ^ 2
                / (lowerL δ
                  * lambertW (lowerL δ / Real.log φ))
              ≤ (Real.log (lowerL δ)) ^ 2 / (lowerL δ * 1) := by
                apply div_le_div₀ (sq_nonneg _) le_rfl
                  (mul_pos hLpos one_pos)
                exact mul_le_mul_of_nonneg_left hW1 hLpos.le
            _ = (Real.log (lowerL δ)) ^ 2 / lowerL δ := by
                rw [mul_one]
        · exact hratio
    exact theoremA_three_isBigO.trans_isLittleO hsmall
  exact hdimWM.trans hdiv

/-- Theorem A(2) and (3), assembled: the `O(log N / N)` relative
error for `ηN`, the expansion
`dim δ = W(L/log φ)/L + O((log L)²/L²)` as `δ ↓ 1/φ`
(`L = log(1/(δ-1/φ))`), and in particular
`dim δ ∼ log log(1/ε)/log(1/ε)`. -/
theorem theoremA_two_three :
    ((fun N : ℕ => (N : ℝ) * Real.log (1 / etaN N) / lambertW N - 1)
        =O[atTop] (fun N : ℕ => Real.log N / N))
      ∧ ((fun δ : ℝ => dim δ
            - lambertW (lowerL δ / Real.log φ) / lowerL δ)
          =O[𝓝[>] (1 / φ)]
          (fun δ : ℝ =>
            (Real.log (lowerL δ)) ^ 2 / (lowerL δ) ^ 2))
      ∧ Asymptotics.IsEquivalent (𝓝[>] (1 / φ)) dim
          (fun δ : ℝ => Real.log (lowerL δ) / lowerL δ) :=
  ⟨theoremA_two_eta_ratio_isBigO, theoremA_three_isBigO,
    theoremA_three_isEquivalent⟩

/-! ## §4.1 complete

Theorem A(1), (2) and (3) are all formalised above
(`theoremA_one`, `theoremA_two`, `theoremA_two_eta_ratio_isBigO`,
`theoremA_three_isBigO`, `theoremA_three_isEquivalent`, assembled
in `theoremA_two_three`), with no `sorry` and no new axioms.
-/

end GoldenWindow
