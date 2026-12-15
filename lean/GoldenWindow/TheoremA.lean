import GoldenWindow.Basic

/-!
# Theorem A (§4.1, the lower end): formalisation, stage 8 (part)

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

What is proved in this file (no `sorry`, no new axioms;
`#print axioms theoremA_two` lists only `propext`, `Classical.choice`
and `Quot.sound`):

* the definitions `lowerN`, `zetaN`, `etaN`, `lambertW`, with
  existence/uniqueness of the roots and of `W` on `[0, ∞)`, their
  defining equations, and basic monotonicity of `W`;
* Theorem A(2), first part: both inequalities
  `W(N) < N log(1/ζN) < W(N)/(1 - W(N)/N)` for `N ≥ 1`
  (`theoremA_two`).

Not formalised yet: Theorem A(1), the `O(log N/N)` assertion for
`ηN` in (2), and all of (3).  The formalisation of these is in
progress and is not in this file.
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

end GoldenWindow
