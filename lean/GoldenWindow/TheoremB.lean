import GoldenWindow.TheoremBC

/-!
# Golden-window conjecture: formalisation, stage 9 (part C): Theorem B

Source: Takuya Nemoto, *Resolution of the Golden-Window Conjecture and
Related Results on β-Transformations with a Hole and on the
Trinity-Infinity Series II Game*, 18 November 2026,
Figshare DOI 10.6084/m9.figshare.35050300.

This file proves §4.2 (Theorem B), the upper-end asymptotics

  `lim_{δ ↑ 2/3} (1 - dim δ) / (2/3 - δ) = C = 9 / (M log (3/2))`,

including the second expression for the constant,
`M = ∑_{j ≥ 0} (2/3)^j T^j(1)` with `T = betaTransform (3/2)`
(`M_eq_tsum_betaTransform`), where `M`, `C`, `AStar` are as defined
in `GoldenWindow.TheoremBC`.

The proof follows the paper's §4.2 argument.  With `ε = 2/3 - δ`,
`|H| = 1 - δX = 3ε/(1 - δ)` and `κ = 1 - Gδ(δ)`, identity (F3)
(`G_delta_eq_of_stop`, `G_delta_eq_of_never_stop`) gives
`0 ≤ |H| - κ ≤ δ^{M₀} |H|` once the forced path has not stopped
before step `M₀`; since the states at `δ = 2/3` are
`sₖ = pₖ/2^{k+1}` with `pₖ` odd, in particular `sₖ ≠ 1`, the first
`M₀` states at `δ` follow those at `2/3` for `δ` close, so
`κ/ε → 9`.  Writing `z* = zStar δ`, the factor
`(Gδ(z*) - Gδ(δ))/(z* - δ) = κ/(z* - δ)` is squeezed between
`∑_{n ∈ Aδ} n δ^{n-1}` and `∑_{n ∈ Aδ} n z*^{n-1}` (termwise
factorisation of `bⁿ - aⁿ`), both of which tend to
`∑_{n ∈ A*} n (2/3)^{n-1} = (3/2) M` by the agreement
`Aδ ∩ [1, M₀] = A* ∩ [1, M₀]` for `δ` close and a uniform geometric
tail bound.  Finally `(z* - δ)/(1 - dim δ) → (2/3) log (3/2)`,
from `z* = δ exp((1 - dim δ) log (1/δ))`, and assembling the three
factors gives the limit.  This replaces the paper's mean-value step
`κ = G'δ(ξ)(δ^{dim δ} - δ)` by the equivalent two-sided estimate,
so no differentiability of `Gδ` is needed.
-/

open Set Filter Topology

namespace GoldenWindow

open Classical

/-! ## The second expression for `M`

Paper (§4.2): `M = ∑_{n ∈ A*} n (2/3)^n = ∑_{j ≥ 0} (2/3)^j T^j(1)`,
`T(y) = (3/2)y mod 1`, i.e. `T = betaTransform (3/2)`, by "the
summation identity `∑ n d_{n-1} β^{-n} = ∑ β^{-j} T^j(1)`".
The route here: `sⱼ = (3/2) T^j(1)` along the forced path at
`δ = 2/3`, the digit tail `sⱼ = ∑ᵢ d_{j+i} (2/3)^i`, and counting
`n = #{j : j < n}` in a double series. -/

/-- The forced-path digit takes only the values `0` and `1`. -/
theorem digit_eq_zero_or_one (δ : ℝ) (k : ℕ) :
    digit δ k = 0 ∨ digit δ k = 1 := by
  unfold digit
  split_ifs with hk
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- `T = betaTransform (3/2)` maps `[0, 1]` into itself: it is the
fractional part of `(3/2)y`. -/
theorem betaTransform_three_halves_mem_Icc {y : ℝ}
    (_hy : y ∈ Set.Icc 0 1) :
    betaTransform (3 / 2) y ∈ Set.Icc 0 1 := by
  unfold betaTransform
  constructor
  · have h := Int.floor_le ((3 / 2 : ℝ) * y)
    linarith
  · have h := Int.lt_floor_add_one ((3 / 2 : ℝ) * y)
    linarith

/-- Every iterate `T^j(1)`, `T = betaTransform (3/2)`, lies in
`[0, 1]`. -/
theorem betaTransform_iterate_one_mem_Icc (j : ℕ) :
    (betaTransform (3 / 2))^[j] 1 ∈ Set.Icc 0 1 := by
  induction j with
  | zero => exact ⟨by norm_num, le_refl 1⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact betaTransform_three_halves_mem_Icc ih

/-- Along the forced path at `δ = 2/3`, `sⱼ = (3/2) T^j(1)` with
`T = betaTransform (3/2)`: both sides start at `3/2` and step by
`s ↦ (3/2)(s - d)` where `d = ⌊(3/2) T^j(1)⌋ ∈ {0, 1}` is the
digit. -/
theorem forcedPath_two_thirds_eq (j : ℕ) :
    forcedPath (2 / 3) j
      = (3 / 2) * (betaTransform (3 / 2))^[j] 1 := by
  induction j with
  | zero =>
    show X (2 / 3 : ℝ) = (3 / 2) * 1
    rw [X_two_thirds]; norm_num
  | succ j ih =>
    set y : ℝ := (betaTransform (3 / 2))^[j] 1 with hy
    have hyIcc := betaTransform_iterate_one_mem_Icc j
    rw [← hy] at hyIcc
    have hfloor : (⌊(3 / 2 : ℝ) * y⌋ : ℝ) = digit (2 / 3) j := by
      unfold digit
      rw [ih]
      by_cases hR : 1 ≤ (3 / 2 : ℝ) * y
      · rw [if_pos hR]
        have hfl : ⌊(3 / 2 : ℝ) * y⌋ = 1 := by
          rw [Int.floor_eq_iff]
          constructor
          · exact_mod_cast hR
          · have : (3 / 2 : ℝ) * y ≤ 3 / 2 := by linarith [hyIcc.2]
            exact_mod_cast (by linarith : (3 / 2 : ℝ) * y < 1 + 1)
        rw [hfl]; norm_num
      · rw [if_neg hR]
        push_neg at hR
        have hfl : ⌊(3 / 2 : ℝ) * y⌋ = 0 := by
          rw [Int.floor_eq_iff]
          constructor
          · have : (0 : ℝ) ≤ (3 / 2) * y :=
              mul_nonneg (by norm_num) hyIcc.1
            exact_mod_cast this
          · exact_mod_cast (by linarith : (3 / 2 : ℝ) * y < 0 + 1)
        rw [hfl]; norm_num
    have hstep := forcedPath_eq_digit_add
      (δ := (2 / 3 : ℝ)) (by norm_num) j
    rw [Function.iterate_succ_apply', ← hy]
    show forcedPath (2 / 3) (j + 1)
      = (3 / 2) * ((3 / 2) * y - ⌊(3 / 2 : ℝ) * y⌋)
    linarith [ih, hfloor, hstep]

/-- Finite digit expansion of a general state along the forced
path: `sⱼ = ∑_{i<N} d_{j+i} δ^i + δ^N s_{j+N}`.  This is
`X_eq_sum_digit` started at index `j` instead of `0`. -/
theorem forcedPath_eq_sum_digit_add {δ : ℝ} (hδ0 : δ ≠ 0)
    (j N : ℕ) :
    forcedPath δ j
      = (∑ i ∈ Finset.range N, digit δ (j + i) * δ ^ i)
        + δ ^ N * forcedPath δ (j + N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep := forcedPath_eq_digit_add hδ0 (j + N)
    have hidx : j + (N + 1) = j + N + 1 := by ring
    rw [hidx]
    linear_combination (δ ^ N) * hstep

/-- Digit tail at `δ = 2/3`: `sⱼ = ∑ᵢ d_{j+i} (2/3)^i`, the
remainder `(2/3)^N s_{j+N}` being controlled by
`forcedPath_two_thirds_nonneg_le`. -/
theorem forcedPath_two_thirds_eq_tsum_digit (j : ℕ) :
    forcedPath (2 / 3) j
      = ∑' i : ℕ, digit (2 / 3) (j + i) * (2 / 3 : ℝ) ^ i := by
  have hdigit : ∀ k, 0 ≤ digit (2 / 3) k ∧ digit (2 / 3) k ≤ 1 := by
    intro k
    rcases digit_eq_zero_or_one (2 / 3) k with h | h <;> rw [h] <;>
      constructor <;> norm_num
  have hsumm : Summable
      (fun i => digit (2 / 3) (j + i) * (2 / 3 : ℝ) ^ i) := by
    apply Summable.of_norm_bounded (fun i => (2 / 3 : ℝ) ^ i)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    intro i
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (hdigit (j + i)).1, abs_pow,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    calc digit (2 / 3) (j + i) * (2 / 3 : ℝ) ^ i
        ≤ 1 * (2 / 3 : ℝ) ^ i :=
          mul_le_mul_of_nonneg_right (hdigit (j + i)).2
            (pow_nonneg (by norm_num) _)
      _ = (2 / 3 : ℝ) ^ i := one_mul _
  have hpartial : Tendsto
      (fun N => ∑ i ∈ Finset.range N,
        digit (2 / 3) (j + i) * (2 / 3 : ℝ) ^ i)
      atTop (𝓝 (forcedPath (2 / 3) j)) := by
    have hrem : Tendsto
        (fun N => (2 / 3 : ℝ) ^ N * forcedPath (2 / 3) (j + N))
        atTop (𝓝 0) := by
      apply squeeze_zero_norm
        (a := fun N => (3 / 2 : ℝ) * (2 / 3 : ℝ) ^ N)
      · intro N
        have hb := forcedPath_two_thirds_nonneg_le (j + N)
        rw [Real.norm_eq_abs, abs_mul, abs_pow,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3),
          abs_of_nonneg hb.1]
        calc (2 / 3 : ℝ) ^ N * forcedPath (2 / 3) (j + N)
            ≤ (2 / 3 : ℝ) ^ N * (3 / 2) :=
              mul_le_mul_of_nonneg_left hb.2
                (pow_nonneg (by norm_num) _)
          _ = (3 / 2 : ℝ) * (2 / 3 : ℝ) ^ N := by ring
      · have h := tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 2 / 3)
          (by norm_num : (2 / 3 : ℝ) < 1)
        have := h.const_mul (3 / 2 : ℝ)
        simpa using this
    have heq : (fun N => ∑ i ∈ Finset.range N,
          digit (2 / 3) (j + i) * (2 / 3 : ℝ) ^ i)
        = fun N => forcedPath (2 / 3) j
            - (2 / 3 : ℝ) ^ N * forcedPath (2 / 3) (j + N) := by
      funext N
      have hX := forcedPath_eq_sum_digit_add
        (δ := (2 / 3 : ℝ)) (by norm_num) j N
      linarith
    rw [heq]
    have hlim : Tendsto
        (fun N => forcedPath (2 / 3) j
          - (2 / 3 : ℝ) ^ N * forcedPath (2 / 3) (j + N))
        atTop (𝓝 (forcedPath (2 / 3) j - 0)) :=
      tendsto_const_nhds.sub hrem
    simpa using hlim
  exact (tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat
    hpartial).symm

/-- Splitting a series at `j`: the tail `∑_{n > j} g n` is the
shifted series `∑ᵢ g (j + 1 + i)`. -/
theorem tsum_ite_lt_eq_tsum_add {g : ℕ → ℝ} (hg : Summable g)
    (j : ℕ) :
    (∑' n : ℕ, if j < n then g n else 0)
      = ∑' i : ℕ, g (j + 1 + i) := by
  have hfin : Summable (fun n : ℕ => if n < j + 1 then g n else 0) :=
    summable_of_ne_finset_zero (s := Finset.range (j + 1)) (by
      intro b hb
      rw [Finset.mem_range, not_lt] at hb
      rw [if_neg (not_lt.2 hb)])
  have hsplit : (fun n : ℕ => if j < n then g n else 0)
      = fun n : ℕ => g n - (if n < j + 1 then g n else 0) := by
    funext n
    by_cases hn : j < n
    · rw [if_pos hn, if_neg (by omega : ¬ n < j + 1), sub_zero]
    · rw [if_neg hn, if_pos (by omega : n < j + 1), sub_self]
  rw [hsplit, tsum_sub hg hfin]
  have hhead : (∑' n : ℕ, if n < j + 1 then g n else 0)
      = ∑ n ∈ Finset.range (j + 1), g n := by
    rw [tsum_eq_sum (s := Finset.range (j + 1)) (by
      intro b hb
      rw [Finset.mem_range, not_lt] at hb
      rw [if_neg (not_lt.2 hb)])]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_range] at hn
    rw [if_pos hn]
  rw [hhead]
  have h := sum_add_tsum_nat_add (j + 1) hg
  have hshift : (∑' i : ℕ, g (i + (j + 1)))
      = ∑' i : ℕ, g (j + 1 + i) :=
    tsum_congr (fun i => by rw [add_comm i (j + 1)])
  linarith [h, hshift]

/-- The indicator series of `A*`: with
`g n = if n ∈ AStar then (2/3)^n else 0`, the tail
`∑_{n > j} g n` equals `(2/3)^j T^j(1)`, `T = betaTransform (3/2)`.
Indeed the tail is `∑ᵢ d_{j+i} (2/3)^{j+1+i}
= (2/3)^{j+1} sⱼ = (2/3)^j T^j(1)`. -/
theorem tsum_indicator_AStar_tail (j : ℕ) :
    (∑' n : ℕ, if j < n then
        (if n ∈ AStar then (2 / 3 : ℝ) ^ n else 0) else 0)
      = (2 / 3 : ℝ) ^ j * (betaTransform (3 / 2))^[j] 1 := by
  have hg : Summable
      (fun n : ℕ => if n ∈ AStar then (2 / 3 : ℝ) ^ n else 0) := by
    apply Summable.of_norm_bounded (fun n : ℕ => (2 / 3 : ℝ) ^ n)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    intro n
    by_cases hn : n ∈ AStar
    · rw [if_pos hn, Real.norm_eq_abs, abs_pow,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    · rw [if_neg hn, norm_zero]
      exact pow_nonneg (by norm_num) _
  rw [tsum_ite_lt_eq_tsum_add hg j]
  have hterm : ∀ i : ℕ,
      (if j + 1 + i ∈ AStar then (2 / 3 : ℝ) ^ (j + 1 + i) else 0)
        = digit (2 / 3) (j + i) * (2 / 3 : ℝ) ^ (j + 1 + i) := by
    intro i
    have hmem : j + 1 + i ∈ AStar ↔ digit (2 / 3) (j + i) = 1 := by
      constructor
      · intro h
        have h2 := h.2
        have hidx : j + 1 + i - 1 = j + i := by omega
        rwa [hidx] at h2
      · intro h
        refine ⟨by omega, ?_⟩
        have hidx : j + 1 + i - 1 = j + i := by omega
        rwa [hidx]
    rcases digit_eq_zero_or_one (2 / 3) (j + i) with hd | hd
    · rw [if_neg (fun h => by
        rw [hmem.1 h] at hd; norm_num at hd), hd, zero_mul]
    · rw [if_pos (hmem.2 hd), hd, one_mul]
  rw [tsum_congr hterm]
  have hfactor : (∑' i : ℕ,
        digit (2 / 3) (j + i) * (2 / 3 : ℝ) ^ (j + 1 + i))
      = (2 / 3 : ℝ) ^ (j + 1)
        * ∑' i : ℕ, digit (2 / 3) (j + i) * (2 / 3 : ℝ) ^ i := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro i
    rw [pow_add]
    ring
  rw [hfactor, ← forcedPath_two_thirds_eq_tsum_digit j,
    forcedPath_two_thirds_eq j]
  rw [pow_succ]
  ring

/-- The second expression for `M` (§4.2):
`M = ∑_{j ≥ 0} (2/3)^j T^j(1)`, `T = betaTransform (3/2)`.
Counting `n = #{j : j < n}` in
`M = ∑_{n ∈ A*} n (2/3)^n` and interchanging the double series
gives `M = ∑ⱼ ∑_{n ∈ A*, n > j} (2/3)^n`, and the inner tail is
`(2/3)^j T^j(1)` by `tsum_indicator_AStar_tail`. -/
theorem M_eq_tsum_betaTransform :
    M = ∑' j : ℕ, (2 / 3 : ℝ) ^ j
      * (betaTransform (3 / 2))^[j] 1 := by
  -- The indicator form of the defining series of `M`.
  set g : ℕ → ℝ := fun n =>
    if n ∈ AStar then (2 / 3 : ℝ) ^ n else 0 with hg_def
  have hM : M = ∑' n : ℕ, (n : ℝ) * g n := by
    unfold M
    have hsub := tsum_subtype_eq_of_support_subset
      (f := fun n : ℕ => (n : ℝ) * g n) (s := AStar) (by
        intro n hn
        by_contra hnot
        apply hn
        show (n : ℝ) * g n = 0
        rw [hg_def]
        simp [hnot])
    refine Eq.trans ?_ hsub
    apply tsum_congr
    intro n
    show ((n : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (n : ℕ)
      = ((n : ℕ) : ℝ) * g (n : ℕ)
    rw [hg_def]
    simp [n.2]
  -- The double series `f n j = if j < n then g n else 0`.
  have hgnonneg : ∀ n, 0 ≤ g n := by
    intro n
    show 0 ≤ (if n ∈ AStar then (2 / 3 : ℝ) ^ n else 0)
    split_ifs
    · exact pow_nonneg (by norm_num) _
    · exact le_refl 0
  have hgle : ∀ n, g n ≤ (2 / 3 : ℝ) ^ n := by
    intro n
    show (if n ∈ AStar then (2 / 3 : ℝ) ^ n else 0) ≤ (2 / 3 : ℝ) ^ n
    split_ifs
    · exact le_refl _
    · exact pow_nonneg (by norm_num) _
  have hsumm_ng : Summable (fun n : ℕ => (n : ℝ) * g n) := by
    apply Summable.of_norm_bounded
      (fun n : ℕ => (n : ℝ) * (2 / 3 : ℝ) ^ n)
    · have h := summable_pow_mul_geometric_of_norm_lt_one 1
        (r := (2 / 3 : ℝ)) (by norm_num)
      simpa using h
    · intro n
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (hgnonneg n))]
      exact mul_le_mul_of_nonneg_left (hgle n) (Nat.cast_nonneg n)
  have hsumm_prod : Summable
      (Function.uncurry
        (fun n j : ℕ => if j < n then g n else 0)) := by
    rw [summable_prod_of_nonneg (f :=
      Function.uncurry (fun n j : ℕ => if j < n then g n else 0))
      (by
        rintro ⟨n, j⟩
        show 0 ≤ (if j < n then g n else 0)
        split_ifs
        · exact hgnonneg n
        · exact le_refl 0)]
    constructor
    · intro n
      exact summable_of_ne_finset_zero (s := Finset.range n) (by
        intro b hb
        rw [Finset.mem_range, not_lt] at hb
        show (if b < n then g n else 0) = 0
        rw [if_neg (not_lt.2 hb)])
    · have heq : (fun n : ℕ =>
          ∑' j : ℕ, (if j < n then g n else 0))
          = fun n : ℕ => (n : ℝ) * g n := by
        funext n
        rw [tsum_eq_sum (s := Finset.range n) (by
          intro b hb
          rw [Finset.mem_range, not_lt] at hb
          rw [if_neg (not_lt.2 hb)])]
        rw [Finset.sum_congr rfl (g := fun _ => g n) (by
          intro b hb
          rw [Finset.mem_range] at hb
          rw [if_pos hb])]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      show Summable (fun n : ℕ =>
        ∑' j : ℕ, (if j < n then g n else 0))
      rw [heq]
      exact hsumm_ng
  rw [hM]
  have hcount : (∑' n : ℕ, (n : ℝ) * g n)
      = ∑' n : ℕ, ∑' j : ℕ, (if j < n then g n else 0) := by
    apply tsum_congr
    intro n
    rw [tsum_eq_sum (s := Finset.range n) (by
      intro b hb
      rw [Finset.mem_range, not_lt] at hb
      rw [if_neg (not_lt.2 hb)])]
    rw [Finset.sum_congr rfl (g := fun _ => g n) (by
      intro b hb
      rw [Finset.mem_range] at hb
      rw [if_pos hb])]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hcount, ← tsum_comm hsumm_prod]
  apply tsum_congr
  intro j
  exact tsum_indicator_AStar_tail j

/-! ## The boundary `δ = 2/3`: states, continuity, agreement of `Aδ`

Paper (§4.2): "At `δ = 2/3` the states are `sₖ = pₖ/2^{k+1}` with
`p₀ = 3` and `p_{k+1} = 3(pₖ - dₖ2^{k+1})`, so every `pₖ` is odd
and `sₖ ∉ {0, 1}`.  Hence for each `M₀` the first `M₀` states at
`δ` follow those at `2/3` once `δ` is close, `n*(δ) → ∞`, and
`Aδ ∩ [1, M₀] = A* ∩ [1, M₀]`." -/

/-- Eventually (as `δ ↑ 2/3`) the parameter lies in the window. -/
theorem eventually_window_right :
    ∀ᶠ δ in 𝓝[<] (2 / 3 : ℝ), δ ∈ window := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Ioi_mem_nhds inv_phi_lt_two_thirds] with δ hδ hlt
  exact ⟨hδ, hlt⟩

/-- At `δ = 2/3` every state is `sₖ = pₖ/2^{k+1}` with `pₖ` an
odd integer (§4.2). -/
theorem exists_odd_forcedPath_two_thirds (k : ℕ) :
    ∃ m : ℤ, Odd m
      ∧ forcedPath (2 / 3) k = (m : ℝ) / (2 : ℝ) ^ (k + 1) := by
  induction k with
  | zero =>
    refine ⟨3, ⟨1, by norm_num⟩, ?_⟩
    show X (2 / 3 : ℝ) = (3 : ℝ) / (2 : ℝ) ^ (0 + 1)
    rw [X_two_thirds]; norm_num
  | succ k ih =>
    obtain ⟨m, hm, hs⟩ := ih
    set d : ℤ := if 1 ≤ forcedPath (2 / 3) k then 1 else 0 with hd
    have hdigit : digit (2 / 3) k = (d : ℝ) := by
      unfold digit
      rw [hd]
      split_ifs <;> norm_num
    obtain ⟨a, ha⟩ := hm
    refine ⟨3 * (m - d * 2 ^ (k + 1)),
      ⟨3 * (a - d * 2 ^ k) + 1, by rw [ha]; ring⟩, ?_⟩
    have hstep := forcedPath_eq_digit_add
      (δ := (2 / 3 : ℝ)) (by norm_num) k
    have hs1 : forcedPath (2 / 3) (k + 1)
        = (3 / 2) * (forcedPath (2 / 3) k - digit (2 / 3) k) := by
      linarith [hstep]
    rw [hs1, hs, hdigit]
    push_cast
    field_simp
    ring

/-- At `δ = 2/3` no state equals `1` (§4.2: `sₖ ∉ {0, 1}`), since
the numerator of `sₖ = pₖ/2^{k+1}` is odd.  This is what makes
every comparison at the boundary strict. -/
theorem forcedPath_two_thirds_ne_one (k : ℕ) :
    forcedPath (2 / 3) k ≠ 1 := by
  obtain ⟨m, hm, hs⟩ := exists_odd_forcedPath_two_thirds k
  intro h
  rw [hs, div_eq_one_iff_eq (by positivity)] at h
  have hm_eq : m = (2 : ℤ) ^ (k + 1) := by
    exact_mod_cast h
  obtain ⟨a, ha⟩ := hm
  have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by
    rw [pow_succ]; ring
  omega

/-- Continuity of the forced path at the boundary `δ = 2/3`, at
each fixed index: every branch choice is locally constant because
no boundary state equals `1`.  This is the boundary analogue of
`tendsto_forcedPath_of_ne_one`, which needs `δ ∈ window`. -/
theorem tendsto_forcedPath_two_thirds (k : ℕ) :
    Tendsto (fun δ => forcedPath δ k) (𝓝 (2 / 3 : ℝ))
      (𝓝 (forcedPath (2 / 3) k)) := by
  induction k with
  | zero =>
    show Tendsto (fun δ => forcedPath δ 0) (𝓝 (2 / 3 : ℝ))
      (𝓝 (forcedPath (2 / 3) 0))
    exact (continuousAt_X (by norm_num) (by norm_num)).tendsto
  | succ k ih =>
    have hkne : forcedPath (2 / 3) k ≠ 1 :=
      forcedPath_two_thirds_ne_one k
    rcases lt_or_gt_of_ne hkne with hklt | hkgt
    · have hev : (fun δ' => forcedPath δ' k / δ')
          =ᶠ[𝓝 (2 / 3 : ℝ)] fun δ' => forcedPath δ' (k + 1) := by
        filter_upwards [ih.eventually (Iio_mem_nhds hklt)]
          with δ' hδ'
        exact (forcedPath_succ_of_lt_one hδ').symm
      refine Tendsto.congr' hev ?_
      have hlim := ih.div tendsto_id (by norm_num : (2 / 3 : ℝ) ≠ 0)
      rw [forcedPath_succ_of_lt_one hklt]
      simpa using hlim
    · have hev : (fun δ' => (forcedPath δ' k - 1) / δ')
          =ᶠ[𝓝 (2 / 3 : ℝ)] fun δ' => forcedPath δ' (k + 1) := by
        filter_upwards [ih.eventually (Ioi_mem_nhds hkgt)]
          with δ' hδ'
        exact (forcedPath_succ_of_ge_one hδ'.le).symm
      refine Tendsto.congr' hev ?_
      have hlim := (ih.sub_const 1).div tendsto_id
        (by norm_num : (2 / 3 : ℝ) ≠ 0)
      rw [forcedPath_succ_of_ge_one hkgt.le]
      simpa using hlim

/-- For each `M₀`, once `δ ↑ 2/3` is close the first `M₀` states
at `δ` lie on the same side as at `2/3`: `sₖ(δ) < δX` if
`sₖ(2/3) < 1`, and `sₖ(δ) > 1` if `sₖ(2/3) > 1` (§4.2: "the
first `M₀` states at `δ` follow those at `2/3`"). -/
theorem eventually_side_two_thirds (M₀ : ℕ) :
    ∀ᶠ δ in 𝓝[<] (2 / 3 : ℝ), δ ∈ window ∧ ∀ k < M₀,
      (forcedPath (2 / 3) k < 1 → forcedPath δ k < δ * X δ) ∧
      (1 < forcedPath (2 / 3) k → 1 < forcedPath δ k) := by
  have hside : ∀ k ∈ Finset.range M₀,
      ∀ᶠ δ in 𝓝[<] (2 / 3 : ℝ),
        (forcedPath (2 / 3) k < 1 → forcedPath δ k < δ * X δ) ∧
        (1 < forcedPath (2 / 3) k → 1 < forcedPath δ k) := by
    intro k _
    by_cases hlt : forcedPath (2 / 3) k < 1
    · have hdiff : Tendsto
          (fun δ => forcedPath δ k - δ * X δ) (𝓝[<] (2 / 3 : ℝ))
          (𝓝 (forcedPath (2 / 3) k - 1)) :=
        ((tendsto_forcedPath_two_thirds k).mono_left
          nhdsWithin_le_nhds).sub tendsto_delta_mul_X_right
      filter_upwards [hdiff.eventually
        (Iio_mem_nhds (by linarith : forcedPath (2 / 3) k - 1 < 0))]
        with δ hδ
      exact ⟨fun _ => by linarith, fun hgt => by linarith⟩
    · have hgt : 1 < forcedPath (2 / 3) k :=
        lt_of_le_of_ne (le_of_not_lt hlt)
          (Ne.symm (forcedPath_two_thirds_ne_one k))
      have htend : Tendsto (fun δ => forcedPath δ k)
          (𝓝[<] (2 / 3 : ℝ)) (𝓝 (forcedPath (2 / 3) k)) :=
        (tendsto_forcedPath_two_thirds k).mono_left
          nhdsWithin_le_nhds
      filter_upwards [htend.eventually (Ioi_mem_nhds hgt)]
        with δ hδ
      exact ⟨fun hlt' => by linarith, fun _ => hδ⟩
  filter_upwards [eventually_window_right,
    (eventually_all_finset (Finset.range M₀)).2 hside]
    with δ hδw hside
  exact ⟨hδw, fun k hk => hside k (Finset.mem_range.2 hk)⟩

/-- For each `M₀`, once `δ ↑ 2/3` is close the forced path at `δ`
has not stopped before step `M₀` (the paper's `n*(δ) → ∞`) and
`Aδ ∩ [1, M₀] = A* ∩ [1, M₀]`, in the form
`k + 1 ∈ Aδ ↔ k + 1 ∈ A*` for `k < M₀`. -/
theorem eventually_returnSet_agree (M₀ : ℕ) :
    ∀ᶠ δ in 𝓝[<] (2 / 3 : ℝ), δ ∈ window ∧
      (∀ k < M₀, forcedPath δ k ∉ Set.Ico (δ * X δ) 1) ∧
      (∀ k < M₀, k + 1 ∈ returnSet δ ↔ k + 1 ∈ AStar) := by
  filter_upwards [eventually_side_two_thirds M₀]
    with δ ⟨hδw, hside⟩
  have hδX1 : δ * X δ < 1 := (window_X_bounds hδw).2.1
  have hcase : ∀ k, forcedPath (2 / 3) k < 1
      ∨ 1 < forcedPath (2 / 3) k := by
    intro k
    rcases lt_trichotomy (forcedPath (2 / 3) k) 1 with h | h | h
    · exact Or.inl h
    · exact absurd h (forcedPath_two_thirds_ne_one k)
    · exact Or.inr h
  have hnostop : ∀ k < M₀,
      forcedPath δ k ∉ Set.Ico (δ * X δ) 1 := by
    intro k hk hmem
    rcases hcase k with h | h
    · have := (hside k hk).1 h
      linarith [hmem.1]
    · have := (hside k hk).2 h
      linarith [hmem.2]
  refine ⟨hδw, hnostop, fun k hk => ?_⟩
  have hAStar : k + 1 ∈ AStar ↔ 1 < forcedPath (2 / 3) k := by
    constructor
    · intro hmem
      have hd : digit (2 / 3) k = 1 := by
        have h2 := hmem.2
        rwa [Nat.add_sub_cancel] at h2
      unfold digit at hd
      by_cases hR : 1 ≤ forcedPath (2 / 3) k
      · exact lt_of_le_of_ne hR
          (Ne.symm (forcedPath_two_thirds_ne_one k))
      · rw [if_neg hR] at hd
        norm_num at hd
    · intro hgt
      refine ⟨by omega, ?_⟩
      rw [Nat.add_sub_cancel]
      unfold digit
      rw [if_pos hgt.le]
  have hreturn : k + 1 ∈ returnSet δ
      ↔ δ * X δ ≤ forcedPath δ k := by
    constructor
    · rintro ⟨k', hk', hge, -⟩
      have : k' = k := by omega
      rwa [this] at hge
    · intro hge
      exact ⟨k, rfl, hge,
        fun j hj => hnostop j (lt_trans hj hk)⟩
  rw [hreturn, hAStar]
  rcases hcase k with h | h
  · have hlt := (hside k hk).1 h
    constructor <;> intro hcon <;> linarith
  · have hgt := (hside k hk).2 h
    constructor
    · intro _; exact h
    · intro _; linarith

/-! ## The escape rate `κ = 1 - Gδ(δ)` at the upper end

Paper (§4.2): "By (F3), `κ := 1 - Gδ(δ)` satisfies
`0 ≤ |H| - κ ≤ δ^{n*} |H|`, so `κ = 9ε(1 + o(1))`", where
`ε = 2/3 - δ` and `|H| = 1 - δX = 9ε/(1 + 3ε)`. -/

/-- The (F3) estimate in the form used at the upper end: if the
forced path has not stopped before step `M₀`, then
`0 ≤ Gδ(δ) - δX ≤ δ^{M₀} (1 - δX)`, i.e.
`0 ≤ |H| - κ ≤ δ^{M₀} |H|` for `κ = 1 - Gδ(δ)`,
`|H| = 1 - δX`.  In the stopping case this is
`Gδ(δ) - δX = δ^{k*+1}(1 - s_{k*})` with `k* ≥ M₀` and
`1 - s_{k*} ≤ 1 - δX`; in the non-stopping case `Gδ(δ) = δX`. -/
theorem G_sub_delta_mul_X_bounds {δ : ℝ} (hδ : δ ∈ window)
    {M₀ : ℕ}
    (hno : ∀ k < M₀, forcedPath δ k ∉ Set.Ico (δ * X δ) 1) :
    0 ≤ G δ δ - δ * X δ
      ∧ G δ δ - δ * X δ ≤ δ ^ M₀ * (1 - δ * X δ) := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  have hH : 0 ≤ 1 - δ * X δ :=
    sub_nonneg.2 (window_X_bounds hδ).2.1.le
  by_cases hstop : ∃ k, forcedPath δ k ∈ Set.Ico (δ * X δ) 1
  · obtain ⟨hkstop, hkguard⟩ :
        forcedPath δ (Nat.find hstop) ∈ Set.Ico (δ * X δ) 1 ∧
        ∀ j < Nat.find hstop,
          forcedPath δ j ∉ Set.Ico (δ * X δ) 1 :=
      ⟨Nat.find_spec hstop, fun j hj => Nat.find_min hstop hj⟩
    have hkge : M₀ ≤ Nat.find hstop := by
      by_contra hlt
      push_neg at hlt
      exact hno _ hlt hkstop
    have heq : G δ δ - δ * X δ
        = δ ^ (Nat.find hstop + 1)
          * (1 - forcedPath δ (Nat.find hstop)) := by
      rw [G_delta_eq_of_stop hδ hkstop hkguard]
      ring
    rw [heq]
    constructor
    · exact mul_nonneg (pow_nonneg hδ0.le _)
        (by linarith [hkstop.2])
    · exact mul_le_mul
        (pow_le_pow_of_le_one hδ0.le hδ1.le (by omega))
        (by linarith [hkstop.1])
        (by linarith [hkstop.2])
        (pow_nonneg hδ0.le _)
  · push_neg at hstop
    rw [G_delta_eq_of_never_stop hδ hstop]
    constructor
    · simp
    · simp only [sub_self]
      exact mul_nonneg (pow_nonneg hδ0.le _) hH

/-- In the window `Gδ(δ) < 1` strictly, i.e. `κ = 1 - Gδ(δ) > 0`:
the path does not stop at step `0` (`s₀ = X > 1`), so
`Gδ(δ) - δX ≤ δ(1 - δX) < 1 - δX` by
`G_sub_delta_mul_X_bounds` with `M₀ = 1`. -/
theorem G_delta_lt_one {δ : ℝ} (hδ : δ ∈ window) : G δ δ < 1 := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  have hno : ∀ k < 1,
      forcedPath δ k ∉ Set.Ico (δ * X δ) 1 := by
    intro k hk hmem
    interval_cases k
    change X δ ∈ Set.Ico (δ * X δ) 1 at hmem
    have hX : 1 < X δ := (window_X_bounds hδ).2.2
    linarith [hmem.2]
  have hb := (G_sub_delta_mul_X_bounds hδ hno).2
  have hH : 0 < 1 - δ * X δ :=
    sub_pos.2 (window_X_bounds hδ).2.1
  have hlt : δ ^ 1 * (1 - δ * X δ) < 1 - δ * X δ := by
    rw [pow_one]
    calc δ * (1 - δ * X δ) < 1 * (1 - δ * X δ) :=
          mul_lt_mul_of_pos_right hδ1 hH
      _ = 1 - δ * X δ := one_mul _
  linarith

/-- The hole size at the upper end: `|H| = 1 - δX
= 3(2/3 - δ)/(1 - δ)` in the window (the paper's
`|H| = 9ε/(1 + 3ε)`, `ε = 2/3 - δ`). -/
theorem one_sub_delta_mul_X {δ : ℝ} (hδ : δ ∈ window) :
    1 - δ * X δ = 3 * (2 / 3 - δ) / (1 - δ) := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  rw [delta_mul_X hδ0.ne' hδ1.ne]
  have hne : (1 - δ) ≠ 0 := by linarith
  field_simp
  ring

/-- The escape rate is asymptotic to `9ε`:
`(1 - Gδ(δ))/(2/3 - δ) → 9` as `δ ↑ 2/3` (§4.2:
"`κ = 9ε(1 + o(1))`").  From
`(1 - Gδ(δ))/(2/3 - δ) = 3/(1 - δ) - (Gδ(δ) - δX)/(2/3 - δ)`,
the first term tends to `9` and the second is between `0` and
`δ^{M₀} · 3/(1 - δ)` once the path has not stopped before
step `M₀`, with `M₀` arbitrary. -/
theorem tendsto_one_sub_G_delta_div :
    Tendsto (fun δ => (1 - G δ δ) / (2 / 3 - δ))
      (𝓝[<] (2 / 3 : ℝ)) (𝓝 9) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  -- Choose `M₀` with `(2/3)^{M₀} < η / 20`.
  have hpow : Tendsto (fun n : ℕ => (2 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num)
  obtain ⟨M₀, hM₀⟩ := (hpow.eventually
    (Iio_mem_nhds (show (0 : ℝ) < η / 20 by linarith))).exists
  -- The main term `3/(1 - δ) → 9`.
  have hlim : Tendsto (fun δ : ℝ => 3 / (1 - δ))
      (𝓝[<] (2 / 3 : ℝ)) (𝓝 9) := by
    have hcont : ContinuousAt (fun δ : ℝ => 3 / (1 - δ))
        (2 / 3 : ℝ) :=
      continuousAt_const.div
        (continuousAt_const.sub continuousAt_id) (by norm_num)
    have h : Tendsto (fun δ : ℝ => 3 / (1 - δ))
        (𝓝[<] (2 / 3 : ℝ)) (𝓝 (3 / (1 - 2 / 3))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    norm_num at h ⊢
    exact h
  have hclose : ∀ᶠ δ in 𝓝[<] (2 / 3 : ℝ),
      dist (3 / (1 - δ)) 9 < η / 2 :=
    Metric.tendsto_nhds.1 hlim (η / 2) (by linarith)
  have h10 : ∀ᶠ δ in 𝓝[<] (2 / 3 : ℝ), 3 / (1 - δ) < 10 :=
    hlim.eventually (Iio_mem_nhds (by norm_num : (9 : ℝ) < 10))
  filter_upwards [eventually_returnSet_agree M₀, hclose, h10]
    with δ ⟨hδw, hno, _hagree⟩ hclose h10
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδw
  have hε : 0 < 2 / 3 - δ := sub_pos.2 hδw.2
  have hmain_pos : 0 < 3 / (1 - δ) :=
    div_pos (by norm_num) (by linarith)
  -- The decomposition of the quotient.
  have heq : (1 - G δ δ) / (2 / 3 - δ)
      = 3 / (1 - δ) - (G δ δ - δ * X δ) / (2 / 3 - δ) := by
    have hid : 1 - G δ δ
        = 3 * (2 / 3 - δ) / (1 - δ) - (G δ δ - δ * X δ) := by
      rw [← one_sub_delta_mul_X hδw]
      ring
    rw [hid, sub_div]
    congr 1
    rw [div_div, mul_div_mul_right _ _ hε.ne']
  -- The error term is small.
  have hb := G_sub_delta_mul_X_bounds hδw hno
  have herr_nonneg : 0 ≤ (G δ δ - δ * X δ) / (2 / 3 - δ) :=
    div_nonneg hb.1 hε.le
  have herr_le : (G δ δ - δ * X δ) / (2 / 3 - δ) < η / 2 := by
    have h1 : (G δ δ - δ * X δ) / (2 / 3 - δ)
        ≤ δ ^ M₀ * (3 / (1 - δ)) := by
      rw [div_le_iff₀ hε]
      calc G δ δ - δ * X δ
          ≤ δ ^ M₀ * (1 - δ * X δ) := hb.2
        _ = δ ^ M₀ * (3 / (1 - δ)) * (2 / 3 - δ) := by
            rw [one_sub_delta_mul_X hδw]
            have hne1 : (1 - δ) ≠ 0 := by linarith
            field_simp
            ring
    have h2 : δ ^ M₀ * (3 / (1 - δ))
        ≤ (2 / 3 : ℝ) ^ M₀ * 10 :=
      mul_le_mul
        (pow_le_pow_left₀ hδ0.le hδw.2.le M₀)
        h10.le hmain_pos.le
        (pow_nonneg (by norm_num) _)
    have h3 : (2 / 3 : ℝ) ^ M₀ * 10 < η / 2 := by
      have := hM₀
      simp only [Set.mem_Iio] at this
      linarith
    linarith
  rw [Real.dist_eq, heq]
  have hclose' : |3 / (1 - δ) - 9| < η / 2 := by
    rwa [Real.dist_eq] at hclose
  calc |3 / (1 - δ) - (G δ δ - δ * X δ) / (2 / 3 - δ) - 9|
      = |(3 / (1 - δ) - 9)
          - (G δ δ - δ * X δ) / (2 / 3 - δ)| := by
        congr 1; ring
    _ ≤ |3 / (1 - δ) - 9|
          + |(G δ δ - δ * X δ) / (2 / 3 - δ)| :=
        abs_sub _ _
    _ = |3 / (1 - δ) - 9|
          + (G δ δ - δ * X δ) / (2 / 3 - δ) := by
        rw [abs_of_nonneg herr_nonneg]
    _ < η / 2 + η / 2 := add_lt_add hclose' herr_le
    _ = η := by ring


/-! ## The derivative factor `κ/(z* - δ)` and its limit `(3/2)M`

Paper (§4.2): "the mean value theorem gives
`κ = G'δ(ξ)(δ^{dim δ} - δ)` with `ξ → 2/3`, `G'δ(ξ) → (3/2)M`
by a uniform geometric tail bound".  Here `G'δ(ξ)` is replaced by
the exact quotient `(Gδ(z*) - Gδ(δ))/(z* - δ) = κ/(z* - δ)`,
squeezed termwise between `∑_{n ∈ Aδ} n δ^{n-1}` and
`∑_{n ∈ Aδ} n z*^{n-1}`; both bounds tend to
`∑_{n ∈ A*} n (2/3)^{n-1} = (3/2)M` by the agreement of `Aδ` with
`A*` on initial segments and the uniform geometric tail bound. -/

/-- `∑ₙ n w^{n-1}` converges for `0 < w < 1`. -/
theorem summable_nat_mul_pow_sub_one {w : ℝ} (hw0 : 0 < w)
    (hw1 : w < 1) :
    Summable (fun n : ℕ => (n : ℝ) * w ^ (n - 1)) := by
  have hfull : Summable (fun n : ℕ => (n : ℝ) * w ^ n) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 1
      (r := w) (by
        rw [Real.norm_eq_abs, abs_of_pos hw0]; exact hw1)
    simpa using h
  refine (hfull.mul_left w⁻¹).congr (fun n => ?_)
  rcases n with _ | n
  · simp
  · show w⁻¹ * (((n + 1 : ℕ) : ℝ) * w ^ (n + 1))
      = ((n + 1 : ℕ) : ℝ) * w ^ (n + 1 - 1)
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp
    ring

/-- The series `∑_{n ∈ Aδ} n w^{n-1}` in indicator form over all
`n`. -/
theorem tsum_returnSet_mul_pow_eq_indicator {δ w : ℝ} :
    (∑' n : returnSet δ, (n : ℕ) * w ^ ((n : ℕ) - 1))
      = ∑' n : ℕ, if n ∈ returnSet δ
          then (n : ℝ) * w ^ (n - 1) else 0 := by
  have hsub := tsum_subtype_eq_of_support_subset
    (f := fun n : ℕ => if n ∈ returnSet δ
      then (n : ℝ) * w ^ (n - 1) else 0)
    (s := returnSet δ) (by
      intro n hn
      by_contra hnot
      apply hn
      show (if n ∈ returnSet δ then (n : ℝ) * w ^ (n - 1)
        else 0) = 0
      rw [if_neg hnot])
  rw [← hsub]
  apply tsum_congr
  intro n
  show ((n : ℕ) : ℝ) * w ^ ((n : ℕ) - 1)
    = if (n : ℕ) ∈ returnSet δ
        then ((n : ℕ) : ℝ) * w ^ ((n : ℕ) - 1) else 0
  rw [if_pos n.2]

/-- `(3/2)M = ∑_{n ∈ A*} n (2/3)^{n-1}`, in indicator form. -/
theorem three_halves_mul_M_eq_indicator :
    (3 / 2) * M
      = ∑' n : ℕ, if n ∈ AStar
          then (n : ℝ) * (2 / 3 : ℝ) ^ (n - 1) else 0 := by
  have hsub := tsum_subtype_eq_of_support_subset
    (f := fun n : ℕ => if n ∈ AStar
      then (n : ℝ) * (2 / 3 : ℝ) ^ (n - 1) else 0)
    (s := AStar) (by
      intro n hn
      by_contra hnot
      apply hn
      show (if n ∈ AStar then (n : ℝ) * (2 / 3 : ℝ) ^ (n - 1)
        else 0) = 0
      rw [if_neg hnot])
  rw [← hsub]
  unfold M
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  show (3 / 2) * (((n : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (n : ℕ))
    = if (n : ℕ) ∈ AStar
        then ((n : ℕ) : ℝ) * (2 / 3 : ℝ) ^ ((n : ℕ) - 1) else 0
  rw [if_pos n.2]
  obtain ⟨k, hk⟩ : ∃ k, (n : ℕ) = k + 1 :=
    ⟨(n : ℕ) - 1, by have := AStar_pos n.2; omega⟩
  rw [hk, Nat.add_sub_cancel, pow_succ]
  push_cast
  ring

/-- Uniform geometric tail bound in action: if `w δ → 2/3` as
`δ ↑ 2/3`, then `∑_{n ∈ Aδ} n (w δ)^{n-1} → (3/2)M`.  The finite
initial segment agrees with `A*` once `δ` is close
(`eventually_returnSet_agree`), and both tails are dominated by
the tail of `∑ₙ n (3/4)^{n-1}`. -/
theorem tendsto_tsum_returnSet_mul_pow {w : ℝ → ℝ}
    (hw : Tendsto w (𝓝[<] (2 / 3 : ℝ)) (𝓝 (2 / 3))) :
    Tendsto
      (fun δ => ∑' n : returnSet δ, (n : ℕ) * (w δ) ^ ((n : ℕ) - 1))
      (𝓝[<] (2 / 3 : ℝ)) (𝓝 ((3 / 2) * M)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  -- The dominating series and its tail.
  set g : ℕ → ℝ := fun n => (n : ℝ) * (3 / 4 : ℝ) ^ (n - 1)
    with hg_def
  have hg_summ : Summable g :=
    summable_nat_mul_pow_sub_one (by norm_num) (by norm_num)
  have hg_nonneg : ∀ n, 0 ≤ g n := by
    intro n
    show 0 ≤ (n : ℝ) * (3 / 4 : ℝ) ^ (n - 1)
    positivity
  have htail_tendsto : Tendsto
      (fun M₀ : ℕ => ∑' i : ℕ, g (M₀ + i)) atTop (𝓝 0) := by
    have heq : ∀ M₀ : ℕ, (∑' i : ℕ, g (M₀ + i))
        = (∑' n : ℕ, g n) - ∑ n ∈ Finset.range M₀, g n := by
      intro M₀
      have h := sum_add_tsum_nat_add M₀ hg_summ
      have hshift : (∑' i : ℕ, g (i + M₀))
          = ∑' i : ℕ, g (M₀ + i) :=
        tsum_congr (fun i => by rw [add_comm])
      linarith [h, hshift]
    have hlim : Tendsto
        (fun M₀ : ℕ => (∑' n : ℕ, g n)
          - ∑ n ∈ Finset.range M₀, g n)
        atTop (𝓝 ((∑' n : ℕ, g n) - ∑' n : ℕ, g n)) :=
      tendsto_const_nhds.sub hg_summ.hasSum.tendsto_sum_nat
    have hlim0 : Tendsto
        (fun M₀ : ℕ => (∑' n : ℕ, g n)
          - ∑ n ∈ Finset.range M₀, g n)
        atTop (𝓝 0) := by
      rw [sub_self] at hlim
      exact hlim
    exact hlim0.congr (fun M₀ => (heq M₀).symm)
  obtain ⟨M₀, hM₀⟩ := (htail_tendsto.eventually
    (Iio_mem_nhds (show (0 : ℝ) < η / 3 by linarith))).exists
  -- The finite initial segment tends to the `A*` segment.
  have hfinite : Tendsto
      (fun δ => ∑ n ∈ Finset.range M₀,
        if n ∈ returnSet δ then (n : ℝ) * (w δ) ^ (n - 1) else 0)
      (𝓝[<] (2 / 3 : ℝ))
      (𝓝 (∑ n ∈ Finset.range M₀,
        if n ∈ AStar then (n : ℝ) * (2 / 3 : ℝ) ^ (n - 1)
        else 0)) := by
    have hev : (fun δ => ∑ n ∈ Finset.range M₀,
          if n ∈ returnSet δ then (n : ℝ) * (w δ) ^ (n - 1)
          else 0)
        =ᶠ[𝓝[<] (2 / 3 : ℝ)]
        fun δ => ∑ n ∈ Finset.range M₀,
          if n ∈ AStar then (n : ℝ) * (w δ) ^ (n - 1) else 0 := by
      filter_upwards [eventually_returnSet_agree M₀]
        with δ ⟨hδw, _hno, hagree⟩
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mem_range] at hn
      have hiff : n ∈ returnSet δ ↔ n ∈ AStar := by
        rcases n with _ | k
        · constructor
          · intro hmem
            exact absurd (returnSet_pos hmem) (by norm_num)
          · intro hmem
            exact absurd (AStar_pos hmem) (by norm_num)
        · exact hagree k (by omega)
      by_cases hnA : n ∈ AStar
      · rw [if_pos (hiff.2 hnA), if_pos hnA]
      · rw [if_neg (fun h => hnA (hiff.1 h)), if_neg hnA]
    refine Tendsto.congr' hev.symm ?_
    apply tendsto_finset_sum
    intro n _
    by_cases hnA : n ∈ AStar
    · simp only [if_pos hnA]
      exact (hw.pow (n - 1)).const_mul (n : ℝ)
    · simp only [if_neg hnA]
      exact tendsto_const_nhds
  have hfinite_close : ∀ᶠ δ in 𝓝[<] (2 / 3 : ℝ),
      dist (∑ n ∈ Finset.range M₀,
          if n ∈ returnSet δ then (n : ℝ) * (w δ) ^ (n - 1)
          else 0)
        (∑ n ∈ Finset.range M₀,
          if n ∈ AStar then (n : ℝ) * (2 / 3 : ℝ) ^ (n - 1)
          else 0) < η / 3 :=
    Metric.tendsto_nhds.1 hfinite (η / 3) (by linarith)
  have hw_close : ∀ᶠ δ in 𝓝[<] (2 / 3 : ℝ),
      w δ ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4) :=
    hw.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [hfinite_close, hw_close]
    with δ hfinite_close hw_close
  -- Indicator forms and the finite/tail split.
  set fδ : ℕ → ℝ := fun n => if n ∈ returnSet δ
    then (n : ℝ) * (w δ) ^ (n - 1) else 0 with hfδ_def
  set fstar : ℕ → ℝ := fun n => if n ∈ AStar
    then (n : ℝ) * (2 / 3 : ℝ) ^ (n - 1) else 0 with hfstar_def
  have hfδ_le : ∀ n, fδ n ≤ g n := by
    intro n
    show (if n ∈ returnSet δ then (n : ℝ) * (w δ) ^ (n - 1)
        else 0) ≤ (n : ℝ) * (3 / 4 : ℝ) ^ (n - 1)
    split_ifs
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [hw_close.1])
          hw_close.2.le _)
        (Nat.cast_nonneg n)
    · positivity
  have hfδ_nonneg : ∀ n, 0 ≤ fδ n := by
    intro n
    show 0 ≤ (if n ∈ returnSet δ then (n : ℝ) * (w δ) ^ (n - 1)
      else 0)
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg n)
        (pow_nonneg (by linarith [hw_close.1]) _)
    · exact le_refl 0
  have hfstar_le : ∀ n, fstar n ≤ g n := by
    intro n
    show (if n ∈ AStar then (n : ℝ) * (2 / 3 : ℝ) ^ (n - 1)
        else 0) ≤ (n : ℝ) * (3 / 4 : ℝ) ^ (n - 1)
    split_ifs
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
        (Nat.cast_nonneg n)
    · positivity
  have hfstar_nonneg : ∀ n, 0 ≤ fstar n := by
    intro n
    show 0 ≤ (if n ∈ AStar then (n : ℝ) * (2 / 3 : ℝ) ^ (n - 1)
      else 0)
    split_ifs
    · positivity
    · exact le_refl 0
  have hfδ_summ : Summable fδ :=
    Summable.of_norm_bounded g hg_summ (fun n => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hfδ_nonneg n)]
      exact hfδ_le n)
  have hfstar_summ : Summable fstar :=
    Summable.of_norm_bounded g hg_summ (fun n => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hfstar_nonneg n)]
      exact hfstar_le n)
  have hsplitδ : (∑' n : returnSet δ,
        (n : ℕ) * (w δ) ^ ((n : ℕ) - 1))
      = (∑ n ∈ Finset.range M₀, fδ n)
        + ∑' i : ℕ, fδ (M₀ + i) := by
    rw [tsum_returnSet_mul_pow_eq_indicator]
    have h := sum_add_tsum_nat_add M₀ hfδ_summ
    have hshift : (∑' i : ℕ, fδ (i + M₀))
        = ∑' i : ℕ, fδ (M₀ + i) :=
      tsum_congr (fun i => by rw [add_comm])
    linarith [h, hshift]
  have hsplitstar : (3 / 2) * M
      = (∑ n ∈ Finset.range M₀, fstar n)
        + ∑' i : ℕ, fstar (M₀ + i) := by
    rw [three_halves_mul_M_eq_indicator]
    have h := sum_add_tsum_nat_add M₀ hfstar_summ
    have hshift : (∑' i : ℕ, fstar (i + M₀))
        = ∑' i : ℕ, fstar (M₀ + i) :=
      tsum_congr (fun i => by rw [add_comm])
    linarith [h, hshift]
  -- Tail bounds.
  have htail_bound : ∀ f : ℕ → ℝ, (∀ n, 0 ≤ f n) →
      (∀ n, f n ≤ g n) → Summable f →
      |∑' i : ℕ, f (M₀ + i)| < η / 3 := by
    intro f hf_nonneg hf_le hf_summ
    have hg_shift_summ : Summable (fun i : ℕ => g (M₀ + i)) :=
      hg_summ.comp_injective
        (fun a b hab => Nat.add_left_cancel hab)
    have hf_shift_summ : Summable (fun i : ℕ => f (M₀ + i)) :=
      hf_summ.comp_injective
        (fun a b hab => Nat.add_left_cancel hab)
    have hnorm_summ : Summable
        (fun i : ℕ => ‖f (M₀ + i)‖) :=
      Summable.of_norm_bounded (fun i => g (M₀ + i))
        hg_shift_summ (fun i => by
          rw [Real.norm_of_nonneg (norm_nonneg _),
            Real.norm_eq_abs, abs_of_nonneg (hf_nonneg _)]
          exact hf_le _)
    calc |∑' i : ℕ, f (M₀ + i)|
        = ‖∑' i : ℕ, f (M₀ + i)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' i : ℕ, ‖f (M₀ + i)‖ :=
          norm_tsum_le_tsum_norm hnorm_summ
      _ ≤ ∑' i : ℕ, g (M₀ + i) := by
          apply tsum_le_tsum _ hnorm_summ hg_shift_summ
          intro i
          rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg _)]
          exact hf_le _
      _ < η / 3 := hM₀
  have htailδ := htail_bound fδ hfδ_nonneg hfδ_le hfδ_summ
  have htailstar := htail_bound fstar hfstar_nonneg hfstar_le
    hfstar_summ
  rw [Real.dist_eq, hsplitδ, hsplitstar]
  have hfinite_abs : |(∑ n ∈ Finset.range M₀, fδ n)
      - ∑ n ∈ Finset.range M₀, fstar n| < η / 3 := by
    have h := hfinite_close
    rw [Real.dist_eq] at h
    exact h
  calc |(∑ n ∈ Finset.range M₀, fδ n) + ∑' i : ℕ, fδ (M₀ + i)
        - ((∑ n ∈ Finset.range M₀, fstar n)
          + ∑' i : ℕ, fstar (M₀ + i))|
      = |((∑ n ∈ Finset.range M₀, fδ n)
          - ∑ n ∈ Finset.range M₀, fstar n)
        + (∑' i : ℕ, fδ (M₀ + i)
          - ∑' i : ℕ, fstar (M₀ + i))| := by
        congr 1; ring
    _ ≤ |(∑ n ∈ Finset.range M₀, fδ n)
          - ∑ n ∈ Finset.range M₀, fstar n|
        + |∑' i : ℕ, fδ (M₀ + i)
          - ∑' i : ℕ, fstar (M₀ + i)| :=
        abs_add _ _
    _ ≤ |(∑ n ∈ Finset.range M₀, fδ n)
          - ∑ n ∈ Finset.range M₀, fstar n|
        + (|∑' i : ℕ, fδ (M₀ + i)|
          + |∑' i : ℕ, fstar (M₀ + i)|) :=
        add_le_add_left (abs_sub _ _) _
    _ < η / 3 + (η / 3 + η / 3) :=
        add_lt_add hfinite_abs (add_lt_add htailδ htailstar)
    _ = η := by ring

/-- In the window, `δ < z*(δ)`: `Gδ(δ) < 1 = Gδ(z*)` and the
`n = 1` term of `Gδ` gives `Gδ(w) - Gδ(z) ≥ w - z` for `z ≤ w`
(`G_sub_ge`). -/
theorem delta_lt_zStar_of_mem_window {δ : ℝ} (hδ : δ ∈ window) :
    δ < zStar δ := by
  obtain ⟨hz, hG⟩ := zStar_spec hδ
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  by_contra hle
  push_neg at hle
  have hsub := G_sub_ge hδ hz.1.le hle hδ1
  rw [hG] at hsub
  have hlt := G_delta_lt_one hδ
  linarith

/-- The two-sided estimate for the derivative factor:
`∑_{n ∈ Aδ} n δ^{n-1} ≤ κ/(z* - δ) ≤ ∑_{n ∈ Aδ} n z*^{n-1}`
with `κ = 1 - Gδ(δ)`, by termwise factorisation
`(z*^n - δ^n)/(z* - δ) = ∑_{i<n} z*^i δ^{n-1-i}`. -/
theorem one_sub_G_delta_div_bounds {δ : ℝ} (hδ : δ ∈ window) :
    (∑' n : returnSet δ, (n : ℕ) * δ ^ ((n : ℕ) - 1))
      ≤ (1 - G δ δ) / (zStar δ - δ)
    ∧ (1 - G δ δ) / (zStar δ - δ)
      ≤ ∑' n : returnSet δ, (n : ℕ) * (zStar δ) ^ ((n : ℕ) - 1) := by
  obtain ⟨hz, hG⟩ := zStar_spec hδ
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  have hδltz : δ < zStar δ := delta_lt_zStar_of_mem_window hδ
  have hterm : ∀ n : returnSet δ,
      ((n : ℕ) : ℝ) * δ ^ ((n : ℕ) - 1)
        ≤ ((zStar δ) ^ (n : ℕ) - δ ^ (n : ℕ)) / (zStar δ - δ)
      ∧ ((zStar δ) ^ (n : ℕ) - δ ^ (n : ℕ)) / (zStar δ - δ)
        ≤ ((n : ℕ) : ℝ) * (zStar δ) ^ ((n : ℕ) - 1) := by
    intro n
    have hn1 : 1 ≤ (n : ℕ) := returnSet_pos n.2
    have hquot : ((zStar δ) ^ (n : ℕ) - δ ^ (n : ℕ))
          / (zStar δ - δ)
        = ∑ i ∈ Finset.range (n : ℕ),
            (zStar δ) ^ i * δ ^ ((n : ℕ) - 1 - i) := by
      rw [div_eq_iff (sub_ne_zero.2 hδltz.ne')]
      exact (geom_sum₂_mul (zStar δ) δ (n : ℕ)).symm
    rw [hquot]
    constructor
    · have h := Finset.card_nsmul_le_sum (Finset.range (n : ℕ))
        (fun i => (zStar δ) ^ i * δ ^ ((n : ℕ) - 1 - i))
        (δ ^ ((n : ℕ) - 1)) (by
          intro i hi
          rw [Finset.mem_range] at hi
          have hpow : δ ^ ((n : ℕ) - 1)
              = δ ^ i * δ ^ ((n : ℕ) - 1 - i) := by
            rw [← pow_add]
            congr 1
            omega
          rw [hpow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hδ0.le hδltz.le i)
            (pow_nonneg hδ0.le _))
      rwa [Finset.card_range, nsmul_eq_mul] at h
    · have h := Finset.sum_le_card_nsmul (Finset.range (n : ℕ))
        (fun i => (zStar δ) ^ i * δ ^ ((n : ℕ) - 1 - i))
        ((zStar δ) ^ ((n : ℕ) - 1)) (by
          intro i hi
          rw [Finset.mem_range] at hi
          have hpow : (zStar δ) ^ ((n : ℕ) - 1)
              = (zStar δ) ^ i * (zStar δ) ^ ((n : ℕ) - 1 - i) := by
            rw [← pow_add]
            congr 1
            omega
          rw [hpow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hδ0.le hδltz.le _)
            (pow_nonneg hz.1.le _))
      rwa [Finset.card_range, nsmul_eq_mul] at h
  have hsumm_lower : Summable
      (fun n : returnSet δ => ((n : ℕ) : ℝ) * δ ^ ((n : ℕ) - 1)) :=
    (summable_nat_mul_pow_sub_one hδ0 hδ1).comp_injective
      Subtype.val_injective
  have hsumm_upper : Summable
      (fun n : returnSet δ =>
        ((n : ℕ) : ℝ) * (zStar δ) ^ ((n : ℕ) - 1)) :=
    (summable_nat_mul_pow_sub_one hz.1 hz.2).comp_injective
      Subtype.val_injective
  have hsumm_mid : Summable
      (fun n : returnSet δ =>
        ((zStar δ) ^ (n : ℕ) - δ ^ (n : ℕ)) / (zStar δ - δ)) :=
    ((summable_G hz.1.le hz.2).sub
      (summable_G hδ0.le hδ1)).div_const _
  have hmid : (∑' n : returnSet δ,
        ((zStar δ) ^ (n : ℕ) - δ ^ (n : ℕ)) / (zStar δ - δ))
      = (1 - G δ δ) / (zStar δ - δ) := by
    rw [tsum_div_const,
      tsum_sub (summable_G hz.1.le hz.2) (summable_G hδ0.le hδ1)]
    have hGz : (∑' n : returnSet δ, (zStar δ) ^ (n : ℕ)) = 1 :=
      hG
    have hGδ : (∑' n : returnSet δ, δ ^ (n : ℕ)) = G δ δ := rfl
    rw [hGz, hGδ]
  constructor
  · rw [← hmid]
    exact tsum_le_tsum (fun n => (hterm n).1)
      hsumm_lower hsumm_mid
  · rw [← hmid]
    exact tsum_le_tsum (fun n => (hterm n).2)
      hsumm_mid hsumm_upper

/-- The derivative factor tends to `(3/2)M`:
`κ/(z* - δ) → (3/2)M` as `δ ↑ 2/3`, by squeezing between the two
series of `one_sub_G_delta_div_bounds`, each of which tends to
`(3/2)M` by `tendsto_tsum_returnSet_mul_pow` (with `w δ = δ` and
`w δ = z*(δ) → 2/3`). -/
theorem tendsto_one_sub_G_delta_div_zStar_sub :
    Tendsto (fun δ => (1 - G δ δ) / (zStar δ - δ))
      (𝓝[<] (2 / 3 : ℝ)) (𝓝 ((3 / 2) * M)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_tsum_returnSet_mul_pow
      (w := fun δ : ℝ => δ)
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))
    (tendsto_tsum_returnSet_mul_pow
      (w := zStar)
      (tendsto_h_right_iff.1 tendsto_h_right))
  · filter_upwards [eventually_window_right] with δ hδ
    exact (one_sub_G_delta_div_bounds hδ).1
  · filter_upwards [eventually_window_right] with δ hδ
    exact (one_sub_G_delta_div_bounds hδ).2


/-! ## The last factor `(z* - δ)/(1 - dim δ)` and Theorem B

Paper (§4.2): "With `s = dim(δ) → 1`, … and
`δ^s - δ = (2/3)(1 - s) log(3/2) (1 + o(1))`", where
`z* = δ^{dim δ}`.  Here `z* = δ exp((1 - dim δ) log (1/δ))` is
used directly. -/

/-- In the window, `z*(δ) = δ exp((1 - dim δ) log (1/δ))`:
`dim δ · log (1/δ) = h δ = -log z*(δ)` by the dimension formula,
so `(1 - dim δ) log (1/δ) = log (1/δ) - h δ` and
`δ exp(log (1/δ) - h δ) = exp(-h δ) = z*(δ)`. -/
theorem zStar_eq_delta_mul_exp {δ : ℝ} (hδ : δ ∈ window) :
    zStar δ = δ * Real.exp ((1 - dim δ) * Real.log (1 / δ)) := by
  obtain ⟨hz, -⟩ := zStar_spec hδ
  obtain ⟨hδ0, hδ1, hlog⟩ := window_bounds hδ
  have hformula := (known_lu_steiner_zou_dimension_formula hδ).1
  have hdimL : dim δ * Real.log (1 / δ) = h δ := by
    rw [hformula]
    exact div_mul_cancel₀ _ hlog.ne'
  have hexp_arg : (1 - dim δ) * Real.log (1 / δ)
      = Real.log (1 / δ) - h δ := by
    rw [← hdimL]
    ring
  rw [hexp_arg, Real.exp_sub, Real.exp_log (by positivity)]
  have hexph : Real.exp (h δ) = (zStar δ)⁻¹ := by
    unfold h
    rw [Real.exp_neg, Real.exp_log hz.1]
  rw [hexph]
  field_simp

/-- `(exp t - 1)/t → 1` as `t → 0`, `t ≠ 0`: the derivative of
`exp` at `0`. -/
theorem tendsto_exp_sub_one_div :
    Tendsto (fun t : ℝ => (Real.exp t - 1) / t) (𝓝[≠] 0)
      (𝓝 1) := by
  have hderiv := hasDerivAt_iff_tendsto_slope.1
    (Real.hasDerivAt_exp 0)
  simp only [Real.exp_zero] at hderiv
  refine Tendsto.congr' ?_ hderiv
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
  unfold slope
  simp [ht, div_eq_mul_inv, mul_comm]

/-- The last factor: `(z*(δ) - δ)/(1 - dim δ)
→ (2/3) log (3/2)` as `δ ↑ 2/3` (§4.2:
"`δ^s - δ = (2/3)(1 - s) log(3/2) (1 + o(1))`", `s = dim δ`,
`z* = δ^s`).  With `u = 1 - dim δ → 0` and
`L = log (1/δ) → log (3/2)`,
`(z* - δ)/u = δ · L · (exp(uL) - 1)/(uL)`. -/
theorem tendsto_zStar_sub_div_one_sub_dim :
    Tendsto (fun δ => (zStar δ - δ) / (1 - dim δ))
      (𝓝[<] (2 / 3 : ℝ)) (𝓝 ((2 / 3) * Real.log (3 / 2))) := by
  have hev : (fun δ => (zStar δ - δ) / (1 - dim δ))
      =ᶠ[𝓝[<] (2 / 3 : ℝ)]
      fun δ => δ * Real.log (1 / δ)
        * ((Real.exp ((1 - dim δ) * Real.log (1 / δ)) - 1)
          / ((1 - dim δ) * Real.log (1 / δ))) := by
    filter_upwards [eventually_window_right] with δ hδ
    obtain ⟨hδ0, hδ1, hlog⟩ := window_bounds hδ
    have hdim_lt : dim δ < 1 :=
      (known_lu_steiner_zou_dimension_formula hδ).2.1
    have hu : 0 < 1 - dim δ := sub_pos.2 hdim_lt
    have hnum : zStar δ - δ
        = δ * (Real.exp ((1 - dim δ) * Real.log (1 / δ)) - 1) := by
      rw [zStar_eq_delta_mul_exp hδ]
      ring
    rw [hnum]
    field_simp
    ring
  refine Tendsto.congr' hev.symm ?_
  have hδlim : Tendsto (fun δ : ℝ => δ) (𝓝[<] (2 / 3 : ℝ))
      (𝓝 (2 / 3)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hLlim : Tendsto (fun δ : ℝ => Real.log (1 / δ))
      (𝓝[<] (2 / 3 : ℝ)) (𝓝 (Real.log (3 / 2))) := by
    have hcont : ContinuousAt (fun δ : ℝ => Real.log (1 / δ))
        (2 / 3 : ℝ) :=
      (Real.continuousAt_log (by norm_num)).comp
        (continuousAt_const.div continuousAt_id (by norm_num))
    have h : Tendsto (fun δ : ℝ => Real.log (1 / δ))
        (𝓝[<] (2 / 3 : ℝ)) (𝓝 (Real.log (1 / (2 / 3)))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    norm_num at h ⊢
    exact h
  have htlim : Tendsto
      (fun δ => (1 - dim δ) * Real.log (1 / δ))
      (𝓝[<] (2 / 3 : ℝ)) (𝓝 0) := by
    have hu_lim : Tendsto (fun δ : ℝ => 1 - dim δ)
        (𝓝[<] (2 / 3 : ℝ)) (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub tendsto_dim_right
    have h := hu_lim.mul hLlim
    simpa using h
  have htne : ∀ᶠ δ in 𝓝[<] (2 / 3 : ℝ),
      (1 - dim δ) * Real.log (1 / δ) ∈ ({0} : Set ℝ)ᶜ := by
    filter_upwards [eventually_window_right] with δ hδ
    have hdim_lt : dim δ < 1 :=
      (known_lu_steiner_zou_dimension_formula hδ).2.1
    have hlog := (window_bounds hδ).2.2
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact (mul_pos (sub_pos.2 hdim_lt) hlog).ne'
  have htlim' : Tendsto
      (fun δ => (1 - dim δ) * Real.log (1 / δ))
      (𝓝[<] (2 / 3 : ℝ)) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨htlim, htne⟩
  have hexpfactor : Tendsto
      (fun δ => (Real.exp ((1 - dim δ) * Real.log (1 / δ)) - 1)
        / ((1 - dim δ) * Real.log (1 / δ)))
      (𝓝[<] (2 / 3 : ℝ)) (𝓝 1) :=
    tendsto_exp_sub_one_div.comp htlim'
  have hprod := (hδlim.mul hLlim).mul hexpfactor
  simpa using hprod

/-- **Theorem B** (§4.2): the upper-end asymptotics
`lim_{δ ↑ 2/3} (1 - dim δ)/(2/3 - δ) = C = 9/(M log (3/2))`,
with `M = ∑_{n ∈ A*} n (2/3)^n` (also
`M = ∑_{j ≥ 0} (2/3)^j T^j(1)`, `M_eq_tsum_betaTransform`).
Assembled from the three factors
`(1 - Gδ(δ))/(2/3 - δ) → 9`,
`(1 - Gδ(δ))/(z*(δ) - δ) → (3/2)M` and
`(z*(δ) - δ)/(1 - dim δ) → (2/3) log (3/2)`. -/
theorem theoremB :
    Tendsto (fun δ => (1 - dim δ) / (2 / 3 - δ))
      (𝓝[<] (2 / 3 : ℝ)) (𝓝 C) := by
  have hev : (fun δ => (1 - dim δ) / (2 / 3 - δ))
      =ᶠ[𝓝[<] (2 / 3 : ℝ)]
      fun δ => ((1 - G δ δ) / (2 / 3 - δ))
        / (((1 - G δ δ) / (zStar δ - δ))
          * ((zStar δ - δ) / (1 - dim δ))) := by
    filter_upwards [eventually_window_right] with δ hδ
    have hκ : (1 - G δ δ) ≠ 0 :=
      sub_ne_zero.2 (ne_of_gt (G_delta_lt_one hδ))
    have hzsub : (zStar δ - δ) ≠ 0 :=
      sub_ne_zero.2 (ne_of_gt (delta_lt_zStar_of_mem_window hδ))
    have hdim_lt : dim δ < 1 :=
      (known_lu_steiner_zou_dimension_formula hδ).2.1
    have hu : (1 - dim δ) ≠ 0 := (sub_pos.2 hdim_lt).ne'
    have hε : (2 / 3 - δ) ≠ 0 := (sub_pos.2 hδ.2).ne'
    rw [div_mul_div_cancel₀ hzsub]
    have hgen : ∀ κ ε u : ℝ, κ ≠ 0 → ε ≠ 0 → u ≠ 0 →
        (κ / ε) / (κ / u) = u / ε := by
      intro κ ε u hκ hε hu
      field_simp
      ring
    exact (hgen _ _ _ hκ hε hu).symm
  have hden_val : ((3 / 2) * M) * ((2 / 3) * Real.log (3 / 2))
      = M * Real.log (3 / 2) := by ring
  have hden_ne : ((3 / 2) * M) * ((2 / 3) * Real.log (3 / 2))
      ≠ 0 := by
    rw [hden_val]
    exact mul_ne_zero M_pos.ne'
      (Real.log_pos (by norm_num)).ne'
  have hlim := tendsto_one_sub_G_delta_div.div
    (tendsto_one_sub_G_delta_div_zStar_sub.mul
      tendsto_zStar_sub_div_one_sub_dim) hden_ne
  rw [hden_val] at hlim
  unfold C
  exact Tendsto.congr' hev.symm hlim


end GoldenWindow
