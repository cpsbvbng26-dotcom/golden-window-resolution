import GoldenWindow.TheoremBC
import GoldenWindow.TheoremCE

/-!
# Golden-window conjecture: formalisation, stage 9 (part D):
# Theorem C(4) (Parry number, plateaus) and C(5) (not absolutely continuous)

Source: Takuya Nemoto, *Resolution of the Golden-Window Conjecture and
Related Results on β-Transformations with a Hole and on the
Trinity-Infinity Series II Game*, 18 November 2026,
Figshare DOI 10.6084/m9.figshare.35050300.

Theorem C(4) (§4.3): for `δ ∈ U`, `u = 1_{Aδ}` satisfies
`σᵏu ≺ u` for all `k ≥ 1`; `u` is the greedy expansion of `1` in
base `e^{h(δ)}`, a simple Parry number.  Distinct components of
`U` have distinct `h`, and the non-degenerate plateaus of `h` are
exactly the closures of the components of `U`.

Theorem C(5) (§4.3), last clause: `dim` is not absolutely
continuous.  (The strict increase and the a.e. derivative formula
are in `GoldenWindow.TheoremBC`.)

What is proved in this file, and what is conditional:

* The lexicographic statement `σᵏu ≺ u` for `δ ∈ U`, `k ≥ 1`,
  unconditionally.  Route: the forced digits `d` are the greedy
  expansion of `X` in base `β = 1/δ`, so `σᵏd ≺ d` because the
  shifted expansion is that of `sₖ < X` (greedy expansions
  preserve strict order); `u` differs from `d` only at the
  stopping index `K` (where `u_K = 1`, `d_K = 0`) and after it
  (where `u = 0`), and the first-difference analysis transfers.
* `u` is the greedy expansion of `1` in base `e^{h(δ)}`, in the
  remainder-algorithm sense made precise below
  (`IsGreedyExpansionOfOne`), and `e^{h(δ)}` is a simple Parry
  number (`IsSimpleParryNumber`: some finite greedy expansion of
  `1`).  No appeal to Parry's criterion as a black box: the tail
  estimate `∑_{j} u_{m+j} z*^{j+1} < 1` for `m ≥ 1` is derived
  from the lexicographic statement and finiteness of `u` by
  downward induction.  Unconditionally.
* Distinct components of `U` have distinct `h`, unconditionally.
  Route: equal `h` gives equal base `e^h`, greedy expansions are
  unique, so `u`, hence `Aδ`, agree; and two points of `U` with
  the same return set lie in one component, because for a fixed
  digit pattern the two comparison functions
  `δ ↦ sⱼ(δ) - 1` and `δ ↦ sⱼ(δ) - δX(δ)` have strictly
  increasing sign functions (explicit formulas below), so the
  strict comparisons defining `U` persist on the whole interval
  between the two points.
* Plateau identification, conditional on `E` null
  (`volume neverStopE = 0`, Theorem C(2) second part, another
  part of stage 9): for `δ ∈ U` the level set
  `{x ∈ window | h x = h δ}` equals
  `closure (connectedComponentIn plateauU δ) ∩ window`, and every
  non-degenerate plateau (a level of `h` attained on a
  non-degenerate interval inside the window) arises this way.
* `dim` is not absolutely continuous on any subinterval
  `[a, b] ⊆ window` with `h a < h b`, conditional on `E` null.
  Mathlib (v4.15.0) has no notion of an absolutely continuous
  function, so `AbsolutelyContinuousOn` is defined here in the
  standard `ε`-`δ` form.  Route: if `dim` were absolutely
  continuous on `[a, b]`, so would `h = dim · log (1/δ)` be
  (product with a Lipschitz factor); but `h` is locally constant
  on `U`, whose complement in the window is null (given `E`
  null), while `h b - h a > 0` — a devil's staircase is not
  absolutely continuous.  The last step is proved directly from
  the `ε`-`δ` definition via the Stieltjes measure of `h`
  restricted to `[a, b]`: absolute continuity forces that
  measure to vanish on null sets, yet it is supported on the
  null complement of `U` and gives mass `h b - h a > 0` to
  `[a, b]`.

No new axioms are introduced; the only axioms used are the four
known-result axioms of `GoldenWindow.Basic` (in fact only
`zStar_spec` and the dimension formula are used here), plus the
explicit hypothesis `volume neverStopE = 0` where stated.
-/

open Set MeasureTheory Filter Topology

namespace GoldenWindow

open Classical

/-! ## Sequences, shift, lexicographic order, and `u = 1_{Aδ}`

The paper writes `u = 1_{Aδ}` as a sequence `u₁u₂…` indexed from
`1`.  Here sequences are indexed from `0`, so `u i = 1` iff
`i + 1 ∈ Aδ`; the shift `σᵏu` is `fun i => u (k + i)`, and
`≺` is strict lexicographic order. -/

/-- The shift `σᵏa` of a sequence. -/
def seqShift (a : ℕ → ℕ) (k : ℕ) : ℕ → ℕ := fun i => a (k + i)

/-- Strict lexicographic order `a ≺ b` on sequences. -/
def seqLexLt (a b : ℕ → ℕ) : Prop :=
  ∃ i, (∀ j < i, a j = b j) ∧ a i < b i

/-- `u = 1_{Aδ}` (§4.3), indexed from `0`: `u i = 1` iff
`i + 1 ∈ Aδ`. -/
noncomputable def returnIndicator (δ : ℝ) : ℕ → ℕ :=
  fun i => if i + 1 ∈ returnSet δ then 1 else 0

theorem returnIndicator_le_one (δ : ℝ) (i : ℕ) :
    returnIndicator δ i ≤ 1 := by
  unfold returnIndicator
  split <;> omega

theorem returnIndicator_eq_one_iff {δ : ℝ} {i : ℕ} :
    returnIndicator δ i = 1 ↔ i + 1 ∈ returnSet δ := by
  unfold returnIndicator
  split_ifs with hi
  · exact iff_of_true rfl hi
  · exact iff_of_false (by norm_num) hi

theorem returnIndicator_eq_zero_iff {δ : ℝ} {i : ℕ} :
    returnIndicator δ i = 0 ↔ i + 1 ∉ returnSet δ := by
  unfold returnIndicator
  split_ifs with hi
  · exact iff_of_false (by norm_num) (not_not_intro hi)
  · exact iff_of_true rfl hi

/-- Two distinct sequences have a first index where they differ. -/
theorem exists_first_diff {a b : ℕ → ℕ} (h : a ≠ b) :
    ∃ i, (∀ j < i, a j = b j) ∧ a i ≠ b i := by
  have hex : ∃ i, a i ≠ b i := by
    by_contra hc
    push_neg at hc
    exact h (funext hc)
  refine ⟨Nat.find hex, fun j hj => ?_, Nat.find_spec hex⟩
  by_contra hne
  exact Nat.find_min hex hj hne

/-! ## The forced digits are a greedy expansion; `σᵏd ≺ d`

`d = forcedDigit δ` is the greedy expansion of `X` in base
`β = 1/δ`: `s₀ = X`, `dᵢ = 1` iff `sᵢ ≥ 1`, and
`sᵢ = dᵢ + δ sᵢ₊₁`.  The shift `σᵏd` is likewise the greedy
expansion of `sₖ`.  Since `sₖ < X` for `k ≥ 1` before any stop
(`forcedPath_nonneg_lt_X`), greedy order preservation gives
`σᵏd ≺ d`.  This is the first half of the paper's proof of
C(4): "Greedy expansions preserve strict order and `sⱼ < X` for
`j ≥ 1`, which gives `σᵏu ≺ u`." -/

/-- The real digit `digit δ k` is the cast of `forcedDigit δ k`. -/
theorem digit_eq_forcedDigit (δ : ℝ) (k : ℕ) :
    digit δ k = (forcedDigit δ k : ℝ) := by
  unfold digit forcedDigit
  split_ifs <;> norm_num

theorem forcedDigit_eq_one_iff {δ : ℝ} {k : ℕ} :
    forcedDigit δ k = 1 ↔ 1 ≤ forcedPath δ k := by
  unfold forcedDigit
  split_ifs with hk
  · exact iff_of_true rfl hk
  · exact iff_of_false (by norm_num) hk

theorem forcedDigit_eq_zero_iff {δ : ℝ} {k : ℕ} :
    forcedDigit δ k = 0 ↔ forcedPath δ k < 1 := by
  unfold forcedDigit
  split_ifs with hk
  · exact iff_of_false (by norm_num) (not_lt.2 hk)
  · exact iff_of_true rfl (not_le.1 hk)

/-- Every formal forced-path state is non-negative in the window
(the recursion is continued past a stop; non-negativity is
preserved by both branches). -/
theorem forcedPath_nonneg_all {δ : ℝ} (hδ : δ ∈ window) (k : ℕ) :
    0 ≤ forcedPath δ k := by
  obtain ⟨hδ0, -, -⟩ := window_bounds hδ
  induction k with
  | zero =>
    show 0 ≤ X δ
    have hX : 1 < X δ := (window_X_bounds hδ).2.2
    linarith
  | succ k ih =>
    rcases le_or_lt 1 (forcedPath δ k) with hR | hL
    · rw [forcedPath_succ_of_ge_one hR]
      exact div_nonneg (by linarith) hδ0.le
    · rw [forcedPath_succ_of_lt_one hL]
      exact div_nonneg ih hδ0.le

/-- Every formal forced-path state is at most `β = 1/δ` in the
window: `s₀ = X < 1/δ` since `δX < 1`; an `L` step from
`s < 1` lands below `1/δ`, and an `R` step from `s ≤ 1/δ`
lands at `(s - 1)/δ ≤ 1/δ` since `1/δ < 2`. -/
theorem forcedPath_le_inv {δ : ℝ} (hδ : δ ∈ window) (k : ℕ) :
    forcedPath δ k ≤ 1 / δ := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  have hhalf : 1 / 2 < δ := half_lt_of_mem_window hδ
  have hinv2 : 1 / δ < 2 := by
    rw [div_lt_iff₀ hδ0]
    linarith
  induction k with
  | zero =>
    show X δ ≤ 1 / δ
    have hδX : δ * X δ < 1 := (window_X_bounds hδ).2.1
    rw [le_div_iff₀ hδ0]
    calc X δ * δ = δ * X δ := by ring
      _ ≤ 1 := hδX.le
  | succ k ih =>
    rcases le_or_lt 1 (forcedPath δ k) with hR | hL
    · rw [forcedPath_succ_of_ge_one hR,
        div_le_div_iff_of_pos_right hδ0]
      linarith
    · rw [forcedPath_succ_of_lt_one hL,
        div_le_div_iff_of_pos_right hδ0]
      linarith

/-- Difference formula along two forced paths with agreeing
digits: if `d_{k+j} = d_j` for `j < i`, then
`δⁱ (s_{k+i} - s_i) = s_k - X`.  Each agreeing digit divides
the difference of the states by `δ`. -/
theorem pow_mul_forcedPath_sub {δ : ℝ} (hδ : δ ∈ window) {k : ℕ}
    (i : ℕ)
    (hdig : ∀ j < i, forcedDigit δ (k + j) = forcedDigit δ j) :
    δ ^ i * (forcedPath δ (k + i) - forcedPath δ i)
      = forcedPath δ k - X δ := by
  obtain ⟨hδ0, -, -⟩ := window_bounds hδ
  induction i with
  | zero => simp only [pow_zero, add_zero, one_mul]; rfl
  | succ i ih =>
    have ih' := ih (fun j hj => hdig j (lt_trans hj (Nat.lt_succ_self i)))
    have hstep1 := forcedPath_eq_digit_add hδ0.ne' (k + i)
    have hstep2 := forcedPath_eq_digit_add hδ0.ne' i
    have hdigi : digit δ (k + i) = digit δ i := by
      rw [digit_eq_forcedDigit, digit_eq_forcedDigit,
        hdig i (Nat.lt_succ_self i)]
    have hidx : k + (i + 1) = (k + i) + 1 := by omega
    rw [hidx, pow_succ]
    have hdiff : δ * (forcedPath δ (k + i + 1) - forcedPath δ (i + 1))
        = forcedPath δ (k + i) - forcedPath δ i := by
      linarith [hstep1, hstep2, hdigi]
    calc δ ^ i * δ * (forcedPath δ (k + i + 1) - forcedPath δ (i + 1))
        = δ ^ i * (δ * (forcedPath δ (k + i + 1)
            - forcedPath δ (i + 1))) := by ring
      _ = δ ^ i * (forcedPath δ (k + i) - forcedPath δ i) := by
          rw [hdiff]
      _ = forcedPath δ k - X δ := ih'

/-- Greedy order preservation for the forced digits: for
`k ≥ 1` with no stop before `k`, `σᵏd ≺ d`, since `σᵏd` is
the greedy expansion of `sₖ < X` and `d` that of `X`. -/
theorem seqLexLt_shift_forcedDigit {δ : ℝ} (hδ : δ ∈ window)
    {k : ℕ} (hk : 1 ≤ k)
    (hguard : ∀ j < k, forcedPath δ j ∉ Set.Ico (δ * X δ) 1) :
    seqLexLt (seqShift (forcedDigit δ) k) (forcedDigit δ) := by
  obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδ
  have hsk : forcedPath δ k < X δ :=
    (forcedPath_nonneg_lt_X hδ hk hguard).2
  by_contra hnot
  rcases eq_or_ne (seqShift (forcedDigit δ) k) (forcedDigit δ)
    with heq | hne
  · -- Equal digits: the state difference `s_{k+i} - s_i`
    -- equals `(s_k - X)/δⁱ`, unbounded below, contradicting
    -- `0 ≤ s_{k+i}` and `s_i ≤ 1/δ`.
    have hdig : ∀ j, forcedDigit δ (k + j) = forcedDigit δ j :=
      fun j => congrFun heq j
    obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one
      (mul_pos hδ0 (sub_pos.2 hsk)) hδ1
    have hdiff := pow_mul_forcedPath_sub hδ i
      (fun j _ => hdig j)
    have hbound : -(δ ^ i / δ)
        ≤ δ ^ i * (forcedPath δ (k + i) - forcedPath δ i) := by
      have h1 : 0 ≤ forcedPath δ (k + i) :=
        forcedPath_nonneg_all hδ _
      have h2 : forcedPath δ i ≤ 1 / δ := forcedPath_le_inv hδ i
      have hpow : 0 ≤ δ ^ i := pow_nonneg hδ0.le i
      have h3 : -(1 / δ) ≤ forcedPath δ (k + i) - forcedPath δ i := by
        linarith
      calc -(δ ^ i / δ) = δ ^ i * (-(1 / δ)) := by ring
        _ ≤ δ ^ i * (forcedPath δ (k + i) - forcedPath δ i) :=
            mul_le_mul_of_nonneg_left h3 hpow
    rw [hdiff] at hbound
    have hlt : δ ^ i / δ < X δ - forcedPath δ k := by
      rw [div_lt_iff₀ hδ0]
      calc δ ^ i < δ * (X δ - forcedPath δ k) := hi
        _ = (X δ - forcedPath δ k) * δ := by ring
    linarith
  · -- First difference at `i`: it cannot favour the shift,
    -- for that would give `s_{k+i} ≥ 1 > s_i`, while agreeing
    -- digits before `i` give `s_{k+i} - s_i = (s_k - X)/δⁱ < 0`.
    obtain ⟨i, hpre, hdiff⟩ := exists_first_diff hne
    have hnotlt : ¬ seqShift (forcedDigit δ) k i < forcedDigit δ i :=
      fun hlt => hnot ⟨i, hpre, hlt⟩
    have hgt : forcedDigit δ i < seqShift (forcedDigit δ) k i :=
      lt_of_le_of_ne (le_of_not_lt hnotlt) (Ne.symm hdiff)
    have ha1 : forcedDigit δ (k + i) = 1 := by
      have hle := forcedDigit_le_one δ (k + i)
      unfold seqShift at hgt
      omega
    have hb0 : forcedDigit δ i = 0 := by
      have hle := forcedDigit_le_one δ (k + i)
      unfold seqShift at hgt
      omega
    have hs1 : 1 ≤ forcedPath δ (k + i) :=
      forcedDigit_eq_one_iff.1 ha1
    have hs0 : forcedPath δ i < 1 := forcedDigit_eq_zero_iff.1 hb0
    have hdiff' := pow_mul_forcedPath_sub hδ i
      (fun j hj => hpre j hj)
    have hpow : 0 < δ ^ i := pow_pos hδ0 i
    have hneg : forcedPath δ (k + i) - forcedPath δ i < 0 := by
      by_contra hc
      push_neg at hc
      have := mul_nonneg hpow.le hc
      rw [hdiff'] at this
      linarith
    linarith

/-! ## The indicator `u` at a point of `U`

Fix `δ ∈ U` stopping at `K`: `s_K ∈ (δX, 1)` and
`s_j < δX` or `s_j > 1` for `j < K`.  Then `u_j = d_j` for
`j < K`, `u_K = 1` (while `d_K = 0`), and `u_j = 0` for
`j > K`. -/

/-- At a point of `U` stopping at `K`, the indicator `u`
agrees with the forced digits before `K`, is `1` at `K`, and
vanishes after `K`. -/
theorem returnIndicator_eq_of_mem_plateauU {δ : ℝ}
    (hδ : δ ∈ plateauU) :
    ∃ K, 1 ≤ K ∧ forcedPath δ K ∈ Set.Ioo (δ * X δ) 1 ∧
      (∀ j < K, forcedPath δ j < δ * X δ ∨ 1 < forcedPath δ j) ∧
      (∀ j < K, returnIndicator δ j = forcedDigit δ j) ∧
      returnIndicator δ K = 1 ∧
      (∀ j, K < j → returnIndicator δ j = 0) := by
  obtain ⟨hδw, K, hK, hstrict⟩ := hδ
  have hK1 : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with rfl | hpos
    · exfalso
      have h0 : forcedPath δ 0 = X δ := rfl
      rw [h0] at hK
      have hX : 1 < X δ := (window_X_bounds hδw).2.2
      linarith [hK.2]
    · exact hpos
  have hguard : ∀ j < K, forcedPath δ j ∉ Set.Ico (δ * X δ) 1 := by
    intro j hj hmem
    rcases hstrict j hj with h | h <;> linarith [hmem.1, hmem.2]
  refine ⟨K, hK1, hK, hstrict, ?_, ?_, ?_⟩
  · intro j hj
    rcases hstrict j hj with h | h
    · have hnotmem : j + 1 ∉ returnSet δ := by
        rintro ⟨k', hk', hge, -⟩
        have : k' = j := by omega
        subst this
        linarith
      rw [returnIndicator_eq_zero_iff.2 hnotmem,
        forcedDigit_eq_zero_iff.2
          (lt_trans h (window_X_bounds hδw).2.1)]
    · have hmem : j + 1 ∈ returnSet δ :=
        ⟨j, rfl, le_trans (window_X_bounds hδw).2.1.le h.le,
          fun i hi => hguard i (lt_trans hi hj)⟩
      rw [returnIndicator_eq_one_iff.2 hmem,
        forcedDigit_eq_one_iff.2 h.le]
  · exact returnIndicator_eq_one_iff.2
      ⟨K, rfl, hK.1.le, hguard⟩
  · intro j hj
    exact returnIndicator_eq_zero_iff.2
      (not_mem_returnSet_of_stopped_before hj
        (show forcedPath δ K ∈ Set.Ico (δ * X δ) 1 from ⟨hK.1.le, hK.2⟩))

/-- Theorem C(4), lexicographic part: for `δ ∈ U` and
`k ≥ 1`, `σᵏu ≺ u` where `u = 1_{Aδ}`.

Proof: let `K` be the stopping index.  For `k > K` the shift
is identically `0` and `u₀ = 1`.  For `k ≤ K`, take the first
difference `i` between `σᵏd` and `d` (`seqLexLt_shift_forcedDigit`).
Then `i ≤ K - k`: otherwise `d` agrees with its shift up to
`K - k`, forcing `δX < s_{K-k} < 1` with `K - k < K`,
contradicting the strict comparisons at `δ ∈ U` (the case
`K - k = 0` gives `d_K = d₀`, i.e. `0 = 1`).  If `i < K - k`
the same index is a first difference for `u`.  If `i = K - k`,
then `u` and its shift agree up to `K - k` (both `1` there:
the shift sees `u_K`, and `u_{K-k} = d_{K-k} = d_i = 1`), the
shift vanishes afterwards, and `u` has a next `1` at or before
`K`, which is the first difference. -/
theorem seqLexLt_shift_returnIndicator {δ : ℝ} (hδ : δ ∈ plateauU)
    {k : ℕ} (hk : 1 ≤ k) :
    seqLexLt (seqShift (returnIndicator δ) k) (returnIndicator δ) := by
  have hδw : δ ∈ window := hδ.1
  obtain ⟨K, hK'1, hK', hstrict', hu_lt, huK, hu_gt⟩ :=
    returnIndicator_eq_of_mem_plateauU hδ
  have hguard : ∀ j < K, forcedPath δ j ∉ Set.Ico (δ * X δ) 1 := by
    intro j hj hmem
    rcases hstrict' j hj with h | h <;> linarith [hmem.1, hmem.2]
  have hu0 : returnIndicator δ 0 = 1 := by
    rw [hu_lt 0 hK'1]
    apply forcedDigit_eq_one_iff.2
    show 1 ≤ X δ
    exact (window_X_bounds hδw).2.2.le
  rcases lt_or_ge K k with hkK | hkK
  · refine ⟨0, fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩
    show seqShift (returnIndicator δ) k 0 < returnIndicator δ 0
    unfold seqShift
    simp only [add_zero]
    rw [hu_gt k hkK, hu0]
    norm_num
  · obtain ⟨i, hpre, hlt⟩ := seqLexLt_shift_forcedDigit hδw hk
      (fun j hj => by
        by_cases hjK : j < K
        · exact hguard j hjK
        · -- No stop before `k` needs the guard only up to `K`;
          -- but `j < k ≤ K` gives `j < K` unless `j = K = k`,
          -- excluded by `j < k`.
          omega)
    -- `hpre : ∀ j < i, d (k + j) = d j`, `hlt : d (k + i) < d i`
    -- (after unfolding `seqShift`).
    have hpre' : ∀ j < i, forcedDigit δ (k + j) = forcedDigit δ j :=
      hpre
    have hlt' : forcedDigit δ (k + i) < forcedDigit δ i := hlt
    have hd_i : forcedDigit δ i = 1 := by
      have hle := forcedDigit_le_one δ i
      omega
    have hi_le : i ≤ K - k := by
      by_contra hc
      push_neg at hc
      -- Agreement up to `K - k`.
      have hagree : forcedDigit δ K = forcedDigit δ (K - k) := by
        have h := hpre' (K - k) hc
        have hidx : k + (K - k) = K := by omega
        rwa [hidx] at h
      have hdK : forcedDigit δ K = 0 :=
        forcedDigit_eq_zero_iff.2 hK'.2
      rcases Nat.eq_zero_or_pos (K - k) with h0 | hpos
      · rw [h0] at hagree
        have hd0 : forcedDigit δ 0 = 1 := by
          apply forcedDigit_eq_one_iff.2
          show 1 ≤ X δ
          exact (window_X_bounds hδw).2.2.le
        rw [hdK, hd0] at hagree
        norm_num at hagree
      · have hdKm : forcedDigit δ (K - k) = 0 := by
          rw [← hagree, hdK]
        have hslt1 : forcedPath δ (K - k) < 1 :=
          forcedDigit_eq_zero_iff.1 hdKm
        -- Difference formula at `K - k`:
        -- `δ^{K-k} (s_K - s_{K-k}) = s_k - X < 0`.
        have hdiff := pow_mul_forcedPath_sub hδw (K - k)
          (fun j hj => hpre' j (lt_trans hj hc))
        have hidx : k + (K - k) = K := by omega
        rw [hidx] at hdiff
        have hsk : forcedPath δ k < X δ :=
          (forcedPath_nonneg_lt_X hδw hk
            (fun j hj => hguard j (by omega))).2
        obtain ⟨hδ0, -, -⟩ := window_bounds hδw
        have hpow : 0 < δ ^ (K - k) := pow_pos hδ0 _
        have hneg : forcedPath δ K - forcedPath δ (K - k) < 0 := by
          by_contra hcon
          push_neg at hcon
          have := mul_nonneg hpow.le hcon
          rw [hdiff] at this
          linarith
        have hgt : δ * X δ < forcedPath δ (K - k) := by
          linarith [hK'.1, hneg]
        rcases hstrict' (K - k) (by omega) with h | h <;> linarith
    rcases lt_or_eq_of_le hi_le with hi_lt | hi_eq
    · refine ⟨i, fun j hj => ?_, ?_⟩
      · show returnIndicator δ (k + j) = returnIndicator δ j
        rw [hu_lt (k + j) (by omega), hu_lt j (by omega)]
        exact hpre' j hj
      · show returnIndicator δ (k + i) < returnIndicator δ i
        rw [hu_lt (k + i) (by omega), hu_lt i (by omega)]
        exact hlt'
    · -- `i = K - k`: first difference at the next `1` of `u`
      -- after `K - k`, which exists at or before `K`.
      have hex : ∃ p, K - k < p ∧ returnIndicator δ p = 1 :=
        ⟨K, by omega, huK⟩
      set p := Nat.find hex with hp
      have hp_spec : K - k < p ∧ returnIndicator δ p = 1 :=
        Nat.find_spec hex
      have hp_min : ∀ q < p, ¬ (K - k < q ∧ returnIndicator δ q = 1) :=
        fun q hq => Nat.find_min hex hq
      refine ⟨p, fun j hj => ?_, ?_⟩
      · show returnIndicator δ (k + j) = returnIndicator δ j
        rcases lt_trichotomy j (K - k) with hj' | hj' | hj'
        · rw [hu_lt (k + j) (by omega), hu_lt j (by omega)]
          exact hpre' j (by omega)
        · subst hj'
          have h1 : returnIndicator δ (k + (K - k)) = 1 := by
            have hidx : k + (K - k) = K := by omega
            rw [hidx]; exact huK
          have h2 : returnIndicator δ (K - k) = 1 := by
            rw [hu_lt (K - k) (by omega)]
            have : K - k = i := by omega
            rw [this]; exact hd_i
          rw [h1, h2]
        · have h1 : returnIndicator δ (k + j) = 0 :=
            hu_gt (k + j) (by omega)
          have h2 : returnIndicator δ j = 0 := by
            by_contra hcon
            have hj1 : returnIndicator δ j = 1 := by
              have hle := returnIndicator_le_one δ j
              omega
            exact hp_min j hj ⟨hj', hj1⟩
          rw [h1, h2]
      · show returnIndicator δ (k + p) < returnIndicator δ p
        rw [hu_gt (k + p) (by omega), hp_spec.2]
        norm_num

/-! ## Greedy expansion of `1` in base `e^{h(δ)}`; simple Parry

A sequence `a` is the greedy expansion of `1` in base `γ ∈ (1, 2]`
if the remainder algorithm `r₀ = 1`, `aᵢ = 1` iff `γ rᵢ ≥ 1`,
`rᵢ₊₁ = γ rᵢ - aᵢ` produces `a` with all remainders in `[0, 1]`.
A simple Parry number is a `γ` admitting such an expansion of
finite support.  These are the standard notions; Parry's
lexicographic criterion is not assumed — the tail estimate that
the criterion would supply is proved from `σᵏu ≺ u` directly. -/

/-- `a` is the greedy expansion of `1` in base `γ`, via the
remainder algorithm. -/
def IsGreedyExpansionOfOne (γ : ℝ) (a : ℕ → ℕ) : Prop :=
  1 < γ ∧ γ ≤ 2 ∧ ∃ r : ℕ → ℝ, r 0 = 1 ∧ ∀ i,
    0 ≤ r i ∧ r i ≤ 1 ∧
    a i = (if 1 ≤ γ * r i then 1 else 0) ∧
    r (i + 1) = γ * r i - (a i : ℝ)

/-- `γ` is a simple Parry number: the greedy expansion of `1`
in base `γ` is finite. -/
def IsSimpleParryNumber (γ : ℝ) : Prop :=
  ∃ a, IsGreedyExpansionOfOne γ a ∧ ∃ K, ∀ i, K < i → a i = 0

/-- Greedy expansions of `1` in a given base are unique: the
remainders, hence the digits, are determined inductively. -/
theorem IsGreedyExpansionOfOne.unique {γ : ℝ} {a b : ℕ → ℕ}
    (ha : IsGreedyExpansionOfOne γ a)
    (hb : IsGreedyExpansionOfOne γ b) : a = b := by
  obtain ⟨-, -, r, hr0, hr⟩ := ha
  obtain ⟨-, -, s, hs0, hs⟩ := hb
  have key : ∀ i, r i = s i ∧ a i = b i := by
    intro i
    induction i with
    | zero =>
      have hdig : a 0 = b 0 := by
        rw [(hr 0).2.2.1, (hs 0).2.2.1, hr0, hs0]
      exact ⟨by rw [hr0, hs0], hdig⟩
    | succ i ih =>
      have hdig : a (i + 1) = b (i + 1) := by
        rw [(hr (i + 1)).2.2.1, (hs (i + 1)).2.2.1]
        have hsucc : r (i + 1) = s (i + 1) := by
          rw [(hr i).2.2.2, (hs i).2.2.2, ih.1, ih.2]
        rw [hsucc]
      refine ⟨?_, hdig⟩
      rw [(hr i).2.2.2, (hs i).2.2.2, ih.1, ih.2]
  funext i
  exact (key i).2

/-- The tail `T_m = ∑_{j ≥ 0} u_{m+j} z*^{j+1}` of the
indicator series.  `T₀ = Gδ(z*) = 1`, and
`T_m = u_m z* + z* T_{m+1}`, so `T_{m+1} = e^{h} T_m - u_m`:
the `T_m` are the remainders of the greedy algorithm in base
`e^{h(δ)} = 1/z*`, provided `T_m < 1` for `m ≥ 1`. -/
noncomputable def returnTail (δ : ℝ) (m : ℕ) : ℝ :=
  ∑' j, (returnIndicator δ (m + j) : ℝ) * (zStar δ) ^ (j + 1)

/-- The value `W_m = ∑_{j ≥ 0} u_{m+j} z*^j`, so
`T_m = z* W_m`. -/
noncomputable def returnValue (δ : ℝ) (m : ℕ) : ℝ :=
  ∑' j, (returnIndicator δ (m + j) : ℝ) * (zStar δ) ^ j

theorem summable_returnValue_terms {δ : ℝ} (hδ : δ ∈ window)
    (m : ℕ) :
    Summable (fun j => (returnIndicator δ (m + j) : ℝ)
      * (zStar δ) ^ j) := by
  obtain ⟨hz, -⟩ := zStar_spec hδ
  apply Summable.of_norm_bounded (fun j => (zStar δ) ^ j)
    (summable_geometric_of_lt_one hz.1.le hz.2)
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hz.1.le]
  have hu : (returnIndicator δ (m + j) : ℝ) ≤ 1 := by
    exact_mod_cast returnIndicator_le_one δ (m + j)
  calc |(returnIndicator δ (m + j) : ℝ)| * (zStar δ) ^ j
      ≤ 1 * (zStar δ) ^ j :=
        mul_le_mul_of_nonneg_right
          (by rwa [abs_of_nonneg (by positivity)]) (pow_nonneg hz.1.le j)
    _ = (zStar δ) ^ j := one_mul _

theorem summable_returnTail_terms {δ : ℝ} (hδ : δ ∈ window)
    (m : ℕ) :
    Summable (fun j => (returnIndicator δ (m + j) : ℝ)
      * (zStar δ) ^ (j + 1)) := by
  have h := (summable_returnValue_terms hδ m).mul_left (zStar δ)
  apply h.congr
  intro j
  rw [pow_succ]
  ring

theorem returnValue_nonneg {δ : ℝ} (hδ : δ ∈ window) (m : ℕ) :
    0 ≤ returnValue δ m := by
  obtain ⟨hz, -⟩ := zStar_spec hδ
  apply tsum_nonneg
  intro j
  exact mul_nonneg (by exact_mod_cast Nat.zero_le _)
    (pow_nonneg hz.1.le j)

theorem returnTail_nonneg {δ : ℝ} (hδ : δ ∈ window) (m : ℕ) :
    0 ≤ returnTail δ m := by
  obtain ⟨hz, -⟩ := zStar_spec hδ
  apply tsum_nonneg
  intro j
  exact mul_nonneg (by exact_mod_cast Nat.zero_le _)
    (pow_nonneg hz.1.le _)

theorem returnTail_eq_mul_returnValue (δ : ℝ) (m : ℕ) :
    returnTail δ m = zStar δ * returnValue δ m := by
  unfold returnTail returnValue
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [pow_succ]
  ring

/-- Splitting the value series after `i + 1` terms:
`W_m = ∑_{j ≤ i} u_{m+j} z*^j + z*^{i+1} W_{m+i+1}`. -/
theorem returnValue_split {δ : ℝ} (hδ : δ ∈ window) (m i : ℕ) :
    returnValue δ m
      = (∑ j ∈ Finset.range (i + 1),
          (returnIndicator δ (m + j) : ℝ) * (zStar δ) ^ j)
        + (zStar δ) ^ (i + 1) * returnValue δ (m + i + 1) := by
  have hsplit := sum_add_tsum_nat_add (i + 1)
    (summable_returnValue_terms hδ m)
  unfold returnValue at *
  rw [← hsplit]
  congr 1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  have hidx : m + (j + (i + 1)) = (m + i + 1) + j := by omega
  rw [hidx, pow_add]
  ring

/-- `T₀ = 1`: this is `Gδ(z*) = 1` (`zStar_spec`), rewritten
with the indicator. -/
theorem returnTail_zero {δ : ℝ} (hδ : δ ∈ window) :
    returnTail δ 0 = 1 := by
  obtain ⟨hz, hG⟩ := zStar_spec hδ
  rw [G_eq_tsum_indicator hz.1.le hz.2] at hG
  rw [← hG]
  unfold returnTail
  apply tsum_congr
  intro j
  simp only [zero_add]
  by_cases hj : j + 1 ∈ returnSet δ
  · rw [if_pos hj, returnIndicator_eq_one_iff.2 hj]
    norm_num
  · rw [if_neg hj, returnIndicator_eq_zero_iff.2 hj]
    norm_num

/-- The tail recurrence `T_m = u_m z* + z* T_{m+1}`. -/
theorem returnTail_eq {δ : ℝ} (hδ : δ ∈ window) (m : ℕ) :
    returnTail δ m = (returnIndicator δ m : ℝ) * zStar δ
      + zStar δ * returnTail δ (m + 1) := by
  have hsplit := sum_add_tsum_nat_add 1
    (summable_returnTail_terms hδ m)
  calc returnTail δ m
      = (returnIndicator δ m : ℝ) * zStar δ
        + ∑' j, (returnIndicator δ (m + (j + 1)) : ℝ)
            * (zStar δ) ^ (j + 1 + 1) := by
        unfold returnTail
        rw [← hsplit, Finset.sum_range_one]
        simp
    _ = (returnIndicator δ m : ℝ) * zStar δ
        + zStar δ * returnTail δ (m + 1) := by
        congr 1
        unfold returnTail
        rw [← tsum_mul_left]
        apply tsum_congr
        intro j
        have hidx : m + (j + 1) = (m + 1) + j := by omega
        rw [hidx]
        ring

/-- The key tail estimate: for `δ ∈ U` and `m ≥ 1`,
`T_m < 1`.  This is what Parry's criterion would give from
`σᵏu ≺ u`; here it is proved directly by downward induction
from beyond the support of `u`.  Given the first difference
`i` between `σᵐu` and `u` (so `u_i = 1`, `u_{m+i} = 0`, and
the prefixes agree), splitting both value series at `i + 1`
gives `W₀ - W_m ≥ z*ⁱ (1 - T_{m+i+1}) > 0` by the induction
hypothesis at the larger index `m + i + 1`; hence
`T_m = z* W_m < z* W₀ = T₀ = 1`. -/
theorem returnTail_lt_one {δ : ℝ} (hδ : δ ∈ plateauU)
    {m : ℕ} (hm : 1 ≤ m) : returnTail δ m < 1 := by
  have hδw : δ ∈ window := hδ.1
  obtain ⟨hz, -⟩ := zStar_spec hδw
  obtain ⟨K, -, -, -, -, -, hu_gt⟩ :=
    returnIndicator_eq_of_mem_plateauU hδ
  -- Downward induction on `K + 1 - m`.
  have key : ∀ N m, K + 1 - m ≤ N → 1 ≤ m → returnTail δ m < 1 := by
    intro N
    induction N with
    | zero =>
      intro m hmN _hm1
      have hmK : K < m := by omega
      have hzero : returnTail δ m = 0 := by
        unfold returnTail
        have hfun : (fun j => (returnIndicator δ (m + j) : ℝ)
            * (zStar δ) ^ (j + 1)) = fun _ => 0 := by
          funext j
          rw [hu_gt (m + j) (by omega)]
          norm_num
        rw [hfun]
        simp
      rw [hzero]
      norm_num
    | succ N ih =>
      intro m hmN hm1
      rcases lt_or_ge K m with hmK | hmK
      · have hzero : returnTail δ m = 0 := by
          unfold returnTail
          have hfun : (fun j => (returnIndicator δ (m + j) : ℝ)
              * (zStar δ) ^ (j + 1)) = fun _ => 0 := by
            funext j
            rw [hu_gt (m + j) (by omega)]
            norm_num
          rw [hfun]
          simp
        rw [hzero]
        norm_num
      · obtain ⟨i, hpre, hlt⟩ :=
          seqLexLt_shift_returnIndicator hδ hm1
        -- `hpre : ∀ j < i, u (m + j) = u j`, `hlt : u (m + i) < u i`
        have hpre' : ∀ j < i,
            returnIndicator δ (m + j) = returnIndicator δ j := hpre
        have hlt' : returnIndicator δ (m + i)
            < returnIndicator δ i := hlt
        have hui : returnIndicator δ i = 1 := by
          have hle := returnIndicator_le_one δ i
          omega
        have humi : returnIndicator δ (m + i) = 0 := by omega
        have htail_next : returnTail δ (m + i + 1) < 1 :=
          ih (m + i + 1) (by omega) (by omega)
        -- Split both values at `i + 1`.
        have hsplit0 := returnValue_split hδw 0 i
        have hsplitm := returnValue_split hδw m i
        simp only [zero_add] at hsplit0
        -- The prefixes differ by exactly `z*ⁱ`.
        have hprefix : (∑ j ∈ Finset.range (i + 1),
              (returnIndicator δ j : ℝ) * (zStar δ) ^ j)
            = (∑ j ∈ Finset.range (i + 1),
              (returnIndicator δ (m + j) : ℝ) * (zStar δ) ^ j)
              + (zStar δ) ^ i := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, hui, humi]
          have hpre_sum : (∑ j ∈ Finset.range i,
                (returnIndicator δ j : ℝ) * (zStar δ) ^ j)
              = ∑ j ∈ Finset.range i,
                (returnIndicator δ (m + j) : ℝ) * (zStar δ) ^ j := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [Finset.mem_range] at hj
            rw [hpre' j hj]
          rw [hpre_sum]
          norm_num
        have hvalue_lt : returnValue δ m < returnValue δ 0 := by
          rw [hsplit0, hsplitm, hprefix]
          have h1 : (zStar δ) ^ (i + 1) * returnValue δ (m + i + 1)
              < (zStar δ) ^ i := by
            rw [pow_succ]
            have h2 : returnTail δ (m + i + 1)
                = zStar δ * returnValue δ (m + i + 1) :=
              returnTail_eq_mul_returnValue δ _
            have hpow : 0 < (zStar δ) ^ i := pow_pos hz.1 i
            nlinarith [htail_next, h2, hpow, hz.1]
          have h3 : 0 ≤ (zStar δ) ^ (i + 1)
              * returnValue δ (0 + i + 1) := by
            apply mul_nonneg (pow_nonneg hz.1.le _)
            exact returnValue_nonneg hδw _
          simp only [zero_add] at h3 ⊢
          linarith
        have htail0 : returnTail δ 0 = 1 := returnTail_zero hδw
        rw [returnTail_eq_mul_returnValue] at htail0 ⊢
        have := mul_lt_mul_of_pos_left hvalue_lt hz.1
        linarith
  exact key (K + 1 - m) m le_rfl hm

/-- `e^{h(δ)} = 1 / z*(δ)`. -/
theorem exp_h_eq_inv_zStar {δ : ℝ} (hδ : δ ∈ window) :
    Real.exp (h δ) = 1 / zStar δ := by
  obtain ⟨hz, -⟩ := zStar_spec hδ
  unfold h
  rw [Real.exp_neg, Real.exp_log hz.1, one_div]

/-- Theorem C(4), greedy-expansion part: for `δ ∈ U`,
`u = 1_{Aδ}` is the greedy expansion of `1` in base
`e^{h(δ)}`.  The remainders are the tails `T_m`; the digit
condition at `m` is `T_{m+1} < 1` when `u_m = 0`
(`returnTail_lt_one`) and `T_m ≥ z*` when `u_m = 1`. -/
theorem returnIndicator_isGreedyExpansionOfOne {δ : ℝ}
    (hδ : δ ∈ plateauU) :
    IsGreedyExpansionOfOne (Real.exp (h δ)) (returnIndicator δ) := by
  have hδw : δ ∈ window := hδ.1
  obtain ⟨hz, -⟩ := zStar_spec hδw
  have hγ : Real.exp (h δ) = 1 / zStar δ := exp_h_eq_inv_zStar hδw
  have hγ1 : 1 < Real.exp (h δ) :=
    Real.one_lt_exp_iff.2 (h_pos_of_mem_window hδw)
  have hγ2 : Real.exp (h δ) ≤ 2 := by
    have hle : Real.exp (h δ) ≤ Real.exp (Real.log 2) :=
      Real.exp_le_exp.2 (h_le_log_two hδw)
    rwa [Real.exp_log (by norm_num)] at hle
  refine ⟨hγ1, hγ2, returnTail δ, returnTail_zero hδw, fun m => ?_⟩
  have hrec : returnTail δ (m + 1)
      = Real.exp (h δ) * returnTail δ m
        - (returnIndicator δ m : ℝ) := by
    have h := returnTail_eq hδw m
    rw [hγ]
    field_simp [hz.1.ne']
    linear_combination -h
  refine ⟨returnTail_nonneg hδw m, ?_, ?_, hrec⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [returnTail_zero hδw]
    · exact (returnTail_lt_one hδ hm).le
  · by_cases hum : returnIndicator δ m = 1
    · have hge : 1 ≤ Real.exp (h δ) * returnTail δ m := by
        have h := returnTail_eq hδw m
        rw [hum] at h
        norm_num at h
        have htail_nn := returnTail_nonneg hδw (m + 1)
        rw [hγ, one_div, inv_mul_eq_div, one_le_div hz.1]
        have hprod := mul_nonneg hz.1.le htail_nn
        linarith [h, hprod]
      rw [if_pos hge, hum]
    · have hum0 : returnIndicator δ m = 0 := by
        have hle := returnIndicator_le_one δ m
        omega
      have hlt : Real.exp (h δ) * returnTail δ m < 1 := by
        have h := hrec
        rw [hum0] at h
        norm_num at h
        rw [← h]
        exact returnTail_lt_one hδ (by omega)
      rw [if_neg (not_le.2 hlt), hum0]

/-- Theorem C(4), Parry part: for `δ ∈ U`, `e^{h(δ)}` is a
simple Parry number, with finite greedy expansion `u = 1_{Aδ}`
(support inside `[0, K]`, `K` the stopping index). -/
theorem exp_h_isSimpleParryNumber {δ : ℝ} (hδ : δ ∈ plateauU) :
    IsSimpleParryNumber (Real.exp (h δ)) := by
  obtain ⟨K, -, -, -, -, -, hu_gt⟩ :=
    returnIndicator_eq_of_mem_plateauU hδ
  exact ⟨returnIndicator δ,
    returnIndicator_isGreedyExpansionOfOne hδ, K, hu_gt⟩

/-- The expansion sum: `∑_{i} u_i z*^{i+1} = 1`, i.e.
`∑ u_i (e^{h})^{-i-1} = 1` since `e^{-h} = z*`. -/
theorem tsum_returnIndicator_zStar {δ : ℝ} (hδ : δ ∈ window) :
    (∑' i, (returnIndicator δ i : ℝ) * (zStar δ) ^ (i + 1)) = 1 := by
  have h := returnTail_zero hδ
  unfold returnTail at h
  simpa using h

/-- Equal entropy at two points of `U` gives equal indicators:
both are the greedy expansion of `1` in the same base
`e^{h}`, and greedy expansions are unique.  This is the
paper's "injectivity of `u ↦ e^h`". -/
theorem returnIndicator_eq_of_h_eq {δ δ' : ℝ}
    (hδ : δ ∈ plateauU) (hδ' : δ' ∈ plateauU)
    (hh : h δ' = h δ) :
    returnIndicator δ' = returnIndicator δ := by
  have hγ : Real.exp (h δ') = Real.exp (h δ) := by rw [hh]
  have ha := returnIndicator_isGreedyExpansionOfOne hδ'
  rw [hγ] at ha
  exact IsGreedyExpansionOfOne.unique ha
    (returnIndicator_isGreedyExpansionOfOne hδ)

/-- Equal indicators give equal return sets. -/
theorem returnSet_eq_of_returnIndicator_eq {δ δ' : ℝ}
    (hu : returnIndicator δ' = returnIndicator δ) :
    returnSet δ' = returnSet δ := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor <;> rintro ⟨k, hk, -, -⟩ <;> omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := congrFun hu m
    constructor
    · intro hmem
      have h1 : returnIndicator δ m = 1 := by
        rw [← h]
        exact returnIndicator_eq_one_iff.2 hmem
      exact returnIndicator_eq_one_iff.1 h1
    · intro hmem
      have h1 : returnIndicator δ' m = 1 := by
        rw [h]
        exact returnIndicator_eq_one_iff.2 hmem
      exact returnIndicator_eq_one_iff.1 h1

/-! ## Fixed digit patterns: sign functions and monotonicity

For a fixed binary pattern `d`, the forced-path state `sⱼ(δ)`
computed with those digits satisfies
`X(δ) = ∑_{t<j} d_t δ^t + δʲ sⱼ(δ)`.  Hence the comparisons
`sⱼ > 1` and `sⱼ > δX` have the signs of
`I_j(δ) = X(δ) - ∑_{t<j} d_t δ^t - δʲ` and
`H_j(δ) = (1 - δ^{j+1}) X(δ) - ∑_{t<j} d_t δ^t`.
Both are strictly increasing on `(0, 1)`: using
`X(δ) = 1/(1-δ) - 1/δ` one gets the explicit formulas
`I_j(δ) = δ^{j+1}/(1-δ) - 1/δ + ∑_{t<j} (1-d_t) δ^t` and
`H_j(δ) = -1/δ + ∑_{t<j} (1-d_t) δ^t + 2δʲ`,
in which `-1/δ` is strictly increasing and every other term is
non-decreasing.  This is the elementary content of the paper's
Lemma T derivative estimate `s'_k > 0`, `(s_k - δX)' > 0`
needed here. -/

/-- Sign function for the comparison `sⱼ > 1` at fixed pattern. -/
noncomputable def patternSignOne (d : ℕ → ℕ) (j : ℕ) (δ : ℝ) : ℝ :=
  X δ - (∑ t ∈ Finset.range j, (d t : ℝ) * δ ^ t) - δ ^ j

/-- Sign function for the comparison `sⱼ > δX` at fixed pattern. -/
noncomputable def patternSignDeltaX (d : ℕ → ℕ) (j : ℕ) (δ : ℝ) : ℝ :=
  (1 - δ ^ (j + 1)) * X δ - ∑ t ∈ Finset.range j, (d t : ℝ) * δ ^ t

theorem X_eq_inv_sub {δ : ℝ} (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) :
    X δ = 1 / (1 - δ) - 1 / δ := by
  unfold X
  have h1 : (1 : ℝ) - δ ≠ 0 := sub_ne_zero.2 (Ne.symm hδ1)
  field_simp [hδ0, h1]
  ring

theorem geom_sum_range_succ {δ : ℝ} (hδ1 : δ ≠ 1) (j : ℕ) :
    (∑ t ∈ Finset.range (j + 1), δ ^ t) = (1 - δ ^ (j + 1)) / (1 - δ) := by
  rw [geom_sum_eq hδ1]
  have h1 : (1 : ℝ) - δ ≠ 0 := sub_ne_zero.2 (Ne.symm hδ1)
  have h2 : δ - 1 ≠ 0 := sub_ne_zero.2 hδ1
  field_simp [h1, h2]
  ring

/-- Explicit formula for `patternSignOne`. -/
theorem patternSignOne_eq_formula {d : ℕ → ℕ} {j : ℕ} {δ : ℝ}
    (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) :
    patternSignOne d j δ
      = δ ^ (j + 1) / (1 - δ) - 1 / δ
        + ∑ t ∈ Finset.range j, (1 - (d t : ℝ)) * δ ^ t := by
  have hgeom := geom_sum_range_succ hδ1 j
  rw [Finset.sum_range_succ] at hgeom
  have hsum : (∑ t ∈ Finset.range j, (1 - (d t : ℝ)) * δ ^ t)
      = (∑ t ∈ Finset.range j, δ ^ t)
        - ∑ t ∈ Finset.range j, (d t : ℝ) * δ ^ t := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring
  unfold patternSignOne
  rw [X_eq_inv_sub hδ0 hδ1, hsum]
  have h1 : (1 : ℝ) / (1 - δ)
      = (∑ t ∈ Finset.range j, δ ^ t) + δ ^ j
        + δ ^ (j + 1) / (1 - δ) := by
    rw [hgeom]
    have h1 : (1 : ℝ) - δ ≠ 0 := sub_ne_zero.2 (Ne.symm hδ1)
    field_simp [h1]
  linarith [h1]

/-- Explicit formula for `patternSignDeltaX`. -/
theorem patternSignDeltaX_eq_formula {d : ℕ → ℕ} {j : ℕ} {δ : ℝ}
    (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) :
    patternSignDeltaX d j δ
      = -(1 / δ) + (∑ t ∈ Finset.range j, (1 - (d t : ℝ)) * δ ^ t)
        + 2 * δ ^ j := by
  have hgeom := geom_sum_range_succ hδ1 j
  rw [Finset.sum_range_succ] at hgeom
  have hsum : (∑ t ∈ Finset.range j, (1 - (d t : ℝ)) * δ ^ t)
      = (∑ t ∈ Finset.range j, δ ^ t)
        - ∑ t ∈ Finset.range j, (d t : ℝ) * δ ^ t := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring
  unfold patternSignDeltaX
  rw [X_eq_inv_sub hδ0 hδ1, hsum]
  have h1 : (1 - δ ^ (j + 1)) * (1 / (1 - δ) - 1 / δ)
      = (∑ t ∈ Finset.range j, δ ^ t) + δ ^ j
        - (1 - δ ^ (j + 1)) / δ := by
    have h2 : (1 - δ ^ (j + 1)) / (1 - δ)
        = (∑ t ∈ Finset.range j, δ ^ t) + δ ^ j := hgeom.symm
    calc (1 - δ ^ (j + 1)) * (1 / (1 - δ) - 1 / δ)
        = (1 - δ ^ (j + 1)) / (1 - δ) - (1 - δ ^ (j + 1)) / δ := by
          rw [mul_sub, mul_one_div, mul_one_div]
      _ = (∑ t ∈ Finset.range j, δ ^ t) + δ ^ j
          - (1 - δ ^ (j + 1)) / δ := by rw [h2]
  rw [h1]
  have hpow : δ ^ (j + 1) / δ = δ ^ j := by
    rw [pow_succ]
    field_simp [hδ0]
  have h3 : (1 - δ ^ (j + 1)) / δ = 1 / δ - δ ^ j := by
    rw [sub_div, hpow]
  rw [h3]
  ring

/-- The pattern sum `∑_{t<j} (1-d_t) δ^t` is non-decreasing in
`δ ≥ 0` for binary `d`. -/
theorem pattern_sum_mono {d : ℕ → ℕ} (hd : ∀ t, d t ≤ 1) (j : ℕ)
    {δ δ' : ℝ} (hδ0 : 0 ≤ δ) (hle : δ ≤ δ') :
    (∑ t ∈ Finset.range j, (1 - (d t : ℝ)) * δ ^ t)
      ≤ ∑ t ∈ Finset.range j, (1 - (d t : ℝ)) * δ' ^ t := by
  apply Finset.sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left _ _
  · exact pow_le_pow_left₀ hδ0 hle t
  · have hdt : (d t : ℝ) ≤ 1 := by exact_mod_cast hd t
    linarith

/-- `patternSignOne d j` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_patternSignOne {d : ℕ → ℕ}
    (hd : ∀ t, d t ≤ 1) (j : ℕ) :
    StrictMonoOn (patternSignOne d j) (Set.Ioo 0 1) := by
  intro δ hδ δ' hδ' hlt
  rw [patternSignOne_eq_formula hδ.1.ne' (ne_of_lt hδ.2),
    patternSignOne_eq_formula hδ'.1.ne' (ne_of_lt hδ'.2)]
  have hA : δ ^ (j + 1) / (1 - δ) ≤ δ' ^ (j + 1) / (1 - δ') := by
    rw [div_le_div_iff₀ (by linarith [hδ.2]) (by linarith [hδ'.2])]
    exact mul_le_mul (pow_le_pow_left₀ hδ.1.le hlt.le _)
      (by linarith) (by linarith [hδ'.2]) (pow_nonneg hδ'.1.le _)
  have hB : -(1 / δ) < -(1 / δ') := by
    have h := one_div_lt_one_div_of_lt hδ.1 hlt
    linarith
  have hC := pattern_sum_mono hd j hδ.1.le hlt.le
  linarith [hA, hB, hC]

/-- `patternSignDeltaX d j` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_patternSignDeltaX {d : ℕ → ℕ}
    (hd : ∀ t, d t ≤ 1) (j : ℕ) :
    StrictMonoOn (patternSignDeltaX d j) (Set.Ioo 0 1) := by
  intro δ hδ δ' hδ' hlt
  rw [patternSignDeltaX_eq_formula hδ.1.ne' (ne_of_lt hδ.2),
    patternSignDeltaX_eq_formula hδ'.1.ne' (ne_of_lt hδ'.2)]
  have hB : -(1 / δ) < -(1 / δ') := by
    have h := one_div_lt_one_div_of_lt hδ.1 hlt
    linarith
  have hC := pattern_sum_mono hd j hδ.1.le hlt.le
  have hD : 2 * δ ^ j ≤ 2 * δ' ^ j := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact pow_le_pow_left₀ hδ.1.le hlt.le j
  linarith [hB, hC, hD]

/-- If the forced digits at `δ` agree with the pattern `d`
before `j`, then `patternSignOne d j δ = δʲ (sⱼ - 1)`. -/
theorem patternSignOne_eq {δ : ℝ} (hδ : δ ∈ window) {d : ℕ → ℕ}
    {j : ℕ} (hdig : ∀ t < j, forcedDigit δ t = d t) :
    patternSignOne d j δ = δ ^ j * (forcedPath δ j - 1) := by
  obtain ⟨hδ0, -, -⟩ := window_bounds hδ
  have hsum : (∑ t ∈ Finset.range j, (d t : ℝ) * δ ^ t)
      = ∑ t ∈ Finset.range j, digit δ t * δ ^ t := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    rw [digit_eq_forcedDigit, hdig t ht]
  have hX := X_eq_sum_digit hδ0.ne' j
  unfold patternSignOne
  rw [hsum, hX]
  ring

/-- If the forced digits at `δ` agree with the pattern `d`
before `j`, then
`patternSignDeltaX d j δ = δʲ (sⱼ - δX)`. -/
theorem patternSignDeltaX_eq {δ : ℝ} (hδ : δ ∈ window) {d : ℕ → ℕ}
    {j : ℕ} (hdig : ∀ t < j, forcedDigit δ t = d t) :
    patternSignDeltaX d j δ = δ ^ j * (forcedPath δ j - δ * X δ) := by
  obtain ⟨hδ0, -, -⟩ := window_bounds hδ
  have hsum : (∑ t ∈ Finset.range j, (d t : ℝ) * δ ^ t)
      = ∑ t ∈ Finset.range j, digit δ t * δ ^ t := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    rw [digit_eq_forcedDigit, hdig t ht]
  have hX := X_eq_sum_digit hδ0.ne' j
  unfold patternSignDeltaX
  rw [hsum]
  have hpow : δ ^ (j + 1) = δ ^ j * δ := by rw [pow_succ]
  linear_combination hX - X δ * hpow

/-- Two points of `U` with the same return set lie in one
component of `U`.  Indeed the whole interval between them lies
in `U`: the stopping index and digit pattern are determined by
the return set, and for the fixed pattern the strict
comparisons at the endpoints persist inside by strict
monotonicity of the sign functions. -/
theorem mem_connectedComponentIn_plateauU_of_returnSet_eq
    {δ δ' : ℝ} (hδ : δ ∈ plateauU) (hδ' : δ' ∈ plateauU)
    (hA : returnSet δ' = returnSet δ) :
    δ' ∈ connectedComponentIn plateauU δ := by
  -- The interval between two points of `U` with equal return
  -- sets is contained in `U`.
  have hinterval : ∀ a b : ℝ, a ∈ plateauU → b ∈ plateauU →
      returnSet b = returnSet a → a ≤ b →
      ∀ x ∈ Set.Icc a b, x ∈ plateauU := by
    intro a b ha hb hAab hab x hx
    obtain ⟨hx1, hx2⟩ := hx
    have haw : a ∈ window := ha.1
    have hbw : b ∈ window := hb.1
    have hxw : x ∈ window := ⟨lt_of_lt_of_le haw.1 hx1,
      lt_of_le_of_lt hx2 hbw.2⟩
    obtain ⟨K, hK1, hK, hstrict, hu_lt, huK, hu_gt⟩ :=
      returnIndicator_eq_of_mem_plateauU ha
    obtain ⟨K', hK'1, hK', hstrict', hu'_lt, hu'K, hu'_gt⟩ :=
      returnIndicator_eq_of_mem_plateauU hb
    -- Indicators agree, since return sets do.
    have hu : returnIndicator b = returnIndicator a := by
      funext i
      by_cases hi : i + 1 ∈ returnSet a
      · rw [returnIndicator_eq_one_iff.2 hi,
          returnIndicator_eq_one_iff.2 (by rwa [hAab])]
      · rw [returnIndicator_eq_zero_iff.2 hi,
          returnIndicator_eq_zero_iff.2 (by rwa [hAab])]
    -- Stopping indices agree.
    have hKK : K = K' := by
      rcases lt_trichotomy K' K with h | h | h
      · have h1 : returnIndicator a K' = 1 := by
          rw [← congrFun hu K']; exact hu'K
        rw [hu_lt K' h] at h1
        have h2 : forcedDigit a K' = 1 := h1
        -- `s_{K'} > 1` at `a`, but also the digit at `b` is
        -- the terminal `1`; no contradiction yet — use instead
        -- that `u_K = 1` at `a` forces `u_K = 1` at `b`,
        -- contradicting vanishing after `K'`.
        have h3 : returnIndicator b K = 1 := by
          rw [congrFun hu K]; exact huK
        rw [hu'_gt K (by omega)] at h3
        norm_num at h3
      · exact h.symm
      · have h3 : returnIndicator b K = 1 := by
          rw [congrFun hu K]; exact huK
        -- `K < K'`: symmetric argument with roles swapped is
        -- not needed; `u_{K'} = 1` at `b` gives `u_{K'} = 1`
        -- at `a`, contradicting vanishing after `K`.
        have h4 : returnIndicator a K' = 1 := by
          rw [← congrFun hu K']; exact hu'K
        rw [hu_gt K' h] at h4
        norm_num at h4
    subst hKK
    -- The pattern is the forced digits at `a`; at `b` the
    -- digits before `K` agree with it (both equal the
    -- indicator there).
    set d : ℕ → ℕ := forcedDigit a with hd
    have hd_le : ∀ t, d t ≤ 1 := fun t => forcedDigit_le_one a t
    have hdig_b : ∀ t < K, forcedDigit b t = d t := by
      intro t ht
      rw [← hu'_lt t ht, ← hu_lt t ht, congrFun hu t]
    have hdig_a : ∀ t < K, forcedDigit a t = d t := fun t _ => rfl
    -- Sign conditions at the endpoints, for each `j ≤ K`.
    -- For `j < K`: `d j = 1` gives `patternSignOne > 0` at both
    -- endpoints; `d j = 0` gives `patternSignDeltaX < 0` at
    -- both.  For `j = K`: `patternSignDeltaX > 0` and
    -- `patternSignOne < 0` at both.
    have ha01 : a ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨(window_bounds haw).1, (window_bounds haw).2.1⟩
    have hb01 : b ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨(window_bounds hbw).1, (window_bounds hbw).2.1⟩
    have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨(window_bounds hxw).1, (window_bounds hxw).2.1⟩
    have hmono1 := strictMonoOn_patternSignOne hd_le
    have hmonoX := strictMonoOn_patternSignDeltaX hd_le
    -- Persistence of strict signs inside the interval.
    have hpos_of_left : ∀ (f : ℝ → ℝ),
        StrictMonoOn f (Set.Ioo 0 1) → 0 < f a → 0 < f x := by
      intro f hf hfa
      rcases eq_or_lt_of_le hx1 with rfl | hlt
      · exact hfa
      · exact lt_trans hfa (hf ha01 hx01 hlt)
    have hneg_of_right : ∀ (f : ℝ → ℝ),
        StrictMonoOn f (Set.Ioo 0 1) → f b < 0 → f x < 0 := by
      intro f hf hfb
      rcases eq_or_lt_of_le hx2 with heq | hlt
      · rw [heq]; exact hfb
      · exact lt_trans (hf hx01 hb01 hlt) hfb
    -- State comparisons at `x`, by induction on `j ≤ K`,
    -- maintaining agreement of digits before `j`.
    have key : ∀ j ≤ K,
        (∀ t < j, forcedDigit x t = d t) ∧
        (if j < K then
          (d j = 1 → 1 < forcedPath x j) ∧
          (d j = 0 → forcedPath x j < x * X x)
        else x * X x < forcedPath x j ∧ forcedPath x j < 1) := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨fun t ht => absurd ht (Nat.not_lt_zero t), ?_⟩
        rw [if_pos (by omega : 0 < K)]
        constructor
        · intro _
          show 1 < X x
          exact (window_X_bounds hxw).2.2
        · intro hd0
          -- `d 0 = 1`, since `s₀ = X > 1` at `a`.
          exfalso
          have hd0' : d 0 = 1 := by
            apply forcedDigit_eq_one_iff.2
            show 1 ≤ X a
            exact (window_X_bounds haw).2.2.le
          omega
      | succ j ih =>
        intro hjK
        obtain ⟨hdig_x, hstate⟩ := ih (by omega)
        -- Digit at `j` (note `j < K`) agrees with the pattern.
        have hjK' : j < K := by omega
        rw [if_pos hjK'] at hstate
        have hdig_j : forcedDigit x j = d j := by
          rcases Nat.eq_zero_or_pos (d j) with hdj | hdj
          · have hlt : forcedPath x j < x * X x := hstate.2 hdj
            rw [forcedDigit_eq_zero_iff.2
              (lt_trans hlt (window_X_bounds hxw).2.1), hdj]
          · have hdj1 : d j = 1 := by
              have hle := hd_le j
              omega
            have hgt : 1 < forcedPath x j := hstate.1 hdj1
            rw [forcedDigit_eq_one_iff.2 hgt.le, hdj1]
        refine ⟨fun t ht => ?_, ?_⟩
        · rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with h | h
          · exact hdig_x t h
          · rw [h]; exact hdig_j
        · -- State comparison at `j + 1`, from endpoint signs.
          have hdig_x' : ∀ t < j + 1, forcedDigit x t = d t := by
            intro t ht
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 ht) with h | h
            · exact hdig_x t h
            · rw [h]; exact hdig_j
          have hpow_x : 0 < x ^ (j + 1) :=
            pow_pos (window_bounds hxw).1 _
          by_cases hj1K : j + 1 < K
          · rw [if_pos hj1K]
            constructor
            · intro hdj1
              -- `patternSignOne d (j+1) > 0` at `a`, hence at `x`.
              have hsign_a : 0 < patternSignOne d (j + 1) a := by
                rw [patternSignOne_eq haw (fun t ht => hdig_a t (by omega))]
                apply mul_pos (pow_pos (window_bounds haw).1 _)
                have hs : 1 < forcedPath a (j + 1) := by
                  rcases hstrict (j + 1) hj1K with h | h
                  · -- `s < aX < 1` would give digit `0`.
                    exfalso
                    have hd0 : d (j + 1) = 0 := by
                      apply forcedDigit_eq_zero_iff.2
                      exact lt_trans h (window_X_bounds haw).2.1
                    omega
                  · exact h
                linarith
              have hsign_x := hpos_of_left _ (hmono1 (j + 1)) hsign_a
              rw [patternSignOne_eq hxw hdig_x'] at hsign_x
              have := (mul_pos_iff_of_pos_left hpow_x).1 hsign_x
              linarith
            · intro hdj0
              have hsign_b : patternSignDeltaX d (j + 1) b < 0 := by
                rw [patternSignDeltaX_eq hbw
                  (fun t ht => hdig_b t (by omega))]
                apply mul_neg_of_pos_of_neg
                  (pow_pos (window_bounds hbw).1 _)
                have hs : forcedPath b (j + 1) < b * X b := by
                  rcases hstrict' (j + 1) hj1K with h | h
                  · exact h
                  · exfalso
                    have hd1 : d (j + 1) = 1 := by
                      rw [← hdig_b (j + 1) hj1K]
                      exact forcedDigit_eq_one_iff.2 h.le
                    omega
                linarith
              have hsign_x := hneg_of_right _ (hmonoX (j + 1)) hsign_b
              rw [patternSignDeltaX_eq hxw hdig_x'] at hsign_x
              have hneg : forcedPath x (j + 1) - x * X x < 0 := by
                by_contra hc
                push_neg at hc
                exact absurd (mul_nonneg hpow_x.le hc)
                  (not_le.2 hsign_x)
              linarith
          · have hjKeq : j + 1 = K := by omega
            rw [if_neg hj1K, hjKeq]
            rw [hjKeq] at hdig_x'
            constructor
            · have hsign_a : 0 < patternSignDeltaX d K a := by
                rw [patternSignDeltaX_eq haw
                  (fun t ht => hdig_a t ht)]
                apply mul_pos (pow_pos (window_bounds haw).1 _)
                linarith [hK.1]
              have hsign_x := hpos_of_left _ (hmonoX K) hsign_a
              rw [patternSignDeltaX_eq hxw hdig_x'] at hsign_x
              have hpow : 0 < x ^ K := pow_pos (window_bounds hxw).1 _
              have := (mul_pos_iff_of_pos_left hpow).1 hsign_x
              linarith
            · have hsign_b : patternSignOne d K b < 0 := by
                rw [patternSignOne_eq hbw (fun t ht => hdig_b t ht)]
                apply mul_neg_of_pos_of_neg
                  (pow_pos (window_bounds hbw).1 _)
                linarith [hK'.2]
              have hsign_x := hneg_of_right _ (hmono1 K) hsign_b
              rw [patternSignOne_eq hxw hdig_x'] at hsign_x
              have hpow : 0 < x ^ K := pow_pos (window_bounds hxw).1 _
              have hneg : forcedPath x K - 1 < 0 := by
                by_contra hc
                push_neg at hc
                exact absurd (mul_nonneg hpow.le hc)
                  (not_le.2 hsign_x)
              linarith
    obtain ⟨hdig_xK, hstateK⟩ := key K le_rfl
    rw [if_neg (lt_irrefl K)] at hstateK
    refine ⟨hxw, K, ⟨hstateK.1, hstateK.2⟩, fun j hj => ?_⟩
    obtain ⟨-, hstate⟩ := key j hj.le
    rw [if_pos hj] at hstate
    rcases Nat.eq_zero_or_pos (d j) with hdj | hdj
    · exact Or.inl (hstate.2 hdj)
    · have hdj1 : d j = 1 := by
        have hle := hd_le j
        omega
      exact Or.inr (hstate.1 hdj1)
  rcases le_total δ δ' with hle | hle
  · have hsub : Set.Icc δ δ' ⊆ plateauU :=
      fun x hx => hinterval δ δ' hδ hδ' hA hle x hx
    exact isPreconnected_Icc.subset_connectedComponentIn
      (Set.left_mem_Icc.2 hle) hsub (Set.right_mem_Icc.2 hle)
  · have hsub : Set.Icc δ' δ ⊆ plateauU :=
      fun x hx => hinterval δ' δ hδ' hδ hA.symm hle x hx
    have hmem : δ ∈ connectedComponentIn plateauU δ' :=
      isPreconnected_Icc.subset_connectedComponentIn
        (Set.left_mem_Icc.2 hle) hsub (Set.right_mem_Icc.2 hle)
    have heq := connectedComponentIn_eq hmem
    rw [← heq]
    exact mem_connectedComponentIn hδ'

/-- Theorem C(4), distinct components: distinct components of
`U` have distinct `h`.  Equal `h` would give equal return
sets (greedy uniqueness), hence one component. -/
theorem h_ne_of_not_mem_connectedComponentIn_plateauU
    {δ δ' : ℝ} (hδ : δ ∈ plateauU) (hδ' : δ' ∈ plateauU)
    (hcomp : δ' ∉ connectedComponentIn plateauU δ) :
    h δ' ≠ h δ := by
  intro hh
  exact hcomp
    (mem_connectedComponentIn_plateauU_of_returnSet_eq hδ hδ'
      (returnSet_eq_of_returnIndicator_eq
        (returnIndicator_eq_of_h_eq hδ hδ' hh)))

/-- Distinct components of `U` (as sets) have distinct `h`. -/
theorem h_ne_of_connectedComponentIn_ne
    {δ δ' : ℝ} (hδ : δ ∈ plateauU) (hδ' : δ' ∈ plateauU)
    (hcomp : connectedComponentIn plateauU δ'
      ≠ connectedComponentIn plateauU δ) :
    h δ' ≠ h δ := by
  apply h_ne_of_not_mem_connectedComponentIn_plateauU hδ hδ'
  intro hmem
  exact hcomp (connectedComponentIn_eq hmem).symm

/-! ## Plateau identification, conditional on `E` null

The remaining clause of C(4) — non-degenerate plateaus of `h`
are exactly the closures of the components of `U` — uses that
the complement of `U` in the window is null (Theorem C(2),
second part: `E` null; `D` countable is already proved).
That input is taken as the explicit hypothesis
`volume neverStopE = 0` here.  A plateau is formulated as a
level of `h` attained on a non-degenerate interval inside the
window; the claim is that its full level set in the window is
the closure of a component of `U` (intersected with the
window, since `h` is only considered there), and conversely
every component gives such a level. -/

/-- Assuming `E` null, every non-empty open interval inside
the window meets `U` (`U` is dense in the window:
`window_subset_closure_plateauU`). -/
theorem exists_mem_plateauU_Ioo (hE : volume neverStopE = 0)
    {a b : ℝ} (hab : a < b) (hsub : Set.Ioo a b ⊆ window) :
    ∃ x ∈ Set.Ioo a b, x ∈ plateauU := by
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hclosure : (a + b) / 2 ∈ closure plateauU :=
    window_subset_closure_plateauU hE (hsub hmid)
  obtain ⟨x, hxIoo, hxU⟩ := mem_closure_iff.1 hclosure
    (Set.Ioo a b) isOpen_Ioo hmid
  exact ⟨x, hxIoo, hxU⟩

/-- Assuming `E` null, for `δ ∈ U` the level set of `h` at
`h δ` inside the window is exactly the closure of the
component of `U` containing `δ`, intersected with the window.
Inclusion `⊇` is continuity of `h` plus constancy on the
component.  Inclusion `⊆`: a point `x` of the window with
`h x = h δ` is in the closure of the component, because every
neighbourhood of `x` contains points of `U` between `x` and
`δ` (density of `U`), where monotonicity forces `h = h δ`,
hence the same return set (greedy uniqueness), hence the same
component. -/
theorem levelSet_h_eq_closure_connectedComponentIn
    (hE : volume neverStopE = 0) {δ : ℝ} (hδ : δ ∈ plateauU) :
    {x ∈ window | h x = h δ}
      = closure (connectedComponentIn plateauU δ) ∩ window := by
  ext x
  constructor
  · rintro ⟨hxw, hhx⟩
    refine ⟨?_, hxw⟩
    rw [mem_closure_iff]
    intro o hoopen hxo
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (hoopen.mem_nhds hxo)
    have hmem_comp_of_h_eq : ∀ y ∈ plateauU, h y = h δ →
        y ∈ connectedComponentIn plateauU δ := by
      intro y hyU hyh
      exact mem_connectedComponentIn_plateauU_of_returnSet_eq hδ hyU
        (returnSet_eq_of_returnIndicator_eq
          (returnIndicator_eq_of_h_eq hδ hyU hyh))
    rcases lt_trichotomy x δ with hlt | heq | hgt
    · -- Points of `U` in `(x, min δ (x + ε/2))`.
      set bnd : ℝ := min δ (x + ε / 2) with hbnd
      have hxbnd : x < bnd := lt_min hlt (by linarith)
      have hsub : Set.Ioo x bnd ⊆ window := by
        intro y hy
        exact ⟨lt_trans hxw.1 hy.1,
          lt_of_lt_of_le (lt_of_lt_of_le hy.2 (min_le_left δ _))
            hδ.1.2.le⟩
      obtain ⟨y, hyIoo, hyU⟩ := exists_mem_plateauU_Ioo hE hxbnd hsub
      have hyh : h y = h δ := by
        have h1 : h x ≤ h y :=
          monotoneOn_h_window hxw (hsub hyIoo) hyIoo.1.le
        have h2 : h y ≤ h δ :=
          monotoneOn_h_window (hsub hyIoo) hδ.1
            (le_of_lt (lt_of_lt_of_le hyIoo.2 (min_le_left δ _)))
        linarith [hhx]
      refine ⟨y, hball ?_, hmem_comp_of_h_eq y hyU hyh⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [hyIoo.1])]
      have : y < x + ε / 2 := lt_of_lt_of_le hyIoo.2 (min_le_right δ _)
      linarith
    · subst heq
      exact ⟨x, hxo, mem_connectedComponentIn hδ⟩
    · -- Points of `U` in `(max δ (x - ε/2), x)`.
      set bnd : ℝ := max δ (x - ε / 2) with hbnd
      have hbndx : bnd < x := max_lt hgt (by linarith)
      have hsub : Set.Ioo bnd x ⊆ window := by
        intro y hy
        exact ⟨lt_of_le_of_lt hδ.1.1.le
            (lt_of_le_of_lt (le_max_left δ _) hy.1),
          lt_trans hy.2 hxw.2⟩
      obtain ⟨y, hyIoo, hyU⟩ := exists_mem_plateauU_Ioo hE hbndx hsub
      have hyh : h y = h δ := by
        have h1 : h δ ≤ h y :=
          monotoneOn_h_window hδ.1 (hsub hyIoo)
            (le_of_lt (lt_of_le_of_lt (le_max_left δ _) hyIoo.1))
        have h2 : h y ≤ h x :=
          monotoneOn_h_window (hsub hyIoo) hxw hyIoo.2.le
        linarith [hhx]
      refine ⟨y, hball ?_, hmem_comp_of_h_eq y hyU hyh⟩
      rw [Metric.mem_ball, Real.dist_eq,
        abs_of_neg (by linarith [hyIoo.2])]
      have : x - ε / 2 < y :=
        lt_of_le_of_lt (le_max_right δ _) hyIoo.1
      linarith
  · rintro ⟨hxclosure, hxw⟩
    refine ⟨hxw, ?_⟩
    by_contra hne
    -- Continuity at `x` gives a ball where `h ≠ h δ`,
    -- contradicting `x` in the closure of the component,
    -- where `h` is constantly `h δ`.
    have hcont : ContinuousAt h x := by
      have hc := continuousOn_h_window x hxw
      have hnhds : 𝓝[window] x = 𝓝 x :=
        nhdsWithin_eq_nhds.2 (isOpen_Ioo.mem_nhds hxw)
      rwa [ContinuousWithinAt, hnhds] at hc
    set ε : ℝ := |h x - h δ| / 2 with hεdef
    have hε : 0 < ε :=
      div_pos (abs_pos.2 (sub_ne_zero.2 hne)) (by norm_num)
    obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.1 hcont ε hε
    obtain ⟨y, hyball, hycomp⟩ := mem_closure_iff.1 hxclosure
      (Metric.ball x η) Metric.isOpen_ball (Metric.mem_ball_self hη)
    have hyh : h y = h δ := (theoremC1_component hδ y hycomp).2.2
    have hdist : dist (h y) (h x) < ε := hball hyball
    rw [hyh, Real.dist_eq] at hdist
    have habs : |h x - h δ| < |h x - h δ| / 2 := by
      have h1 : |h δ - h x| = |h x - h δ| := abs_sub_comm _ _
      rw [h1] at hdist
      exact hdist
    have hpos : 0 < |h x - h δ| :=
      abs_pos.2 (sub_ne_zero.2 hne)
    linarith

/-- A non-degenerate plateau level of `h`: a value attained
on a non-degenerate interval inside the window. -/
def IsNondegeneratePlateauLevel (v : ℝ) : Prop :=
  ∃ a b, a < b ∧ Set.Icc a b ⊆ window ∧ ∀ x ∈ Set.Icc a b, h x = v

/-- Assuming `E` null, every non-degenerate plateau level of
`h` is `h δ` for some `δ ∈ U`, and its full level set in the
window is the closure of the component of `δ` intersected
with the window. -/
theorem plateauLevel_eq_closure_connectedComponentIn
    (hE : volume neverStopE = 0) {v : ℝ}
    (hv : IsNondegeneratePlateauLevel v) :
    ∃ δ ∈ plateauU, h δ = v ∧
      {x ∈ window | h x = v}
        = closure (connectedComponentIn plateauU δ) ∩ window := by
  obtain ⟨a, b, hab, hsub, hconst⟩ := hv
  have hsubIoo : Set.Ioo a b ⊆ window :=
    fun x hx => hsub ⟨hx.1.le, hx.2.le⟩
  obtain ⟨δ, hδIoo, hδU⟩ := exists_mem_plateauU_Ioo hE hab hsubIoo
  have hδv : h δ = v := hconst δ ⟨hδIoo.1.le, hδIoo.2.le⟩
  refine ⟨δ, hδU, hδv, ?_⟩
  have h := levelSet_h_eq_closure_connectedComponentIn hE hδU
  rw [hδv] at h
  exact h

/-- Conversely, every component of `U` gives a non-degenerate
plateau level: `U` is open, so a small interval around `δ`
lies in `U`, hence in the component, where `h` is constant. -/
theorem isNondegeneratePlateauLevel_h_of_mem_plateauU
    {δ : ℝ} (hδ : δ ∈ plateauU) :
    IsNondegeneratePlateauLevel (h δ) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (isOpen_plateauU.mem_nhds hδ)
  refine ⟨δ - ε / 2, δ + ε / 2, by linarith, ?_, ?_⟩
  · intro x hx
    have hxU : x ∈ plateauU := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    exact plateauU_subset_window hxU
  · intro x hx
    have hsub : Set.Icc (δ - ε / 2) (δ + ε / 2) ⊆ plateauU := by
      intro y hy
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    have hxcomp : x ∈ connectedComponentIn plateauU δ :=
      isPreconnected_Icc.subset_connectedComponentIn
        ⟨by linarith, by linarith⟩ hsub hx
    exact (theoremC1_component hδ x hxcomp).2.2

/-! ## Theorem C(5): `dim` is not absolutely continuous

Mathlib v4.15.0 has no notion of an absolutely continuous
function, so it is defined here in the standard form: for
every `ε > 0` there is `δ > 0` such that the sum of
`|f vᵢ - f uᵢ|` over any finite family of pairwise disjoint
subintervals `[uᵢ, vᵢ] ⊆ [a, b]` of total length `< δ` is
`< ε`.  The statement proved is that `dim` is not absolutely
continuous on any `[a, b] ⊆ window` with `h a < h b`,
conditional on `E` null.  Route: absolute continuity of `dim`
would give that of `h = dim · log (1/δ)` (product with a
Lipschitz factor on `[a, b]`); but `h` is a devil's staircase:
locally constant on `U`, whose complement in the window is
null given `E` null, while `h b - h a > 0`.  The last step
uses the Stieltjes measure of (a clamped extension of) `h`:
it gives mass `h b - h a > 0` to `(a, b]`, mass `0` to
`U ∩ (a, b)` (countable union of component intervals on which
`h` is constant), and mass `0` to the null complement
(absolute continuity, via an open cover decomposed into its
component intervals). -/

/-- Absolute continuity on `[a, b]`, standard `ε`-`δ` form
with finite families of pairwise disjoint subintervals. -/
def AbsolutelyContinuousOn (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (ι : Type) (s : Finset ι) (u v : ι → ℝ),
    (∀ i ∈ s, a ≤ u i ∧ u i ≤ v i ∧ v i ≤ b) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (Set.Ioo (u i) (v i)) (Set.Ioo (u j) (v j))) →
    (∑ i ∈ s, (v i - u i)) < δ →
    (∑ i ∈ s, |f (v i) - f (u i)|) < ε

/-- Absolute continuity only depends on values on `[a, b]`. -/
theorem AbsolutelyContinuousOn.congr {f g : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOn f a b)
    (hfg : ∀ x ∈ Set.Icc a b, f x = g x) :
    AbsolutelyContinuousOn g a b := by
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := hf ε hε
  refine ⟨δ, hδ, fun ι s u v hu hdisj hlen => ?_⟩
  have hsum : (∑ i ∈ s, |g (v i) - g (u i)|)
      = ∑ i ∈ s, |f (v i) - f (u i)| := by
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hu1, huv, hv2⟩ := hu i hi
    rw [← hfg (v i) ⟨le_trans hu1 huv, hv2⟩,
      ← hfg (u i) ⟨hu1, le_trans huv hv2⟩]
  rw [hsum]
  exact hδ' ι s u v hu hdisj hlen

/-- Product of an absolutely continuous function with a
bounded Lipschitz function on `[a, b]` is absolutely
continuous there. -/
theorem AbsolutelyContinuousOn.mul_lipschitz {f g : ℝ → ℝ}
    {a b : ℝ} (hf : AbsolutelyContinuousOn f a b)
    (hfbound : ∃ M, ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (hgbound : ∃ M, ∀ x ∈ Set.Icc a b, |g x| ≤ M)
    (hglip : ∃ L, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      |g y - g x| ≤ L * |y - x|) :
    AbsolutelyContinuousOn (fun x => f x * g x) a b := by
  obtain ⟨Mf, hMf⟩ := hfbound
  obtain ⟨Mg, hMg⟩ := hgbound
  obtain ⟨L, hL⟩ := hglip
  intro ε hε
  obtain ⟨δf, hδf, hδf'⟩ := hf (ε / (2 * (|Mg| + 1))) (by positivity)
  refine ⟨min δf (ε / (2 * ((|Mf| + 1) * (|L| + 1)))),
    lt_min hδf (by positivity), fun ι s u v hu hdisj hlen => ?_⟩
  have hlenf : (∑ i ∈ s, (v i - u i)) < δf :=
    lt_of_lt_of_le hlen (min_le_left _ _)
  have hlen2 : (∑ i ∈ s, (v i - u i))
      < ε / (2 * ((|Mf| + 1) * (|L| + 1))) :=
    lt_of_lt_of_le hlen (min_le_right _ _)
  have hfdiff := hδf' ι s u v hu hdisj hlenf
  have hterm : ∀ i ∈ s,
      |f (v i) * g (v i) - f (u i) * g (u i)|
        ≤ |Mg| * |f (v i) - f (u i)|
          + |Mf| * |L| * (v i - u i) := by
    intro i hi
    obtain ⟨hu1, huv, hv2⟩ := hu i hi
    have huIcc : u i ∈ Set.Icc a b := ⟨hu1, le_trans huv hv2⟩
    have hvIcc : v i ∈ Set.Icc a b := ⟨le_trans hu1 huv, hv2⟩
    have hdecomp : f (v i) * g (v i) - f (u i) * g (u i)
        = (f (v i) - f (u i)) * g (v i)
          + f (u i) * (g (v i) - g (u i)) := by ring
    rw [hdecomp]
    calc |(f (v i) - f (u i)) * g (v i)
          + f (u i) * (g (v i) - g (u i))|
        ≤ |(f (v i) - f (u i)) * g (v i)|
          + |f (u i) * (g (v i) - g (u i))| := abs_add _ _
      _ ≤ |Mg| * |f (v i) - f (u i)|
          + |Mf| * |L| * (v i - u i) := by
          apply add_le_add
          · rw [abs_mul, mul_comm]
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact le_trans (hMg (v i) hvIcc) (le_abs_self Mg)
          · rw [abs_mul]
            have h1 : |f (u i)| ≤ |Mf| :=
              le_trans (hMf (u i) huIcc) (le_abs_self Mf)
            have h2 : |g (v i) - g (u i)| ≤ |L| * (v i - u i) := by
              have h := hL (u i) huIcc (v i) hvIcc
              rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ v i - u i)] at h
              exact le_trans h (by
                apply mul_le_mul_of_nonneg_right (le_abs_self L)
                linarith)
            calc |f (u i)| * |g (v i) - g (u i)|
                ≤ |Mf| * (|L| * (v i - u i)) :=
                  mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
              _ = |Mf| * |L| * (v i - u i) := by ring
  calc (∑ i ∈ s, |f (v i) * g (v i) - f (u i) * g (u i)|)
      ≤ ∑ i ∈ s,
          (|Mg| * |f (v i) - f (u i)| + |Mf| * |L| * (v i - u i)) :=
        Finset.sum_le_sum (fun i hi => hterm i hi)
    _ = |Mg| * (∑ i ∈ s, |f (v i) - f (u i)|)
        + |Mf| * |L| * (∑ i ∈ s, (v i - u i)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum]
    _ < ε := by
        have hMg1 : (0:ℝ) < |Mg| + 1 := by positivity
        have hMfL : (0:ℝ) < (|Mf| + 1) * (|L| + 1) := by positivity
        have hsum_nn : 0 ≤ ∑ i ∈ s, |f (v i) - f (u i)| :=
          Finset.sum_nonneg (fun i _ => abs_nonneg _)
        have hlen_nn : 0 ≤ ∑ i ∈ s, (v i - u i) :=
          Finset.sum_nonneg (fun i hi =>
            sub_nonneg.2 (hu i hi).2.1)
        have hfirst : |Mg| * (∑ i ∈ s, |f (v i) - f (u i)|)
            < ε / 2 := by
          rcases eq_or_lt_of_le (abs_nonneg Mg) with h0 | h0
          · rw [← h0]
            simp [hε]
          · calc |Mg| * (∑ i ∈ s, |f (v i) - f (u i)|)
                < |Mg| * (ε / (2 * (|Mg| + 1))) :=
                  mul_lt_mul_of_pos_left hfdiff h0
              _ < ε / 2 := by
                  rw [← mul_div_assoc,
                    div_lt_iff₀ (by positivity : (0:ℝ) < 2 * (|Mg| + 1))]
                  nlinarith [hε, abs_nonneg Mg]
        have hsecond : |Mf| * |L|
              * (∑ i ∈ s, (v i - u i)) < ε / 2 := by
          rcases eq_or_lt_of_le (mul_nonneg (abs_nonneg Mf)
              (abs_nonneg L)) with h0 | h0
          · rw [← h0]
            simp [hε]
          · calc |Mf| * |L| * (∑ i ∈ s, (v i - u i))
                < |Mf| * |L| * (ε / (2 * ((|Mf| + 1) * (|L| + 1)))) :=
                  mul_lt_mul_of_pos_left hlen2 h0
              _ < ε / 2 := by
                  rw [← mul_div_assoc, div_lt_iff₀ (by positivity :
                    (0:ℝ) < 2 * ((|Mf| + 1) * (|L| + 1)))]
                  have h1 : |Mf| * |L| < (|Mf| + 1) * (|L| + 1) := by
                    nlinarith [abs_nonneg Mf, abs_nonneg L]
                  nlinarith [hε, h1, abs_nonneg Mf, abs_nonneg L]
        linarith [hfirst, hsecond]

/-- `h` is continuous at every point of the window. -/
theorem continuousAt_h_of_mem_window {x : ℝ} (hx : x ∈ window) :
    ContinuousAt h x := by
  have hc := continuousOn_h_window x hx
  have hnhds : 𝓝[window] x = 𝓝 x :=
    nhdsWithin_eq_nhds.2 (isOpen_Ioo.mem_nhds hx)
  rwa [ContinuousWithinAt, hnhds] at hc

/-- If `dim` is absolutely continuous on `[a, b] ⊆ window`,
so is `h = dim · log (1/δ)`. -/
theorem absolutelyContinuousOn_h_of_dim {a b : ℝ}
    (ha : a ∈ window) (hb : b ∈ window)
    (hdim : AbsolutelyContinuousOn dim a b) :
    AbsolutelyContinuousOn h a b := by
  have ha0 : 0 < a := (window_bounds ha).1
  have hIcc_window : Set.Icc a b ⊆ window := by
    intro x hx
    exact ⟨lt_of_lt_of_le ha.1 hx.1, lt_of_le_of_lt hx.2 hb.2⟩
  have hprod : AbsolutelyContinuousOn
      (fun x => dim x * Real.log (1 / x)) a b := by
    apply hdim.mul_lipschitz
    · refine ⟨1, fun x hx => ?_⟩
      have hdim01 := (known_lu_steiner_zou_dimension_formula
        (hIcc_window hx)).2.2.1
      rw [abs_of_pos hdim01.1]
      exact hdim01.2.le
    · refine ⟨Real.log (1 / a), fun x hx => ?_⟩
      have hx0 : 0 < x := lt_of_lt_of_le ha0 hx.1
      have hx1 : x < 1 := (window_bounds (hIcc_window hx)).2.1
      have hlog_pos : 0 < Real.log (1 / x) :=
        (window_bounds (hIcc_window hx)).2.2
      rw [abs_of_pos hlog_pos]
      apply Real.log_le_log (by positivity)
      exact one_div_le_one_div_of_le ha0 hx.1
    · refine ⟨1 / a, fun x hx y hy => ?_⟩
      have hderiv : ∀ t ∈ Set.Icc a b,
          HasDerivWithinAt (fun t => Real.log (1 / t)) (-1 / t)
            (Set.Icc a b) t := by
        intro t ht
        have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
        have h1 := (hasDerivAt_inv ht0.ne').log (inv_ne_zero ht0.ne')
        have h2 : HasDerivAt (fun t => Real.log (1 / t)) (-1 / t) t := by
          convert h1 using 1
          · ext s
            rw [one_div]
          · field_simp
            ring
        exact h2.hasDerivWithinAt
      have hbound : ∀ t ∈ Set.Icc a b, ‖(-1 / t : ℝ)‖ ≤ 1 / a := by
        intro t ht
        have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
        rw [Real.norm_eq_abs, abs_div, abs_neg, abs_one,
          abs_of_pos ht0]
        exact one_div_le_one_div_of_le ha0 ht.1
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        hderiv hbound (convex_Icc a b) hx hy
      rwa [Real.norm_eq_abs, Real.norm_eq_abs] at h
  apply hprod.congr
  intro x hx
  have hxw := hIcc_window hx
  have hlog : 0 < Real.log (1 / x) := (window_bounds hxw).2.2
  rw [(known_lu_steiner_zou_dimension_formula hxw).1]
  field_simp

/-- The clamped extension of `h` from `[a, b]` to `ℝ`,
constant outside `[a, b]`.  It is monotone and continuous,
hence defines a Stieltjes measure. -/
noncomputable def clampedH (a b x : ℝ) : ℝ :=
  h (min (max x a) b)

theorem clampedH_eq_of_mem_Icc {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    clampedH a b x = h x := by
  unfold clampedH
  rw [max_eq_left hx.1, min_eq_left hx.2]

theorem clamp_mem_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    min (max x a) b ∈ Set.Icc a b :=
  ⟨le_min (le_max_right x a) hab, min_le_right _ _⟩

theorem continuous_clampedH {a b : ℝ}
    (ha : a ∈ window) (hb : b ∈ window) (hab : a ≤ b) :
    Continuous (clampedH a b) := by
  have hclamp_cont : Continuous (fun x => min (max x a) b) :=
    (continuous_id.max continuous_const).min continuous_const
  rw [continuous_iff_continuousAt]
  intro x
  have hxw : min (max x a) b ∈ window := by
    have hmem := clamp_mem_Icc hab x
    exact ⟨lt_of_lt_of_le ha.1 hmem.1, lt_of_le_of_lt hmem.2 hb.2⟩
  unfold clampedH
  exact ContinuousAt.comp (f := fun x => min (max x a) b)
    (continuousAt_h_of_mem_window hxw) hclamp_cont.continuousAt

theorem monotone_clampedH {a b : ℝ}
    (ha : a ∈ window) (hb : b ∈ window) (hab : a ≤ b) :
    Monotone (clampedH a b) := by
  intro x y hxy
  unfold clampedH
  apply monotoneOn_h_window
  · have hmem := clamp_mem_Icc hab x
    exact ⟨lt_of_lt_of_le ha.1 hmem.1, lt_of_le_of_lt hmem.2 hb.2⟩
  · have hmem := clamp_mem_Icc hab y
    exact ⟨lt_of_lt_of_le ha.1 hmem.1, lt_of_le_of_lt hmem.2 hb.2⟩
  · exact min_le_min (max_le_max hxy le_rfl) le_rfl

/-- The Stieltjes function of the clamped extension of `h`. -/
noncomputable def stieltjesClampedH {a b : ℝ}
    (ha : a ∈ window) (hb : b ∈ window) (hab : a ≤ b) :
    StieltjesFunction where
  toFun := clampedH a b
  mono' := monotone_clampedH ha hb hab
  right_continuous' := fun _ =>
    (continuous_clampedH ha hb hab).continuousWithinAt

theorem stieltjesClampedH_apply {a b : ℝ}
    (ha : a ∈ window) (hb : b ∈ window) (hab : a ≤ b) (x : ℝ) :
    stieltjesClampedH ha hb hab x = clampedH a b x := rfl

/-- Components of a bounded open subset of `ℝ` are open
intervals: if `O ⊆ (a, b)` is open and `x ∈ O`, then
`connectedComponentIn O x = (sInf C, sSup C)` where
`C = connectedComponentIn O x`. -/
theorem connectedComponentIn_eq_Ioo_sInf_sSup {O : Set ℝ}
    (hO : IsOpen O) {a b : ℝ} (hsub : O ⊆ Set.Ioo a b)
    {x : ℝ} (hx : x ∈ O) :
    connectedComponentIn O x
      = Set.Ioo (sInf (connectedComponentIn O x))
          (sSup (connectedComponentIn O x)) := by
  set C := connectedComponentIn O x with hC
  have hCsub : C ⊆ Set.Ioo a b :=
    fun y hy => hsub (connectedComponentIn_subset O x hy)
  have hCne : C.Nonempty := ⟨x, mem_connectedComponentIn hx⟩
  have hbddBelow : BddBelow C :=
    ⟨a, fun y hy => (hCsub hy).1.le⟩
  have hbddAbove : BddAbove C :=
    ⟨b, fun y hy => (hCsub hy).2.le⟩
  have hCopen : IsOpen C := hO.connectedComponentIn
  ext y
  constructor
  · intro hy
    constructor
    · rcases eq_or_lt_of_le (csInf_le hbddBelow hy) with heq | hlt
      · exfalso
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
          (hCopen.mem_nhds hy)
        have hmem : y - ε / 2 ∈ C := by
          apply hball
          rw [Metric.mem_ball, Real.dist_eq,
            abs_of_neg (by linarith : y - ε / 2 - y < 0)]
          linarith
        have hle := csInf_le hbddBelow hmem
        rw [← heq] at hle
        linarith
      · exact hlt
    · rcases eq_or_lt_of_le (le_csSup hbddAbove hy) with heq | hlt
      · exfalso
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
          (hCopen.mem_nhds hy)
        have hmem : y + ε / 2 ∈ C := by
          apply hball
          rw [Metric.mem_ball, Real.dist_eq,
            abs_of_pos (by linarith : (0:ℝ) < y + ε / 2 - y)]
          linarith
        have hle := le_csSup hbddAbove hmem
        rw [← heq] at hle
        linarith
      · exact hlt
  · intro hy
    obtain ⟨c1, hc1C, hc1y⟩ :=
      exists_lt_of_csInf_lt hCne hy.1
    obtain ⟨c2, hc2C, hyc2⟩ : ∃ c2 ∈ C, y < c2 := by
      by_contra hc
      push_neg at hc
      exact absurd (csSup_le hCne hc) (not_le.2 hy.2)
    exact isPreconnected_connectedComponentIn.Icc_subset hc1C hc2C
      ⟨hc1y.le, hyc2.le⟩

/-- The endpoints `sInf C`, `sSup C` of a component of a
bounded open set `O ⊆ (a, b)` lie in `[a, b]`. -/
theorem sInf_sSup_connectedComponentIn_mem_Icc {O : Set ℝ}
    {a b : ℝ} (hsub : O ⊆ Set.Ioo a b) {x : ℝ} (hx : x ∈ O) :
    sInf (connectedComponentIn O x) ∈ Set.Icc a b ∧
    sSup (connectedComponentIn O x) ∈ Set.Icc a b := by
  set C := connectedComponentIn O x with hC
  have hCsub : C ⊆ Set.Ioo a b :=
    fun y hy => hsub (connectedComponentIn_subset O x hy)
  have hCne : C.Nonempty := ⟨x, mem_connectedComponentIn hx⟩
  have hbddBelow : BddBelow C := ⟨a, fun y hy => (hCsub hy).1.le⟩
  have hbddAbove : BddAbove C := ⟨b, fun y hy => (hCsub hy).2.le⟩
  constructor
  · exact ⟨le_csInf hCne (fun y hy => (hCsub hy).1.le),
      le_trans (csInf_le hbddBelow (mem_connectedComponentIn hx))
        (hCsub (mem_connectedComponentIn hx)).2.le⟩
  · exact ⟨le_trans (hCsub (mem_connectedComponentIn hx)).1.le
        (le_csSup hbddAbove (mem_connectedComponentIn hx)),
      csSup_le hCne (fun y hy => (hCsub hy).2.le)⟩

/-- The Stieltjes measure of clamped `h` gives mass `0` to
each component of `U ∩ (a, b)`, assuming `E` null: the
component is an interval `(α, β)` with `α, β ∈ [a, b]` in the
closure of a component of `U`, where `h` takes the same value
at both endpoints (plateau identification). -/
theorem stieltjes_measure_component_plateauU_inter_Ioo_eq_zero
    (hE : volume neverStopE = 0) {a b : ℝ}
    (ha : a ∈ window) (hb : b ∈ window) (hab : a ≤ b)
    {x : ℝ} (hx : x ∈ plateauU ∩ Set.Ioo a b) :
    (stieltjesClampedH ha hb hab).measure
        (connectedComponentIn (plateauU ∩ Set.Ioo a b) x) = 0 := by
  set O : Set ℝ := plateauU ∩ Set.Ioo a b with hOdef
  set C : Set ℝ := connectedComponentIn O x with hCdef
  have hOopen : IsOpen O := isOpen_plateauU.inter isOpen_Ioo
  have hOsub : O ⊆ Set.Ioo a b := Set.inter_subset_right
  have hCeq : C = Set.Ioo (sInf C) (sSup C) :=
    connectedComponentIn_eq_Ioo_sInf_sSup hOopen hOsub hx
  obtain ⟨hαIcc, hβIcc⟩ :=
    sInf_sSup_connectedComponentIn_mem_Icc hOsub hx
  -- `C` is contained in the component of `U` containing `x`.
  have hCsub_compU : C ⊆ connectedComponentIn plateauU x :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx)
      (fun y hy => (connectedComponentIn_subset O x hy).1)
  have hCne : C.Nonempty := ⟨x, mem_connectedComponentIn hx⟩
  have hbddBelow : BddBelow C :=
    ⟨a, fun y hy => (hOsub (connectedComponentIn_subset O x hy)).1.le⟩
  have hbddAbove : BddAbove C :=
    ⟨b, fun y hy => (hOsub (connectedComponentIn_subset O x hy)).2.le⟩
  have hαclosure : sInf C ∈ closure (connectedComponentIn plateauU x) :=
    closure_mono hCsub_compU (csInf_mem_closure hCne hbddBelow)
  have hβclosure : sSup C ∈ closure (connectedComponentIn plateauU x) :=
    closure_mono hCsub_compU (csSup_mem_closure hCne hbddAbove)
  have hαwindow : sInf C ∈ window :=
    ⟨lt_of_lt_of_le ha.1 hαIcc.1, lt_of_le_of_lt hαIcc.2 hb.2⟩
  have hβwindow : sSup C ∈ window :=
    ⟨lt_of_lt_of_le ha.1 hβIcc.1, lt_of_le_of_lt hβIcc.2 hb.2⟩
  have hlevel := levelSet_h_eq_closure_connectedComponentIn hE hx.1
  have hαh : h (sInf C) = h x := by
    have hmem : sInf C ∈ {y ∈ window | h y = h x} := by
      rw [hlevel]
      exact ⟨hαclosure, hαwindow⟩
    exact hmem.2
  have hβh : h (sSup C) = h x := by
    have hmem : sSup C ∈ {y ∈ window | h y = h x} := by
      rw [hlevel]
      exact ⟨hβclosure, hβwindow⟩
    exact hmem.2
  rw [hCeq, StieltjesFunction.measure_Ioo]
  have hleftLim : Function.leftLim (stieltjesClampedH ha hb hab)
        (sSup C)
      = clampedH a b (sSup C) := by
    apply leftLim_eq_of_tendsto
    · exact (nhdsLT_neBot _).ne
    · exact (continuous_clampedH ha hb hab).continuousAt.tendsto
        |>.mono_left nhdsWithin_le_nhds
  rw [hleftLim, stieltjesClampedH_apply, clampedH_eq_of_mem_Icc hαIcc,
    clampedH_eq_of_mem_Icc hβIcc, hαh, hβh]
  simp

/-- The Stieltjes measure of clamped `h` gives mass `0` to
`U ∩ (a, b)`, assuming `E` null: a countable union of
component intervals, each of mass `0`. -/
theorem stieltjes_measure_plateauU_inter_Ioo_eq_zero
    (hE : volume neverStopE = 0) {a b : ℝ}
    (ha : a ∈ window) (hb : b ∈ window) (hab : a ≤ b) :
    (stieltjesClampedH ha hb hab).measure
        (plateauU ∩ Set.Ioo a b) = 0 := by
  set O : Set ℝ := plateauU ∩ Set.Ioo a b with hOdef
  have hOopen : IsOpen O := isOpen_plateauU.inter isOpen_Ioo
  have hOeq : O = ⋃ x : O, connectedComponentIn O x := by
    ext y
    constructor
    · intro hy
      exact Set.mem_iUnion.2 ⟨⟨y, hy⟩, mem_connectedComponentIn hy⟩
    · intro hy
      obtain ⟨x, hx⟩ := Set.mem_iUnion.1 hy
      exact connectedComponentIn_subset O x hx
  obtain ⟨T, hTcount, hTeq⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : O => connectedComponentIn O x)
    (fun x => hOopen.connectedComponentIn)
  refine measure_mono_null (t := ⋃ x ∈ T, connectedComponentIn O x) ?_ ?_
  · rw [hTeq, ← hOeq]
  · apply le_antisymm _ (zero_le _)
    calc (stieltjesClampedH ha hb hab).measure
          (⋃ x ∈ T, connectedComponentIn O x)
        ≤ ∑' x : T, (stieltjesClampedH ha hb hab).measure
            (connectedComponentIn O x) :=
          measure_biUnion_le _ hTcount _
      _ = 0 := by
          have hzero : ∀ x : T, (stieltjesClampedH ha hb hab).measure
              (connectedComponentIn O x) = 0 :=
            fun x => stieltjes_measure_component_plateauU_inter_Ioo_eq_zero
              hE ha hb hab x.1.2
          simp [hzero]

/-- Absolute continuity controls the Stieltjes measure of an
open set: if `O ⊆ (a, b)` is open of Lebesgue measure
`< δ`, where `δ` is as in the definition of absolute
continuity of `h` on `[a, b]` for a given `ε`, then the
Stieltjes measure of clamped `h` gives `O` mass at most `ε`.
Proof: `O` is the countable disjoint union of its component
intervals `(α, β)` (countable because each contains a
rational, and distinct components are disjoint); the mass of
each is `h β - h α`, and every finite subfamily has total
length `< δ`, so absolute continuity bounds every finite
partial sum by `ε`. -/
theorem stieltjes_measure_open_subset_Ioo_le_of_ac
    {a b : ℝ} (ha : a ∈ window) (hb : b ∈ window) (hab : a ≤ b)
    {ε δ : ℝ} (hδ : 0 < δ)
    (hACδ : ∀ (ι : Type) (s : Finset ι) (u v : ι → ℝ),
      (∀ i ∈ s, a ≤ u i ∧ u i ≤ v i ∧ v i ≤ b) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        Disjoint (Set.Ioo (u i) (v i)) (Set.Ioo (u j) (v j))) →
      (∑ i ∈ s, (v i - u i)) < δ →
      (∑ i ∈ s, |h (v i) - h (u i)|) < ε)
    {O : Set ℝ} (hOopen : IsOpen O) (hOsub : O ⊆ Set.Ioo a b)
    (hOvol : volume O < ENNReal.ofReal δ) :
    (stieltjesClampedH ha hb hab).measure O ≤ ENNReal.ofReal ε := by
  -- The set of components of `O`.
  set S : Set (Set ℝ) :=
    {C | ∃ x ∈ O, C = connectedComponentIn O x} with hSdef
  have hchoice : ∀ C : S, ∃ x ∈ O, C.val = connectedComponentIn O x :=
    fun C => C.2
  choose pt hptO hptC using hchoice
  -- Endpoints of each component interval.
  set α : S → ℝ := fun C => sInf C.val with hαdef
  set β : S → ℝ := fun C => sSup C.val with hβdef
  have hCeq : ∀ C : S, C.val = Set.Ioo (α C) (β C) := by
    intro C
    show C.val = Set.Ioo (sInf C.val) (sSup C.val)
    rw [hptC C]
    exact connectedComponentIn_eq_Ioo_sInf_sSup hOopen hOsub (hptO C)
  have hαIcc : ∀ C : S, α C ∈ Set.Icc a b := by
    intro C
    have h := (sInf_sSup_connectedComponentIn_mem_Icc hOsub (hptO C)).1
    rwa [← hptC C] at h
  have hβIcc : ∀ C : S, β C ∈ Set.Icc a b := by
    intro C
    have h := (sInf_sSup_connectedComponentIn_mem_Icc hOsub (hptO C)).2
    rwa [← hptC C] at h
  have hpt_mem : ∀ C : S, pt C ∈ C.val := by
    intro C
    rw [hptC C]
    exact mem_connectedComponentIn (hptO C)
  have hαβ : ∀ C : S, α C ≤ β C := by
    intro C
    have h := hpt_mem C
    rw [hCeq C] at h
    exact le_trans h.1.le h.2.le
  have hCopen : ∀ C : S, IsOpen C.val := by
    intro C
    rw [hptC C]
    exact hOopen.connectedComponentIn
  have hCsubO : ∀ C : S, C.val ⊆ O := by
    intro C
    rw [hptC C]
    exact connectedComponentIn_subset O _
  -- `S` is countable: choose a rational in each component;
  -- distinct components are disjoint, so this is injective.
  have hexrat : ∀ C : S, ∃ q : ℚ, (q : ℝ) ∈ C.val := by
    intro C
    have hpt := hpt_mem C
    rw [hCeq C] at hpt
    obtain ⟨q, hq⟩ := exists_rat_btwn (lt_trans hpt.1 hpt.2)
    exact ⟨q, by rw [hCeq C]; exact hq⟩
  choose q hq using hexrat
  have hq_inj : Function.Injective q := by
    intro C1 C2 hqq
    apply Subtype.ext
    have hr1 : ((q C1 : ℚ) : ℝ) ∈ C1.val := hq C1
    have hr2 : ((q C1 : ℚ) : ℝ) ∈ C2.val := by
      rw [hqq]; exact hq C2
    rw [hptC C1] at hr1
    rw [hptC C2] at hr2
    rw [hptC C1, hptC C2, connectedComponentIn_eq hr1,
      connectedComponentIn_eq hr2]
  have hScount : S.Countable := hq_inj.countable
  -- `O` is the disjoint union of its components.
  have hOeq : O = ⋃ C ∈ S, C := by
    ext y
    constructor
    · intro hy
      exact Set.mem_biUnion ⟨y, hy, rfl⟩ (mem_connectedComponentIn hy)
    · intro hy
      obtain ⟨C, hCS, hyC⟩ := Set.mem_iUnion₂.1 hy
      obtain ⟨x, hxO, rfl⟩ := hCS
      exact connectedComponentIn_subset O x hyC
  have hdisj : S.PairwiseDisjoint id := by
    intro C1 hC1 C2 hC2 hne
    rw [Function.onFun, Set.disjoint_left]
    intro r hr1 hr2
    obtain ⟨x1, hx1O, rfl⟩ := hC1
    obtain ⟨x2, hx2O, rfl⟩ := hC2
    apply hne
    rw [connectedComponentIn_eq hr1, connectedComponentIn_eq hr2]
  have hμO : (stieltjesClampedH ha hb hab).measure O
      = ∑' C : S, (stieltjesClampedH ha hb hab).measure C.val := by
    rw [hOeq]
    exact measure_biUnion hScount hdisj
      (fun C hC => (hCopen ⟨C, hC⟩).measurableSet)
  -- Mass and volume of each component.
  have hμC : ∀ C : S, (stieltjesClampedH ha hb hab).measure C.val
      = ENNReal.ofReal (h (β C) - h (α C)) := by
    intro C
    rw [hCeq C, StieltjesFunction.measure_Ioo]
    have hleftLim : Function.leftLim (stieltjesClampedH ha hb hab)
          (β C)
        = clampedH a b (β C) := by
      apply leftLim_eq_of_tendsto
      · exact (nhdsLT_neBot _).ne
      · exact (continuous_clampedH ha hb hab).continuousAt.tendsto
          |>.mono_left nhdsWithin_le_nhds
    rw [hleftLim, stieltjesClampedH_apply,
      clampedH_eq_of_mem_Icc (hαIcc C),
      clampedH_eq_of_mem_Icc (hβIcc C)]
  have hvolC : ∀ C : S, volume C.val
      = ENNReal.ofReal (β C - α C) := by
    intro C
    rw [hCeq C, Real.volume_Ioo]
  -- Every finite partial sum is at most `ε`, by absolute
  -- continuity applied to the component intervals.
  have hfinite : ∀ F : Finset S,
      (∑ C ∈ F, (stieltjesClampedH ha hb hab).measure C.val)
        ≤ ENNReal.ofReal ε := by
    intro F
    have hdisjF : Set.PairwiseDisjoint (↑F) (fun C : S => C.val) := by
      intro C1 _ C2 _ hne
      exact hdisj C1.2 C2.2 (fun h => hne (Subtype.ext h))
    have hlen : (∑ C ∈ F, (β C - α C)) < δ := by
      have hvol_union : volume (⋃ C ∈ F, C.val)
          = ENNReal.ofReal (∑ C ∈ F, (β C - α C)) := by
        rw [measure_biUnion_finset hdisjF
          (fun C _ => (hCopen C).measurableSet),
          ENNReal.ofReal_sum_of_nonneg
            (fun C _ => sub_nonneg.2 (hαβ C))]
        apply Finset.sum_congr rfl
        intro C _
        exact hvolC C
      have hle : ENNReal.ofReal (∑ C ∈ F, (β C - α C))
          < ENNReal.ofReal δ := by
        rw [← hvol_union]
        exact lt_of_le_of_lt
          (measure_mono (fun y hy => by
            obtain ⟨C, -, hyC⟩ := Set.mem_iUnion₂.1 hy
            exact hCsubO C hyC)) hOvol
      exact (ENNReal.ofReal_lt_ofReal_iff hδ).1 hle
    have hAC := hACδ S F α β
      (fun C _ => ⟨(hαIcc C).1, hαβ C, (hβIcc C).2⟩)
      (fun C1 hC1F C2 hC2F hne => by
        have h := hdisjF (Finset.mem_coe.2 hC1F)
          (Finset.mem_coe.2 hC2F) hne
        simp only [Function.onFun] at h
        rwa [hCeq C1, hCeq C2] at h)
      hlen
    have hsum_eq : (∑ C ∈ F,
          (stieltjesClampedH ha hb hab).measure C.val)
        = ENNReal.ofReal (∑ C ∈ F, (h (β C) - h (α C))) := by
      rw [ENNReal.ofReal_sum_of_nonneg (s := F)
        (f := fun C => h (β C) - h (α C)) ?_]
      · apply Finset.sum_congr rfl
        intro C _
        exact hμC C
      · intro C _
        have hαw : α C ∈ window :=
          ⟨lt_of_lt_of_le ha.1 (hαIcc C).1,
            lt_of_le_of_lt (hαIcc C).2 hb.2⟩
        have hβw : β C ∈ window :=
          ⟨lt_of_lt_of_le ha.1 (hβIcc C).1,
            lt_of_le_of_lt (hβIcc C).2 hb.2⟩
        have hmono := monotoneOn_h_window hαw hβw (hαβ C)
        show 0 ≤ h (β C) - h (α C)
        linarith
    rw [hsum_eq]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_lt
    calc (∑ C ∈ F, (h (β C) - h (α C)))
        = ∑ C ∈ F, |h (β C) - h (α C)| := by
          apply Finset.sum_congr rfl
          intro C _
          have hαw : α C ∈ window :=
            ⟨lt_of_lt_of_le ha.1 (hαIcc C).1,
              lt_of_le_of_lt (hαIcc C).2 hb.2⟩
          have hβw : β C ∈ window :=
            ⟨lt_of_lt_of_le ha.1 (hβIcc C).1,
              lt_of_le_of_lt (hβIcc C).2 hb.2⟩
          have hmono := monotoneOn_h_window hαw hβw (hαβ C)
          rw [abs_of_nonneg (by linarith)]
      _ < ε := hAC
  rw [hμO, ENNReal.tsum_eq_iSup_sum]
  exact iSup_le hfinite

/-- Theorem C(5), last clause, conditional on `E` null:
`dim` is not absolutely continuous on any `[a, b] ⊆ window`
with `h a < h b`.  Otherwise `h` would be absolutely
continuous there, and its Stieltjes measure would give mass
`h b - h a > 0` to `(a, b]`, but mass `0` to `U ∩ (a, b)`
(locally constant there), to `{b}` (continuity), and to the
null complement `(a, b] \ U` (absolute continuity). -/
theorem not_absolutelyContinuousOn_dim
    (hE : volume neverStopE = 0) {a b : ℝ}
    (ha : a ∈ window) (hb : b ∈ window) (hab : a < b)
    (hhab : h a < h b) :
    ¬ AbsolutelyContinuousOn dim a b := by
  intro hdimAC
  have hAC : AbsolutelyContinuousOn h a b :=
    absolutelyContinuousOn_h_of_dim ha hb hdimAC
  set F : StieltjesFunction := stieltjesClampedH ha hb hab.le with hFdef
  have hμIoc : F.measure (Set.Ioc a b)
      = ENNReal.ofReal (h b - h a) := by
    rw [StieltjesFunction.measure_Ioc, stieltjesClampedH_apply,
      stieltjesClampedH_apply,
      clampedH_eq_of_mem_Icc ⟨hab.le, le_rfl⟩,
      clampedH_eq_of_mem_Icc ⟨le_rfl, hab.le⟩]
  have hμsingleton : F.measure {b} = 0 := by
    rw [StieltjesFunction.measure_singleton]
    have hleftLim : Function.leftLim F b = clampedH a b b := by
      apply leftLim_eq_of_tendsto
      · exact (nhdsLT_neBot _).ne
      · exact (continuous_clampedH ha hb hab.le).continuousAt.tendsto
          |>.mono_left nhdsWithin_le_nhds
    rw [hleftLim, stieltjesClampedH_apply]
    simp
  -- The null complement has Stieltjes mass `0`.
  have hμN : F.measure (Set.Ioc a b \ plateauU) = 0 := by
    have hNvol : volume (Set.Ioc a b \ plateauU) = 0 := by
      apply measure_mono_null _ (volume_window_diff_plateauU_eq_zero hE)
      intro x hx
      exact ⟨⟨lt_trans ha.1 hx.1.1, lt_of_le_of_lt hx.1.2 hb.2⟩, hx.2⟩
    have hbound : ∀ ε > 0,
        F.measure (Set.Ioc a b \ plateauU) ≤ ENNReal.ofReal ε := by
      intro ε hε
      obtain ⟨δ, hδ, hACδ⟩ := hAC ε hε
      obtain ⟨O, hNO, hOopen, hOvol⟩ :=
        Set.exists_isOpen_lt_of_lt (Set.Ioc a b \ plateauU)
          (ENNReal.ofReal δ)
          (by rw [hNvol]; exact ENNReal.ofReal_pos.2 hδ)
      have hsub : Set.Ioc a b \ plateauU
          ⊆ (O ∩ Set.Ioo a b) ∪ {b} := by
        intro x hx
        rcases eq_or_lt_of_le hx.1.2 with heq | hlt
        · exact Or.inr (by rw [← heq]; rfl)
        · exact Or.inl ⟨hNO hx, hx.1.1, hlt⟩
      calc F.measure (Set.Ioc a b \ plateauU)
          ≤ F.measure ((O ∩ Set.Ioo a b) ∪ {b}) :=
            measure_mono hsub
        _ ≤ F.measure (O ∩ Set.Ioo a b) + F.measure {b} :=
            measure_union_le _ _
        _ ≤ ENNReal.ofReal ε := by
            rw [hμsingleton, add_zero]
            exact stieltjes_measure_open_subset_Ioo_le_of_ac
              ha hb hab.le hδ hACδ (hOopen.inter isOpen_Ioo)
              Set.inter_subset_right
              (lt_of_le_of_lt (measure_mono Set.inter_subset_left)
                hOvol)
    -- Hence the mass is `0`.
    by_contra hne
    have hfin : F.measure (Set.Ioc a b \ plateauU) ≠ ⊤ := by
      have h := hbound 1 one_pos
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
    have htoReal_pos : 0 < (F.measure (Set.Ioc a b \ plateauU)).toReal :=
      ENNReal.toReal_pos hne hfin
    have h := hbound
      ((F.measure (Set.Ioc a b \ plateauU)).toReal / 2)
      (by positivity)
    have hlt : ENNReal.ofReal
          ((F.measure (Set.Ioc a b \ plateauU)).toReal / 2)
        < F.measure (Set.Ioc a b \ plateauU) := by
      conv_rhs => rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff htoReal_pos).2
        (half_lt_self htoReal_pos)
    exact absurd (lt_of_le_of_lt h hlt) (lt_irrefl _)
  -- But `(a, b]` is covered by `U ∩ (a, b)`, `{b}`, and the
  -- null complement, all of mass `0`, contradicting
  -- `h b - h a > 0`.
  have hcover : Set.Ioc a b
      ⊆ (plateauU ∩ Set.Ioo a b) ∪ {b} ∪ (Set.Ioc a b \ plateauU) := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with heq | hlt
    · exact Or.inl (Or.inr (by rw [← heq]; rfl))
    · by_cases hxU : x ∈ plateauU
      · exact Or.inl (Or.inl ⟨hxU, hx.1, hlt⟩)
      · exact Or.inr ⟨hx, hxU⟩
  have hμzero : F.measure (Set.Ioc a b) = 0 := by
    apply measure_mono_null hcover
    apply le_antisymm _ (zero_le _)
    calc F.measure ((plateauU ∩ Set.Ioo a b) ∪ {b}
          ∪ (Set.Ioc a b \ plateauU))
        ≤ F.measure (plateauU ∩ Set.Ioo a b) + F.measure {b}
          + F.measure (Set.Ioc a b \ plateauU) :=
          le_trans (measure_union_le _ _)
            (add_le_add_right (measure_union_le _ _) _)
      _ = 0 := by
          rw [stieltjes_measure_plateauU_inter_Ioo_eq_zero
            hE ha hb hab.le, hμsingleton, hμN]
          simp
  rw [hμIoc] at hμzero
  have hpos : 0 < ENNReal.ofReal (h b - h a) :=
    ENNReal.ofReal_pos.2 (by linarith)
  rw [hμzero] at hpos
  exact lt_irrefl 0 hpos

/-- There are points of the window where `h` takes distinct
values, by the end limits `h(1/φ+) = 0` and
`h(2/3-) = log (3/2)`. -/
theorem exists_mem_window_h_lt :
    ∃ a ∈ window, ∃ b ∈ window, a < b ∧ h a < h b := by
  have hinv_lt : 1 / φ < 0.64 := by
    by_contra hc
    push_neg at hc
    have h1 := inv_phi_sq_add
    have h2 := inv_phi_pos
    nlinarith [h1, h2, hc]
  have hlog_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hex_left : ∃ a ∈ window, a < 0.64
      ∧ h a < Real.log (3 / 2) / 2 := by
    have hev : ∀ᶠ x in 𝓝[>] (1 / φ),
        x ∈ window ∧ x < 0.64 ∧ h x < Real.log (3 / 2) / 2 := by
      have h1 : ∀ᶠ x in 𝓝[>] (1 / φ), h x < Real.log (3 / 2) / 2 :=
        tendsto_h_left.eventually (Iio_mem_nhds (by linarith))
      have h2 : ∀ᶠ x in 𝓝[>] (1 / φ), x < 0.64 :=
        eventually_nhdsWithin_of_eventually_nhds
          (Iio_mem_nhds hinv_lt)
      filter_upwards [h1, h2, self_mem_nhdsWithin] with x hx1 hx2 hx3
      exact ⟨⟨hx3, by linarith⟩, hx2, hx1⟩
    obtain ⟨a, ha⟩ := hev.exists
    exact ⟨a, ha.1, ha.2.1, ha.2.2⟩
  have hex_right : ∃ b ∈ window, 0.64 < b
      ∧ Real.log (3 / 2) / 2 < h b := by
    have hev : ∀ᶠ x in 𝓝[<] (2 / 3 : ℝ),
        x ∈ window ∧ 0.64 < x ∧ Real.log (3 / 2) / 2 < h x := by
      have h1 : ∀ᶠ x in 𝓝[<] (2 / 3 : ℝ),
          Real.log (3 / 2) / 2 < h x :=
        tendsto_h_right.eventually (Ioi_mem_nhds (by linarith))
      have h2 : ∀ᶠ x in 𝓝[<] (2 / 3 : ℝ), (0.64 : ℝ) < x :=
        eventually_nhdsWithin_of_eventually_nhds
          (Ioi_mem_nhds (by norm_num))
      filter_upwards [h1, h2, self_mem_nhdsWithin] with x hx1 hx2 hx3
      exact ⟨⟨by linarith [hinv_lt], hx3⟩, hx2, hx1⟩
    obtain ⟨b, hb⟩ := hev.exists
    exact ⟨b, hb.1, hb.2.1, hb.2.2⟩
  obtain ⟨a, haw, ha64, hah⟩ := hex_left
  obtain ⟨b, hbw, hb64, hbh⟩ := hex_right
  exact ⟨a, haw, b, hbw, by linarith, by linarith⟩

/-- Theorem C(5), last clause, window form, conditional on
`E` null: `dim` is not absolutely continuous on the window,
in the sense that it is not absolutely continuous on every
subinterval `[a, b] ⊆ window`. -/
theorem not_absolutelyContinuousOn_dim_window
    (hE : volume neverStopE = 0) :
    ¬ ∀ a ∈ window, ∀ b ∈ window, a ≤ b →
      AbsolutelyContinuousOn dim a b := by
  intro hall
  obtain ⟨a, haw, b, hbw, hab, hhab⟩ := exists_mem_window_h_lt
  exact not_absolutelyContinuousOn_dim hE haw hbw hab hhab
    (hall a haw b hbw hab.le)

/-! ## Theorem C(4) and C(5), bundled

Conditional on `E` null (`volume neverStopE = 0`, Theorem
C(2) second part) where indicated; the lexicographic,
Parry-number, and distinct-components parts of C(4) are
unconditional. -/

/-- Theorem C(4) bundled: for `δ ∈ U`, `σᵏu ≺ u` for all
`k ≥ 1` where `u = 1_{Aδ}`; `u` is the greedy expansion of
`1` in base `e^{h(δ)}`, a simple Parry number; distinct
components of `U` have distinct `h`; and, assuming `E` null,
the level set of `h` at `h δ` in the window is the closure of
the component of `δ` intersected with the window, and every
non-degenerate plateau level arises this way. -/
theorem theoremC4 (hE : volume neverStopE = 0) {δ : ℝ}
    (hδ : δ ∈ plateauU) :
    (∀ k : ℕ, k ≥ 1 → seqLexLt (seqShift (returnIndicator δ) k)
      (returnIndicator δ)) ∧
    IsGreedyExpansionOfOne (Real.exp (h δ)) (returnIndicator δ) ∧
    IsSimpleParryNumber (Real.exp (h δ)) ∧
    (∀ δ' : ℝ, δ' ∈ plateauU →
      δ' ∉ connectedComponentIn plateauU δ → h δ' ≠ h δ) ∧
    {x ∈ window | h x = h δ}
      = closure (connectedComponentIn plateauU δ) ∩ window ∧
    (∀ v : ℝ, IsNondegeneratePlateauLevel v →
      ∃ δ' ∈ plateauU, h δ' = v ∧
        {x ∈ window | h x = v}
          = closure (connectedComponentIn plateauU δ') ∩ window) :=
  ⟨fun _k hk => seqLexLt_shift_returnIndicator hδ hk,
    returnIndicator_isGreedyExpansionOfOne hδ,
    exp_h_isSimpleParryNumber hδ,
    fun _δ' hδ' hcomp =>
      h_ne_of_not_mem_connectedComponentIn_plateauU hδ hδ' hcomp,
    levelSet_h_eq_closure_connectedComponentIn hE hδ,
    fun _v hv => plateauLevel_eq_closure_connectedComponentIn hE hv⟩

/-- Theorem C(5) bundled, conditional on `E` null: `dim` is
strictly increasing on the window, `dim' = h/(δ log²β) > 0`
almost everywhere there (`β = 1/δ`), and `dim` is not
absolutely continuous on the window.  (Strict increase and
the derivative formula are from `GoldenWindow.TheoremBC`.) -/
theorem theoremC5 (hE : volume neverStopE = 0) :
    StrictMonoOn dim window ∧
    (∀ᵐ δ ∂volume, δ ∈ window →
      HasDerivAt dim (h δ / (δ * (Real.log (1 / δ)) ^ 2)) δ ∧
      0 < h δ / (δ * (Real.log (1 / δ)) ^ 2)) ∧
    ¬ ∀ a ∈ window, ∀ b ∈ window, a ≤ b →
      AbsolutelyContinuousOn dim a b :=
  ⟨strictMonoOn_dim_window, ae_hasDerivAt_dim hE,
    not_absolutelyContinuousOn_dim_window hE⟩

/-- Theorem C(4), unconditional form: the hypothesis
`volume neverStopE = 0` is Theorem C(2), second part
(`volume_neverStopE_eq_zero` in `GoldenWindow.TheoremCE`). -/
theorem theoremC4_unconditional {δ : ℝ} (hδ : δ ∈ plateauU) :
    (∀ k : ℕ, k ≥ 1 → seqLexLt (seqShift (returnIndicator δ) k)
      (returnIndicator δ)) ∧
    IsGreedyExpansionOfOne (Real.exp (h δ)) (returnIndicator δ) ∧
    IsSimpleParryNumber (Real.exp (h δ)) ∧
    (∀ δ' : ℝ, δ' ∈ plateauU →
      δ' ∉ connectedComponentIn plateauU δ → h δ' ≠ h δ) ∧
    {x ∈ window | h x = h δ}
      = closure (connectedComponentIn plateauU δ) ∩ window ∧
    (∀ v : ℝ, IsNondegeneratePlateauLevel v →
      ∃ δ' ∈ plateauU, h δ' = v ∧
        {x ∈ window | h x = v}
          = closure (connectedComponentIn plateauU δ') ∩ window) :=
  theoremC4 volume_neverStopE_eq_zero hδ

/-- Theorem C(5), unconditional form: the hypothesis
`volume neverStopE = 0` is Theorem C(2), second part
(`volume_neverStopE_eq_zero` in `GoldenWindow.TheoremCE`). -/
theorem theoremC5_unconditional :
    StrictMonoOn dim window ∧
    (∀ᵐ δ ∂volume, δ ∈ window →
      HasDerivAt dim (h δ / (δ * (Real.log (1 / δ)) ^ 2)) δ ∧
      0 < h δ / (δ * (Real.log (1 / δ)) ^ 2)) ∧
    ¬ ∀ a ∈ window, ∀ b ∈ window, a ≤ b →
      AbsolutelyContinuousOn dim a b :=
  theoremC5 volume_neverStopE_eq_zero

end GoldenWindow
