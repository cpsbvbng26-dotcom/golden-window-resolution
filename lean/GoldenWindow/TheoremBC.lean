import GoldenWindow.Basic

/-!
# Golden-window conjecture: formalisation, stage 8 (part): Theorems B and C

Source: Takuya Nemoto, *Resolution of the Golden-Window Conjecture and
Related Results on β-Transformations with a Hole and on the
Trinity-Infinity Series II Game*, 18 November 2026,
Figshare DOI 10.6084/m9.figshare.35050300.

This file fixes the statements of §4.2 (Theorem B) and §4.3
(Theorem C) and proves the parts that follow from the stage 1–7
material in `GoldenWindow.Basic` without new machinery:

* §4.2: the set `A*`, the constants `M` and `C`, summability and
  positivity of the series for `M`, the identity
  `∑_{n ∈ A*} (2/3)^n = 1`, and the first values of `A*`.
  The limit in Theorem B itself is recorded in a comment only
  (see "Theorem B: statement and what remains" below).
* §4.3: the sets `U`, `E`, `D`; they cover the window, `U` is
  disjoint from `E` and from `D`; `U` is open (Theorem C(1), first
  half); the return set `Aδ` is locally constant on `U`, hence
  constant on each component of `U` (Theorem C(1), second half),
  and finite at every point of `U`; consequently `h` is locally
  constant on `U` with derivative `0` there, and `dim` has
  derivative `h δ / (δ (log (1/δ))^2) > 0` there (the pointwise
  content of Theorem C(3)–(5) on `U`); the already-proved
  continuity, monotonicity and end limits of `h` are restated as
  the remaining part of Theorem C(3), and strict monotonicity of
  `dim` as part of Theorem C(5).
  `D` countable (Theorem C(2), first part) is proved by a
  polynomial-equation argument, and the consequences of `E`
  null (`U` dense of full measure, `h' = 0` a.e., the `dim'`
  formula a.e.) are proved conditionally on that one input.
  `E` null itself, the Parry-number statement Theorem C(4),
  `dim` not absolutely continuous, and Theorem B are recorded
  in comments only, with the order in which they should be
  attacked.

This header and the comments below describe stage 8.  Stage 9
proves what this file leaves open, in other files: Theorem B and
the second expression for `M` in `GoldenWindow.TheoremB`, `E` null
(hence the rest of Theorem C(2) and the a.e. clauses) in
`GoldenWindow.TheoremCE`, and Theorem C(4) and "`dim` is not
absolutely continuous" in `GoldenWindow.TheoremC45`.
-/

open Set MeasureTheory Filter Topology

namespace GoldenWindow

open Classical

/-! ## §4.2: the upper end; `A*`, `M`, `C`

Paper (§4.2): "Let `A* = {n ≥ 1 : d_{n-1} = 1}` for the greedy
digits of `X = 3/2` in base `3/2` at `δ = 2/3`; equivalently
`1 = ∑_{n ∈ A*} (2/3)^n` is the greedy `(3/2)`-expansion of `1`,
and `A* = {1, 3, 9, 12, 15, 17, 27, …}`.
Theorem B. `lim_{δ↑2/3} (1 - dim(δ))/(2/3 - δ) = C := 9/(M log(3/2))`,
where `M := ∑_{n ∈ A*} n (2/3)^n = ∑_{j ≥ 0} (2/3)^j T^j(1)`,
`T(y) = (3/2)y mod 1`.  Numerically `M = 1.9341796243876…` and
`C = 11.4760443557125…`"

At `δ = 2/3` the hole closes: `δX = 1`, so the stopping interval
`[δX, 1)` is empty, the forced path never stops, and the return
set `returnSet (2/3)` is exactly `A*` (proved below as
`AStar_eq_returnSet`). -/

/-- `A* = {n ≥ 1 : d_{n-1} = 1}` at `δ = 2/3` (§4.2), where `dₖ`
is the forced-path digit `digit (2/3) k`. -/
def AStar : Set ℕ := {n | 1 ≤ n ∧ digit (2 / 3) (n - 1) = 1}

/-- `M := ∑_{n ∈ A*} n (2/3)^n` (§4.2).  The paper also writes
`M = ∑_{j ≥ 0} (2/3)^j T^j(1)` with `T(y) = (3/2)y mod 1`, i.e.
`T = betaTransform (3/2)`; that second expression is not proved
equal to this one at this stage (see the comment at the end of
this section); stage 9 proves it as `M_eq_tsum_betaTransform` in
`GoldenWindow.TheoremB`. -/
noncomputable def M : ℝ := ∑' n : AStar, (n : ℕ) * (2 / 3 : ℝ) ^ (n : ℕ)

/-- `C := 9 / (M log (3/2))` (§4.2), the constant in Theorem B. -/
noncomputable def C : ℝ := 9 / (M * Real.log (3 / 2))

/-- At `δ = 2/3`, `X = 3/2` and `δX = 1`: the hole is closed. -/
theorem X_two_thirds : X (2 / 3 : ℝ) = 3 / 2 := by norm_num [X]

theorem two_thirds_mul_X : (2 / 3 : ℝ) * X (2 / 3) = 1 := by
  rw [X_two_thirds]; norm_num

/-- The forced path at `δ = 2/3` never stops: the stopping
interval `[δX, 1) = [1, 1)` is empty. -/
theorem forcedPath_two_thirds_not_mem_Ico (k : ℕ) :
    forcedPath (2 / 3) k ∉ Set.Ico ((2 / 3 : ℝ) * X (2 / 3)) 1 := by
  rw [two_thirds_mul_X]
  simp

/-- `A*` is the return set at `δ = 2/3`: since the path never
stops, the guard in `returnSet` is vacuous and
`k + 1 ∈ returnSet (2/3) ↔ sₖ ≥ 1 = δX ↔ dₖ = 1`. -/
theorem AStar_eq_returnSet : AStar = returnSet (2 / 3) := by
  ext n
  constructor
  · rintro ⟨hn1, hd⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hd
    have hR : 1 ≤ forcedPath (2 / 3) k := by
      by_contra hc
      unfold digit at hd
      rw [if_neg hc] at hd
      norm_num at hd
    refine ⟨k, rfl, ?_, fun j _ => forcedPath_two_thirds_not_mem_Ico j⟩
    rw [two_thirds_mul_X]
    exact hR
  · rintro ⟨k, rfl, hge, -⟩
    rw [two_thirds_mul_X] at hge
    refine ⟨by omega, ?_⟩
    simp only [Nat.add_sub_cancel]
    unfold digit
    rw [if_pos hge]

/-- Every element of `A*` is at least `1`. -/
theorem AStar_pos {n : ℕ} (hn : n ∈ AStar) : 1 ≤ n := hn.1

/-- `1 ∈ A*` (§4.2: `A* = {1, 3, 9, …}`): `s₀ = X = 3/2 ≥ 1`. -/
theorem one_mem_AStar : 1 ∈ AStar := by
  refine ⟨le_refl 1, ?_⟩
  show digit (2 / 3) 0 = 1
  unfold digit
  rw [if_pos]
  show (1 : ℝ) ≤ forcedPath (2 / 3) 0
  show (1 : ℝ) ≤ X (2 / 3)
  rw [X_two_thirds]; norm_num

/-- `2 ∉ A*`: `s₁ = (X - 1)/δ = 3/4 < 1`, so `d₁ = 0`. -/
theorem two_not_mem_AStar : 2 ∉ AStar := by
  rintro ⟨-, hd⟩
  norm_num [digit, forcedPath, X] at hd

/-- `3 ∈ A*` (§4.2): `s₂ = s₁/δ = 9/8 ≥ 1`, so `d₂ = 1`. -/
theorem three_mem_AStar : 3 ∈ AStar := by
  refine ⟨by norm_num, ?_⟩
  norm_num [digit, forcedPath, X]

/-- `9 ∈ A*` (§4.2): the states are
`s₃ = 3/16, s₄ = 9/32, s₅ = 27/64, s₆ = 81/128, s₇ = 243/256 < 1`,
`s₈ = 729/512 ≥ 1`, so `d₈ = 1`. -/
theorem nine_mem_AStar : 9 ∈ AStar := by
  refine ⟨by norm_num, ?_⟩
  norm_num [digit, forcedPath, X]

/-- Along the forced path at `δ = 2/3` every state satisfies
`0 ≤ sₖ ≤ 3/2` (no stopping guard is needed, since the path
never stops): an `R` step lands at `(sₖ - 1)/δ ≤ (1/2)/(2/3)`,
an `L` step at `sₖ/δ < 1/(2/3) = 3/2`.  This is the `δ = 2/3`
analogue of `forcedPath_nonneg_le_X`, whose proof needs
`δ ∈ window`. -/
theorem forcedPath_two_thirds_nonneg_le (k : ℕ) :
    0 ≤ forcedPath (2 / 3) k ∧ forcedPath (2 / 3) k ≤ 3 / 2 := by
  induction k with
  | zero =>
    show 0 ≤ X (2 / 3 : ℝ) ∧ X (2 / 3 : ℝ) ≤ 3 / 2
    rw [X_two_thirds]; norm_num
  | succ k ih =>
    rcases le_or_lt 1 (forcedPath (2 / 3) k) with hR | hL
    · rw [forcedPath_succ_of_ge_one hR]
      constructor <;> linarith [ih.1, ih.2, hR]
    · rw [forcedPath_succ_of_lt_one hL]
      constructor <;> linarith [ih.1, ih.2, hL]

/-- The digit series at `δ = 2/3` sums to `X = 3/2`:
`∑ₖ dₖ (2/3)^k = 3/2`.  Same proof as
`G_delta_eq_of_never_stop`, which needs `δ ∈ window`; here the
remainder `δ^N s_N` is controlled by
`forcedPath_two_thirds_nonneg_le`. -/
theorem tsum_digit_two_thirds :
    (∑' k : ℕ, digit (2 / 3) k * (2 / 3 : ℝ) ^ k) = 3 / 2 := by
  have hdigit : ∀ k, 0 ≤ digit (2 / 3) k ∧ digit (2 / 3) k ≤ 1 := by
    intro k
    unfold digit
    split <;> constructor <;> norm_num
  have hsumm : Summable (fun k => digit (2 / 3) k * (2 / 3 : ℝ) ^ k) := by
    apply Summable.of_norm_bounded (fun k => (2 / 3 : ℝ) ^ k)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hdigit k).1,
      abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    calc digit (2 / 3) k * (2 / 3 : ℝ) ^ k
        ≤ 1 * (2 / 3 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (hdigit k).2
            (pow_nonneg (by norm_num) _)
      _ = (2 / 3 : ℝ) ^ k := one_mul _
  have hpartial : Tendsto
      (fun N => ∑ k ∈ Finset.range N, digit (2 / 3) k * (2 / 3 : ℝ) ^ k)
      atTop (𝓝 (3 / 2)) := by
    have hrem : Tendsto (fun N => (2 / 3 : ℝ) ^ N * forcedPath (2 / 3) N)
        atTop (𝓝 0) := by
      apply squeeze_zero_norm (a := fun N => (3 / 2 : ℝ) * (2 / 3 : ℝ) ^ N)
      · intro N
        have hb := forcedPath_two_thirds_nonneg_le N
        rw [Real.norm_eq_abs, abs_mul, abs_pow,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3),
          abs_of_nonneg hb.1]
        calc (2 / 3 : ℝ) ^ N * forcedPath (2 / 3) N
            ≤ (2 / 3 : ℝ) ^ N * (3 / 2) :=
              mul_le_mul_of_nonneg_left hb.2
                (pow_nonneg (by norm_num) _)
          _ = (3 / 2 : ℝ) * (2 / 3 : ℝ) ^ N := by ring
      · have h := tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)
        have := h.const_mul (3 / 2 : ℝ)
        simpa using this
    have heq : (fun N => ∑ k ∈ Finset.range N,
          digit (2 / 3) k * (2 / 3 : ℝ) ^ k)
        = fun N => 3 / 2 - (2 / 3 : ℝ) ^ N * forcedPath (2 / 3) N := by
      funext N
      have hX := X_eq_sum_digit (δ := (2 / 3 : ℝ)) (by norm_num) N
      rw [X_two_thirds] at hX
      linarith
    rw [heq]
    have hlim : Tendsto
        (fun N => (3 / 2 : ℝ) - (2 / 3 : ℝ) ^ N * forcedPath (2 / 3) N)
        atTop (𝓝 (3 / 2 - 0)) := tendsto_const_nhds.sub hrem
    simpa using hlim
  exact tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat hpartial

/-- `∑_{n ∈ A*} (2/3)^n = 1` (§4.2: the greedy `(3/2)`-expansion
of `1`).  Via `AStar_eq_returnSet` this is `G (2/3) (2/3) = 1`,
the closed-hole case of (F3): `Gδ(δ) = δX` and `δX = 1`. -/
theorem tsum_pow_AStar :
    (∑' n : AStar, (2 / 3 : ℝ) ^ (n : ℕ)) = 1 := by
  have hG : G (2 / 3) (2 / 3) = 1 := by
    rw [G_eq_tsum_indicator (by norm_num) (by norm_num)]
    have hind : (∑' k : ℕ,
          (if k + 1 ∈ returnSet (2 / 3) then (2 / 3 : ℝ) ^ (k + 1)
           else 0))
        = ∑' k : ℕ, digit (2 / 3) k * (2 / 3 : ℝ) ^ (k + 1) := by
      apply tsum_congr
      intro k
      by_cases hR : 1 ≤ forcedPath (2 / 3) k
      · have hmem : k + 1 ∈ returnSet (2 / 3) :=
          ⟨k, rfl, by rw [two_thirds_mul_X]; exact hR,
            fun j _ => forcedPath_two_thirds_not_mem_Ico j⟩
        unfold digit
        rw [if_pos hmem, if_pos hR, one_mul]
      · push_neg at hR
        have hnotmem : k + 1 ∉ returnSet (2 / 3) := by
          rintro ⟨k', hk', hge, -⟩
          have : k' = k := by omega
          subst this
          rw [two_thirds_mul_X] at hge
          exact absurd hge (not_le.2 hR)
        unfold digit
        rw [if_neg hnotmem, if_neg (not_le.2 hR), zero_mul]
    rw [hind]
    have hfactor : (∑' k : ℕ, digit (2 / 3) k * (2 / 3 : ℝ) ^ (k + 1))
        = (2 / 3) * ∑' k : ℕ, digit (2 / 3) k * (2 / 3 : ℝ) ^ k := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      ring
    rw [hfactor, tsum_digit_two_thirds]
    norm_num
  unfold G at hG
  rwa [← AStar_eq_returnSet] at hG

/-- The series defining `M` is summable: it is dominated by
`∑ₙ n (2/3)^n` over all `n`. -/
theorem summable_M_terms :
    Summable (fun n : AStar => (n : ℕ) * (2 / 3 : ℝ) ^ (n : ℕ)) := by
  have hfull : Summable (fun n : ℕ => (n : ℝ) * (2 / 3 : ℝ) ^ n) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 1
      (r := (2 / 3 : ℝ)) (by norm_num)
    simpa using h
  exact hfull.comp_injective Subtype.val_injective

/-- `M > 0`: the term `n = 1` alone contributes `2/3`. -/
theorem M_pos : 0 < M := by
  unfold M
  have h := le_tsum summable_M_terms
    (⟨1, one_mem_AStar⟩ : AStar)
    (fun n _ => by positivity)
  simp only [Nat.cast_one, pow_one, one_mul] at h
  linarith

/-- `M ≥ 14/9`: the terms `n = 1` and `n = 3` contribute
`2/3 + 3·(8/27) = 14/9`.  (The paper's value is
`M = 1.9341796243876…`; no numerical enclosure is proved here.) -/
theorem M_ge : 14 / 9 ≤ M := by
  unfold M
  have h := sum_le_tsum (s := ({⟨1, one_mem_AStar⟩, ⟨3, three_mem_AStar⟩} :
      Finset AStar))
    (fun n _ => by positivity) summable_M_terms
  norm_num at h ⊢
  linarith [h]

/-- `C > 0`, since `M > 0` and `log (3/2) > 0`. -/
theorem C_pos : 0 < C := by
  unfold C
  exact div_pos (by norm_num)
    (mul_pos M_pos (Real.log_pos (by norm_num)))

/-! ### Theorem B: statement and what remains

Theorem B (§4.2) is the statement

  `Tendsto (fun δ => (1 - dim δ) / (2 / 3 - δ)) (𝓝[<] (2 / 3)) (𝓝 C)`

with `M`, `C` as defined above.  It is **not** proved at this
stage.  What is proved above is everything about the constants:
`A*` is the return set at the closed hole, `∑_{n ∈ A*} (2/3)^n = 1`,
and `M`, `C` are well-defined positive numbers with `M ≥ 14/9`.
Still missing, in order:

1. The second expression `M = ∑_{j ≥ 0} (2/3)^j T^j(1)`,
   `T = betaTransform (3/2)`.  Route: `sₖ = (3/2) T^k(1)` along
   the forced path at `δ = 2/3` (induction, using
   `forcedPath_two_thirds_nonneg_le`), then
   `M = ∑_{j ≥ 0} ∑_{n ∈ A*, n > j} (2/3)^n` by counting
   `n = #{j : j < n}` (a double-series interchange), and the tail
   `∑_{n ∈ A*, n > j} (2/3)^n = (2/3)^j T^j(1)` from the digit
   expansion `X_eq_sum_digit`.
2. The asymptotics of `Gδ(z)` as `δ ↑ 2/3` with `z` near `2/3`:
   the paper's `κ = 1 - Gδ(δ)` estimate
   `0 ≤ |H| - κ ≤ δ^{n*} |H|` (`|H| = 1 - δX`), i.e. a sharpening
   of `G_delta_bounds` / `G_delta_eq_of_stop`, together with
   convergence of `Aδ` to `A*` on finite initial segments
   (`eventually_mem_returnSet_succ` at `δ = 2/3` is not available,
   since `2/3 ∉ window`; a boundary version is needed) and a
   dominated-convergence estimate for
   `(Gδ(z) - G_{2/3}(z)) / (2/3 - δ)` giving the derivative
   `M`-term.  Combined with `dim = h / log (1/δ)`,
   `h = -log z*`, `Gδ(z*) = 1` (`zStar_spec`) this yields the
   limit.  This is the main analytic step and should be done
   after the `U`/`E`/`D` material below, which is elementary. -/

/-! ## §4.3: plateaus of the entropy; the sets `U`, `E`, `D`

Paper (§4.3): "Let `U` be the set of `δ` in the window whose
forced path stops at some `k` with `s_k ∈ (δX, 1)`, all earlier
comparisons being strict.  Let `E` be the set where the path
never stops and `D` the set where some `s_j` equals `1` or `δX`."

Reading of the definitions, matching the paper's use in
Theorem C: "all earlier comparisons being strict" means
`s_j < δX` or `s_j > 1` for `j < k` (in particular no earlier
stop and no earlier exact hit of `1` or `δX`); in `D`, `s_j` is
read along the path up to the stop, i.e. there is no stop before
`j` (after a stop the paper defines no further states; the
formal `forcedPath` continues, so the guard is needed to keep
the meaning).  With these readings `U`, `E`, `D` cover the
window and `U` is disjoint from both `E` and `D` (proved below);
`E` and `D` can overlap, via an exact hit `s_j = 1` on a path
that never stops. -/

/-- `U` (§4.3): `δ` in the window whose forced path stops at
some `k` with `s_k ∈ (δX, 1)`, all earlier comparisons strict
(`s_j < δX` or `s_j > 1` for `j < k`). -/
def plateauU : Set ℝ :=
  {δ | δ ∈ window ∧ ∃ k, forcedPath δ k ∈ Set.Ioo (δ * X δ) 1 ∧
    ∀ j < k, forcedPath δ j < δ * X δ ∨ 1 < forcedPath δ j}

/-- `E` (§4.3): `δ` in the window whose forced path never stops. -/
def neverStopE : Set ℝ :=
  {δ | δ ∈ window ∧ ∀ k, forcedPath δ k ∉ Set.Ico (δ * X δ) 1}

/-- `D` (§4.3): `δ` in the window where some state `s_j`, read
along the path up to the stop (no stop before `j`), equals `1`
or `δX`. -/
def exactHitD : Set ℝ :=
  {δ | δ ∈ window ∧ ∃ j, (forcedPath δ j = 1 ∨
      forcedPath δ j = δ * X δ) ∧
    ∀ i < j, forcedPath δ i ∉ Set.Ico (δ * X δ) 1}

theorem plateauU_subset_window : plateauU ⊆ window :=
  fun _ hδ => hδ.1

theorem neverStopE_subset_window : neverStopE ⊆ window :=
  fun _ hδ => hδ.1

theorem exactHitD_subset_window : exactHitD ⊆ window :=
  fun _ hδ => hδ.1

/-- `U` is disjoint from `E`: a point of `U` stops, a point of
`E` never stops. -/
theorem plateauU_disjoint_neverStopE :
    Disjoint plateauU neverStopE := by
  rw [Set.disjoint_left]
  rintro δ ⟨-, k, hk, -⟩ ⟨-, hE⟩
  exact hE k ⟨hk.1.le, hk.2⟩

/-- `U` is disjoint from `D`: at a point of `U` stopping at `k`
with strict earlier comparisons, no state up to the stop equals
`1` or `δX`, and the guard in `exactHitD` excludes later
indices. -/
theorem plateauU_disjoint_exactHitD :
    Disjoint plateauU exactHitD := by
  rw [Set.disjoint_left]
  rintro δ ⟨hδ, k, hk, hstrict⟩ ⟨-, j, hj, hguard⟩
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · rcases hstrict j hjk with h | h <;> rcases hj with h' | h' <;>
      rw [h'] at h
    · linarith [(window_X_bounds hδ).2.1]
    · exact lt_irrefl _ h
    · linarith
    · linarith [(window_X_bounds hδ).2.1]
  · rcases hj with h' | h' <;> rw [h'] at hk
    · exact lt_irrefl 1 hk.2
    · exact lt_irrefl _ hk.1
  · exact hguard k hjk ⟨hk.1.le, hk.2⟩

/-- `U ∪ E ∪ D` covers the window: either the path never stops
(`E`), or it first stops at `k`; then either `s_k = δX` (`D`),
or some earlier state equals `1` (`D`; it cannot equal `δX`,
that would be an earlier stop), or the stop is strict with
strict earlier comparisons (`U`). -/
theorem window_subset_plateauU_union :
    window ⊆ plateauU ∪ neverStopE ∪ exactHitD := by
  intro δ hδ
  by_cases hex : ∃ k, forcedPath δ k ∈ Set.Ico (δ * X δ) 1
  · obtain ⟨hkstop, hkguard⟩ :
        forcedPath δ (Nat.find hex) ∈ Set.Ico (δ * X δ) 1 ∧
        ∀ j < Nat.find hex,
          forcedPath δ j ∉ Set.Ico (δ * X δ) 1 :=
      ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
    by_cases hEq : forcedPath δ (Nat.find hex) = δ * X δ
    · exact Or.inr ⟨hδ, Nat.find hex, Or.inr hEq, hkguard⟩
    · have hkIoo : forcedPath δ (Nat.find hex)
          ∈ Set.Ioo (δ * X δ) 1 :=
        ⟨lt_of_le_of_ne hkstop.1 (fun h => hEq h.symm), hkstop.2⟩
      by_cases hprev : ∃ j < Nat.find hex,
          forcedPath δ j = 1 ∨ forcedPath δ j = δ * X δ
      · obtain ⟨j, hjk, hj⟩ := hprev
        rcases hj with hj1 | hjX
        · exact Or.inr ⟨hδ, j, Or.inl hj1,
            fun i hi => hkguard i (lt_trans hi hjk)⟩
        · exact absurd ⟨hjX.ge, by
            rw [hjX]; exact (window_X_bounds hδ).2.1⟩
            (hkguard j hjk)
      · refine Or.inl (Or.inl ⟨hδ, Nat.find hex, hkIoo, fun j hjk => ?_⟩)
        push_neg at hprev
        obtain ⟨hj1, hjX⟩ := hprev j hjk
        have hjnot := hkguard j hjk
        rcases lt_or_ge (forcedPath δ j) (δ * X δ) with h | h
        · exact Or.inl h
        · right
          have hgt : δ * X δ < forcedPath δ j :=
            lt_of_le_of_ne h (fun h' => hjX h'.symm)
          have hge1 : 1 ≤ forcedPath δ j := by
            by_contra hlt
            push_neg at hlt
            exact hjnot ⟨h, hlt⟩
          exact lt_of_le_of_ne hge1 (Ne.symm hj1)
  · push_neg at hex
    exact Or.inl (Or.inr ⟨hδ, hex⟩)

/-- At a point of `U` the return set `Aδ` is finite (Theorem C(1)
says it is "a fixed finite set on each component of `U`"; the
finiteness is here, the fixedness is
`returnSet_eq_of_mem_connectedComponentIn_plateauU` below):
the path stops at `k`, so there are no return lengths beyond
`k + 1`. -/
theorem returnSet_finite_of_mem_plateauU {δ : ℝ} (hδ : δ ∈ plateauU) :
    (returnSet δ).Finite := by
  obtain ⟨-, k, hk, -⟩ := hδ
  apply Set.Finite.subset (Set.finite_Iic (k + 1))
  intro n hn
  obtain ⟨k', rfl, -, hguard⟩ := hn
  by_contra hgt
  simp only [Set.mem_Iic, not_le] at hgt
  exact hguard k (by omega) ⟨hk.1.le, hk.2⟩

/-- `G` depends only on the return set. -/
theorem G_eq_of_returnSet_eq {δ δ' : ℝ}
    (hA : returnSet δ' = returnSet δ) (z : ℝ) :
    G δ' z = G δ z := by
  unfold G
  rw [hA]

/-- If `Aδ' = Aδ` (both in the window) then `z*(δ') = z*(δ)`:
both are roots in `(0, 1)` of the same `G`, and `G` is strictly
increasing there (`G_sub_ge`: the `n = 1` term alone gives
`w - z ≤ Gδ(w) - Gδ(z)`). -/
theorem zStar_eq_of_returnSet_eq {δ δ' : ℝ} (hδ : δ ∈ window)
    (hδ' : δ' ∈ window) (hA : returnSet δ' = returnSet δ) :
    zStar δ' = zStar δ := by
  obtain ⟨hz, hG⟩ := zStar_spec hδ
  obtain ⟨hz', hG'⟩ := zStar_spec hδ'
  have hGz' : G δ (zStar δ') = 1 := by
    rw [← G_eq_of_returnSet_eq hA]; exact hG'
  rcases lt_trichotomy (zStar δ') (zStar δ) with h | h | h
  · have hsub := G_sub_ge hδ hz'.1.le h.le hz.2
    rw [hG, hGz'] at hsub
    linarith
  · exact h
  · have hsub := G_sub_ge hδ hz.1.le h.le hz'.2
    rw [hG, hGz'] at hsub
    linarith

/-- If `Aδ' = Aδ` (both in the window) then `h δ' = h δ`:
`h = -log z*` and `z*` is determined by `Aδ`.  This is the step
from "`Aδ` fixed" to "`h` constant" in Theorem C(1)/(4). -/
theorem h_eq_of_returnSet_eq {δ δ' : ℝ} (hδ : δ ∈ window)
    (hδ' : δ' ∈ window) (hA : returnSet δ' = returnSet δ) :
    h δ' = h δ := by
  unfold h
  rw [zStar_eq_of_returnSet_eq hδ hδ' hA]

/-! ## Theorem C(1): `U` is open and `Aδ` is fixed on components

The mechanism is preservation of strict comparisons: at
`δ ∈ U` stopping at `k`, every comparison determining the path
up to the stop is strict (`s_j < δX` or `s_j > 1` for `j < k`,
and `δX < s_k < 1`), the forced path at fixed indices is
continuous in the parameter as long as no earlier state equals
`1` (`tendsto_forcedPath_of_ne_one`), and `δ ↦ δX` is continuous
(`tendsto_delta_mul_X_at`).  Hence nearby parameters stop at the
same `k` with the same strict comparisons, lie in `U`, and have
the same return set. -/

/-- Local fixedness at a point of `U`: for `δ ∈ U`,
every `δ'` near `δ` is again in `U` and satisfies
`Aδ' = Aδ`. -/
theorem eventually_mem_plateauU_and_returnSet_eq {δ : ℝ}
    (hδ : δ ∈ plateauU) :
    ∀ᶠ δ' in 𝓝 δ, δ' ∈ plateauU ∧ returnSet δ' = returnSet δ := by
  obtain ⟨hδw, k, hk, hstrict⟩ := hδ
  have hδX1 : δ * X δ < 1 := (window_X_bounds hδw).2.1
  have hne_one : ∀ j < k, forcedPath δ j ≠ 1 := by
    intro j hj
    rcases hstrict j hj with h | h
    · exact ne_of_lt (lt_trans h hδX1)
    · exact ne_of_gt h
  have htend : ∀ j ≤ k, Tendsto (fun δ' => forcedPath δ' j) (𝓝 δ)
      (𝓝 (forcedPath δ j)) :=
    fun j hj => tendsto_forcedPath_of_ne_one hδw
      (fun i hi => hne_one i (lt_of_lt_of_le hi hj))
  have htendX : Tendsto (fun δ' => δ' * X δ') (𝓝 δ)
      (𝓝 (δ * X δ)) := tendsto_delta_mul_X_at hδw
  -- Each earlier comparison keeps its side near `δ`.
  have hside_ev : ∀ j ∈ Finset.range k, ∀ᶠ δ' in 𝓝 δ,
      (forcedPath δ' j < δ' * X δ' ∧ forcedPath δ j < δ * X δ) ∨
      (1 < forcedPath δ' j ∧ 1 < forcedPath δ j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rcases hstrict j hj with h | h
    · have hdiff : Tendsto
          (fun δ' => forcedPath δ' j - δ' * X δ') (𝓝 δ)
          (𝓝 (forcedPath δ j - δ * X δ)) :=
        (htend j hj.le).sub htendX
      filter_upwards [hdiff.eventually
        (Iio_mem_nhds (by linarith : forcedPath δ j - δ * X δ < 0))]
        with δ' hδ'
      exact Or.inl ⟨by linarith, h⟩
    · filter_upwards [(htend j hj.le).eventually (Ioi_mem_nhds h)]
        with δ' hδ'
      exact Or.inr ⟨hδ', h⟩
  -- The stopping comparison `δX < s_k < 1` persists near `δ`.
  have hfinal_ev : ∀ᶠ δ' in 𝓝 δ,
      δ' * X δ' < forcedPath δ' k ∧ forcedPath δ' k < 1 := by
    have hdiff : Tendsto
        (fun δ' => forcedPath δ' k - δ' * X δ') (𝓝 δ)
        (𝓝 (forcedPath δ k - δ * X δ)) :=
      (htend k le_rfl).sub htendX
    filter_upwards [hdiff.eventually
        (Ioi_mem_nhds (by linarith [hk.1] :
          (0 : ℝ) < forcedPath δ k - δ * X δ)),
      (htend k le_rfl).eventually (Iio_mem_nhds hk.2)]
      with δ' h1 h2
    exact ⟨by linarith, h2⟩
  have hwindow_ev : ∀ᶠ δ' in 𝓝 δ, δ' ∈ window :=
    isOpen_Ioo.mem_nhds hδw
  filter_upwards [hwindow_ev, hfinal_ev,
    (eventually_all_finset (Finset.range k)).2 hside_ev]
    with δ' hδ'w hfinal hside
  have hstrict' : ∀ j < k,
      forcedPath δ' j < δ' * X δ' ∨ 1 < forcedPath δ' j := by
    intro j hj
    rcases hside j (Finset.mem_range.2 hj) with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  refine ⟨⟨hδ'w, k, hfinal, hstrict'⟩, ?_⟩
  -- Guards: no stop before `k`, at `δ` or at `δ'`.
  have hguard : ∀ j < k, forcedPath δ j ∉ Set.Ico (δ * X δ) 1 := by
    intro j hj hmem
    rcases hstrict j hj with h | h <;> linarith [hmem.1, hmem.2]
  have hguard' : ∀ j < k, forcedPath δ' j ∉ Set.Ico (δ' * X δ') 1 := by
    intro j hj hmem
    rcases hstrict' j hj with h | h <;> linarith [hmem.1, hmem.2]
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor <;> rintro ⟨m, hm, -, -⟩ <;> omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases lt_trichotomy m k with hmk | rfl | hmk
  · -- `m < k`: membership is decided by the side of `s_m`,
    -- which is the same at `δ'` as at `δ`.
    have hside_m := hside m (Finset.mem_range.2 hmk)
    constructor
    · rintro ⟨m', hm', hge, -⟩
      have : m' = m := by omega
      subst this
      refine ⟨m', rfl, ?_, fun j hj => hguard j (lt_trans hj hmk)⟩
      rcases hside_m with ⟨hlt, -⟩ | ⟨-, hgt⟩
      · linarith
      · linarith
    · rintro ⟨m', hm', hge, -⟩
      have : m' = m := by omega
      subst this
      refine ⟨m', rfl, ?_, fun j hj => hguard' j (lt_trans hj hmk)⟩
      rcases hside_m with ⟨-, hlt⟩ | ⟨hgt, -⟩
      · linarith
      · have := (window_X_bounds hδ'w).2.1
        linarith
  · -- `m = k`: the stopping length is a return length at both.
    constructor <;> intro _
    · exact ⟨m, rfl, hk.1.le, hguard⟩
    · exact ⟨m, rfl, hfinal.1.le, hguard'⟩
  · -- `m > k`: no returns past the stop, at either parameter.
    constructor <;> intro hmem
    · exact absurd hmem (not_mem_returnSet_of_stopped_before hmk
        ⟨hfinal.1.le, hfinal.2⟩)
    · exact absurd hmem (not_mem_returnSet_of_stopped_before hmk
        ⟨hk.1.le, hk.2⟩)

/-- Theorem C(1), first half: `U` is open. -/
theorem isOpen_plateauU : IsOpen plateauU := by
  rw [isOpen_iff_mem_nhds]
  intro δ hδ
  exact (eventually_mem_plateauU_and_returnSet_eq hδ).mono
    (fun _ h => h.1)

/-- The return set `Aδ` is locally constant at every point
of `U`. -/
theorem eventually_returnSet_eq_of_mem_plateauU {δ : ℝ}
    (hδ : δ ∈ plateauU) :
    ∀ᶠ δ' in 𝓝 δ, returnSet δ' = returnSet δ :=
  (eventually_mem_plateauU_and_returnSet_eq hδ).mono
    (fun _ h => h.2)

/-- The entropy `h` is locally constant at every point of `U`:
`Aδ` is locally fixed there and `h` is determined by `Aδ`
(`h_eq_of_returnSet_eq`).  This is the plateau mechanism of
Theorem C(3)–(4). -/
theorem eventually_h_eq_of_mem_plateauU {δ : ℝ} (hδ : δ ∈ plateauU) :
    ∀ᶠ δ' in 𝓝 δ, h δ' = h δ :=
  (eventually_mem_plateauU_and_returnSet_eq hδ).mono
    (fun _ h => h_eq_of_returnSet_eq hδ.1
      (plateauU_subset_window h.1) h.2)

/-- Theorem C(1), second half: `Aδ` is constant on each
component of `U`.  The return set, as a function on the subtype
`U`, is locally constant, hence constant on preconnected sets. -/
theorem returnSet_eq_of_mem_connectedComponentIn_plateauU
    {δ δ' : ℝ} (hδ : δ ∈ plateauU)
    (hδ' : δ' ∈ connectedComponentIn plateauU δ) :
    returnSet δ' = returnSet δ := by
  have hloc : IsLocallyConstant (fun x : plateauU => returnSet (x : ℝ)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    exact (continuous_subtype_val.tendsto x).eventually
      (eventually_returnSet_eq_of_mem_plateauU x.2)
  rw [connectedComponentIn_eq_image hδ] at hδ'
  obtain ⟨y, hy, hyv⟩ := hδ'
  rw [← hyv]
  exact hloc.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    hy mem_connectedComponent

/-- Theorem C(1) bundled: on the component of `U` containing
`δ`, the return set is one fixed finite set, and `h` is
constant there. -/
theorem theoremC1_component {δ : ℝ} (hδ : δ ∈ plateauU) :
    ∀ δ' ∈ connectedComponentIn plateauU δ,
      returnSet δ' = returnSet δ ∧ (returnSet δ').Finite ∧
      h δ' = h δ := by
  intro δ' hδ'
  have hA := returnSet_eq_of_mem_connectedComponentIn_plateauU hδ hδ'
  have hδ'U : δ' ∈ plateauU :=
    connectedComponentIn_subset plateauU δ hδ'
  exact ⟨hA, returnSet_finite_of_mem_plateauU hδ'U,
    h_eq_of_returnSet_eq hδ.1 hδ'U.1 hA⟩

/-- On `U`, `h` has derivative `0` (it is locally constant
there).  Theorem C(3) asserts `h' = 0` almost everywhere; that
would follow from this plus Theorem C(2) (`U` of full measure),
which is not proved here. -/
theorem hasDerivAt_h_of_mem_plateauU {δ : ℝ} (hδ : δ ∈ plateauU) :
    HasDerivAt h 0 δ := by
  have hev : h =ᶠ[𝓝 δ] fun _ => h δ :=
    eventually_h_eq_of_mem_plateauU hδ
  exact (hasDerivAt_const δ (h δ)).congr_of_eventuallyEq hev

/-- On `U`, `dim` has derivative `h δ / (δ (log (1/δ))^2) > 0`:
`dim = h / log (1/δ)` with `h` locally constant, and
`d/dδ [log (1/δ)]⁻¹ = 1 / (δ (log (1/δ))^2)`.  This is the
pointwise content of Theorem C(5) on `U`
(`dim' = h / (δ log²β) > 0`, `β = 1/δ`); the "almost
everywhere" form would follow from Theorem C(2). -/
theorem hasDerivAt_dim_of_mem_plateauU {δ : ℝ} (hδ : δ ∈ plateauU) :
    HasDerivAt dim (h δ / (δ * (Real.log (1 / δ)) ^ 2)) δ ∧
    0 < h δ / (δ * (Real.log (1 / δ)) ^ 2) := by
  obtain ⟨hδ0, -, hlog⟩ := window_bounds hδ.1
  have hlogne : Real.log (1 / δ) ≠ 0 := hlog.ne'
  have hg : HasDerivAt (fun δ' => Real.log (1 / δ')) (-1 / δ) δ := by
    have h1 := (hasDerivAt_inv hδ0.ne').log (inv_ne_zero hδ0.ne')
    convert h1 using 1
    · ext x
      rw [one_div]
    · field_simp
      ring
  have hderiv : HasDerivAt (fun δ' => h δ / Real.log (1 / δ'))
      (h δ / (δ * (Real.log (1 / δ)) ^ 2)) δ := by
    have h2 := (hasDerivAt_const δ (h δ)).div hg hlogne
    convert h2 using 1
    field_simp
  have hev : dim =ᶠ[𝓝 δ] fun δ' => h δ / Real.log (1 / δ') := by
    filter_upwards [eventually_mem_plateauU_and_returnSet_eq hδ]
      with δ' hδ'
    have hδ'w : δ' ∈ window := plateauU_subset_window hδ'.1
    rw [(known_lu_steiner_zou_dimension_formula hδ'w).1,
      h_eq_of_returnSet_eq hδ.1 hδ'w hδ'.2]
  exact ⟨hderiv.congr_of_eventuallyEq hev,
    div_pos (h_pos_of_mem_window hδ.1)
      (mul_pos hδ0 (pow_pos hlog 2))⟩

/-! ## Theorem C(2), first part: `D` is countable

At `δ ∈ D` with exact hit at index `j`, the digit expansion
`X = ∑_{i<j} dᵢ δⁱ + δʲ sⱼ` (`X_eq_sum_digit`) with
`dᵢ ∈ {0, 1}` gives a polynomial equation for `δ`: writing
`P(δ) = ∑_{i∈S} δⁱ` for `S = {i < j : dᵢ = 1}`,
`sⱼ = 1` gives `(P + δʲ)·δ(1-δ) = 2δ - 1` and
`sⱼ = δX` gives `P·δ(1-δ) = (2δ - 1)(1 - δ^{j+1})`.
For each fixed `j` and `S` these are nonzero polynomials
(their value at `0` is `1`), hence have finitely many roots;
`D` is contained in the countable union over `j` and `S`. -/

/-- The polynomial whose roots contain the points of `D` with
exact hit `sⱼ = 1` and digit support `S` (see above). -/
noncomputable def exactHitPolyOne (j : ℕ) (S : Finset ℕ) :
    Polynomial ℝ :=
  ((∑ i ∈ S, Polynomial.X ^ i) + Polynomial.X ^ j)
    * Polynomial.X * (1 - Polynomial.X) - (2 * Polynomial.X - 1)

/-- The polynomial whose roots contain the points of `D` with
exact hit `sⱼ = δX` and digit support `S` (see above). -/
noncomputable def exactHitPolyDeltaX (j : ℕ) (S : Finset ℕ) :
    Polynomial ℝ :=
  (∑ i ∈ S, Polynomial.X ^ i)
    * Polynomial.X * (1 - Polynomial.X)
    - (2 * Polynomial.X - 1) * (1 - Polynomial.X ^ (j + 1))

theorem exactHitPolyOne_ne_zero (j : ℕ) (S : Finset ℕ) :
    exactHitPolyOne j S ≠ 0 := by
  intro hzero
  have h := congrArg (Polynomial.eval 0) hzero
  simp [exactHitPolyOne] at h

theorem exactHitPolyDeltaX_ne_zero (j : ℕ) (S : Finset ℕ) :
    exactHitPolyDeltaX j S ≠ 0 := by
  intro hzero
  have h := congrArg (Polynomial.eval 0) hzero
  simp [exactHitPolyDeltaX] at h

/-- Theorem C(2), first part: `D` is countable. -/
theorem exactHitD_countable : exactHitD.Countable := by
  refine Set.Countable.mono ?_ ?_ (s₁ := exactHitD)
    (s₂ := ⋃ j : ℕ, ⋃ S : Finset ℕ,
      {δ | Polynomial.IsRoot (exactHitPolyOne j S) δ} ∪
      {δ | Polynomial.IsRoot (exactHitPolyDeltaX j S) δ})
  · intro δ hδ
    obtain ⟨hδw, j, hj, -⟩ := hδ
    obtain ⟨hδ0, hδ1, -⟩ := window_bounds hδw
    -- Digit support `S = {i < j : dᵢ = 1}`.
    set S : Finset ℕ :=
      (Finset.range j).filter (fun i => digit δ i = 1) with hS
    have hdigit01 : ∀ i, digit δ i = 0 ∨ digit δ i = 1 := by
      intro i
      unfold digit
      split_ifs with hi
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hP : (∑ i ∈ S, δ ^ i)
        = ∑ i ∈ Finset.range j, digit δ i * δ ^ i := by
      rw [hS, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : digit δ i = 1
      · rw [if_pos hi, hi, one_mul]
      · have hi0 : digit δ i = 0 := (hdigit01 i).resolve_right hi
        rw [if_neg hi, hi0, zero_mul]
    have hsum := X_eq_sum_digit (δ := δ) hδ0.ne' j
    rw [← hP] at hsum
    have hXdef : X δ = (2 * δ - 1) / (δ * (1 - δ)) := rfl
    have hden : δ * (1 - δ) ≠ 0 :=
      mul_ne_zero hδ0.ne' (sub_ne_zero.2 (Ne.symm hδ1.ne))
    refine Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨S, ?_⟩⟩
    rcases hj with hj1 | hjX
    · -- Exact hit `sⱼ = 1`.
      left
      have hXeq : X δ = (∑ i ∈ S, δ ^ i) + δ ^ j := by
        rw [hsum, hj1, mul_one]
      rw [hXdef] at hXeq
      rw [div_eq_iff hden] at hXeq
      show Polynomial.eval δ (exactHitPolyOne j S) = 0
      simp only [exactHitPolyOne, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_finset_sum, Polynomial.eval_ofNat]
      linear_combination -hXeq
    · -- Exact hit `sⱼ = δX`.
      right
      have hXeq : X δ = (∑ i ∈ S, δ ^ i) + δ ^ (j + 1) * X δ := by
        conv_lhs => rw [hsum, hjX]
        rw [pow_succ]
        ring
      rw [hXdef] at hXeq
      have heq : (2 * δ - 1)
          = (∑ i ∈ S, δ ^ i) * (δ * (1 - δ))
            + δ ^ (j + 1) * (2 * δ - 1) := by
        field_simp at hXeq
        linear_combination hXeq
      show Polynomial.eval δ (exactHitPolyDeltaX j S) = 0
      simp only [exactHitPolyDeltaX, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_finset_sum, Polynomial.eval_ofNat]
      linear_combination -heq
  · exact Set.countable_iUnion (fun j =>
      Set.countable_iUnion (fun S =>
        ((Polynomial.finite_setOf_isRoot
          (exactHitPolyOne_ne_zero j S)).countable).union
        ((Polynomial.finite_setOf_isRoot
          (exactHitPolyDeltaX_ne_zero j S)).countable)))

/-! ## Theorem C(2)–(5): what follows from `E` null, and restatements

The one missing measure-theoretic input is `E` Lebesgue-null
(Theorem C(2), second part).  Everything in Theorem C that
follows from it together with the results above is proved here
conditionally, so that the remaining work is exactly that one
input (plus Theorem C(4) and the absolute-continuity clause of
C(5); see the final comment). -/

/-- If `E` is null then `U` has full measure in the window:
`window \ U ⊆ E ∪ D`, `D` is countable
(`exactHitD_countable`), and `U ∪ E ∪ D` covers the window. -/
theorem volume_window_diff_plateauU_eq_zero
    (hE : volume neverStopE = 0) :
    volume (window \ plateauU) = 0 := by
  apply measure_mono_null _ (measure_union_null hE
    (exactHitD_countable.measure_zero volume))
  intro δ hδ
  obtain ⟨hδw, hδU⟩ := hδ
  rcases window_subset_plateauU_union hδw with (h | h) | h
  · exact absurd h hδU
  · exact Or.inl h
  · exact Or.inr h

/-- If `E` is null then `U` is dense in the window
(Theorem C(2): "`U` is open, dense and of full measure";
openness is `isOpen_plateauU`): a point of the window outside
`closure U` would have a neighbourhood interval inside
`window \ U`, of positive measure. -/
theorem window_subset_closure_plateauU
    (hE : volume neverStopE = 0) :
    window ⊆ closure plateauU := by
  intro δ hδw
  by_contra hnot
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (isClosed_closure.isOpen_compl.mem_nhds hnot)
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.mem_nhds_iff.1
    (isOpen_Ioo.mem_nhds hδw)
  set ε' : ℝ := min ε ε₂ with hε'
  have hε'pos : 0 < ε' := lt_min hε hε₂
  have hsub : Set.Ioo (δ - ε') (δ + ε') ⊆ window \ plateauU := by
    intro x hx
    have hdist : dist x δ < ε' := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    refine ⟨hball₂ (lt_of_lt_of_le hdist (min_le_right ε ε₂)), ?_⟩
    intro hxU
    exact hball (lt_of_lt_of_le hdist (min_le_left ε ε₂))
      (subset_closure hxU)
  have hle := measure_mono (μ := volume) hsub
  rw [volume_window_diff_plateauU_eq_zero hE] at hle
  rw [Real.volume_Ioo] at hle
  have hpos : (0 : ENNReal) < ENNReal.ofReal (δ + ε' - (δ - ε')) := by
    rw [ENNReal.ofReal_pos]
    linarith
  exact absurd (le_antisymm hle (zero_le _)) (ne_of_gt hpos)

/-- If `E` is null then `h' = 0` almost everywhere on the
window (Theorem C(3), last clause): almost every point of the
window lies in `U`, where `h` is locally constant. -/
theorem ae_hasDerivAt_h_eq_zero (hE : volume neverStopE = 0) :
    ∀ᵐ δ ∂volume, δ ∈ window → HasDerivAt h 0 δ := by
  rw [ae_iff]
  apply measure_mono_null _
    (volume_window_diff_plateauU_eq_zero hE)
  intro δ hδ
  simp only [Set.mem_setOf_eq, Classical.not_imp] at hδ
  exact ⟨hδ.1, fun hU => hδ.2 (hasDerivAt_h_of_mem_plateauU hU)⟩

/-- If `E` is null then
`dim' = h / (δ log²(1/δ)) > 0` almost everywhere on the window
(Theorem C(5), derivative clause, with `β = 1/δ`). -/
theorem ae_hasDerivAt_dim (hE : volume neverStopE = 0) :
    ∀ᵐ δ ∂volume, δ ∈ window →
      HasDerivAt dim (h δ / (δ * (Real.log (1 / δ)) ^ 2)) δ ∧
      0 < h δ / (δ * (Real.log (1 / δ)) ^ 2) := by
  rw [ae_iff]
  apply measure_mono_null _
    (volume_window_diff_plateauU_eq_zero hE)
  intro δ hδ
  simp only [Set.mem_setOf_eq, Classical.not_imp] at hδ
  exact ⟨hδ.1, fun hU => hδ.2 (hasDerivAt_dim_of_mem_plateauU hU)⟩

/-- Theorem C(3), the parts already proved in stages 1–7,
restated: `h` is continuous and non-decreasing on the window,
`h(1/φ+) = 0` and `h(2/3-) = log (3/2)` (one-sided limits).
The remaining clause, `h' = 0` a.e. ("devil's staircase"), is
`ae_hasDerivAt_h_eq_zero`, conditional on `E` null. -/
theorem theoremC3_proved_part :
    ContinuousOn h window ∧ MonotoneOn h window ∧
    Tendsto h (𝓝[>] (1 / φ)) (𝓝 0) ∧
    Tendsto h (𝓝[<] (2 / 3 : ℝ)) (𝓝 (Real.log (3 / 2))) :=
  ⟨continuousOn_h_window, monotoneOn_h_window,
    tendsto_h_left, tendsto_h_right⟩

/-- Theorem C(5), the parts already proved, restated:
`dim = h / log β` with `β = 1/δ` on the window (dimension
formula), and `dim` is strictly increasing there.  The
derivative clause on `U` is `hasDerivAt_dim_of_mem_plateauU`
(a.e. form: `ae_hasDerivAt_dim`, conditional on `E` null);
"not absolutely continuous" is not proved in this file; stage 9
proves it in `GoldenWindow.TheoremC45` (`theoremC5_unconditional`). -/
theorem theoremC5_proved_part :
    (∀ δ ∈ window, dim δ = h δ / Real.log (1 / δ)) ∧
    StrictMonoOn dim window :=
  ⟨fun _ hδ => (known_lu_steiner_zou_dimension_formula hδ).1,
    strictMonoOn_dim_window⟩

/-! ## What remains, and in which order

Proved in this file: the definitions `A*`, `M`, `C`, `U`, `E`,
`D`; `A* = returnSet (2/3)`, `1, 3, 9 ∈ A*`, `2 ∉ A*`,
`∑_{n ∈ A*} (2/3)^n = 1`; summability of the `M` series,
`M ≥ 14/9 > 0`, `C > 0`; `U ∪ E ∪ D` covers the window, `U`
disjoint from `E` and `D`; Theorem C(1) in full (`U` open,
`Aδ` a fixed finite set on each component of `U`, `h` constant
there); `h' = 0` and `dim' = h/(δ log²(1/δ)) > 0` at every
point of `U`; `D` countable (Theorem C(2), first part); and,
conditional on `E` null, `U` dense of full measure in the
window, `h' = 0` a.e. and the `dim'` formula a.e.  Theorem C(3)
apart from `h' = 0` a.e., and strict monotonicity of `dim` in
C(5), are restated from stages 1–7.

Not proved, in the order they should be attacked:

1. `E` is Lebesgue-null (Theorem C(2), second part).  This is
   the single input that completes C(2) and, via the
   conditional results above, the a.e. clauses of C(3) and C(5).
   Expected route: for each `k`, the set of `δ` whose path has
   not stopped by step `k` is a finite union of intervals on
   which the branch pattern is fixed; on each, `s_k(δ)` is an
   explicit rational function with derivative bounded below
   (expansion), so the subset also avoiding the hole at step
   `k + 1` has measure contracted by a factor `< 1` uniformly
   on compact subintervals of the window; then exhaust the
   window by compacts.  Needs: branch-pattern intervals and a
   derivative lower bound for `δ ↦ forcedPath δ k` on them
   (compare `tendsto_forcedPath_of_ne_one`), plus a
   Borel–Cantelli / geometric-decay measure estimate.  This is
   the main remaining analytic step of Theorem C.
2. Theorem C(4): for `δ ∈ U`, `u = 1_{Aδ}` satisfies
   `σᵏu ≺ u` for all `k ≥ 1`, `u` is the greedy expansion of
   `1` in base `e^{h(δ)}` (simple Parry number), distinct
   components have distinct `h`, and the non-degenerate
   plateaus of `h` are exactly the closures of the components
   of `U`.  None of the Parry-number / lexicographic machinery
   exists in the project yet; `u`, the shift `σ` and `≺` would
   have to be defined first.  The plateau identification should
   follow from C(1) (proved), continuity and monotonicity of
   `h`, and density of `U` (item 1); "distinct components have
   distinct `h`" additionally needs strict increase of `h`
   across components, i.e. that `h` cannot take the same value
   on two components separated by a point of `E ∪ D`.
3. `dim` is not absolutely continuous (Theorem C(5), last
   clause).  Route once item 1 is done: `dim' = h/(δ log²β)`
   a.e. and `h` is a devil's staircase, so the a.e. derivative
   of `dim` integrates to less than the total increase
   `dim(2/3-) - dim(1/φ+) = 1`; or directly, `dim` maps the
   null set `E ∪ D` onto a set of positive measure.  Needs
   absolute-continuity / fundamental-theorem machinery for
   monotone functions, which Mathlib has only in part.
4. Theorem B (see the comment after `C_pos` for the two steps:
   the second expression for `M`, then the asymptotics of
   `Gδ` as `δ ↑ 2/3`).  Independent of items 1–3; the
   `M = ∑ (2/3)^j T^j(1)` identity is elementary and can be
   done first. -/

end GoldenWindow
