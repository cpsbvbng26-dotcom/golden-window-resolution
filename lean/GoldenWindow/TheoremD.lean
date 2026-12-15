import GoldenWindow.Basic

/-!
# Theorem D (§4.4): the three-player rotation threshold

Source: Takuya Nemoto, *Resolution of the Golden-Window Conjecture and
Related Results on β-Transformations with a Hole and on the
Trinity-Infinity Series II Game*, §4.4.

The linear dilemma with three players: a cooperator pays `c` and gives
`b` to each co-player, with minmax `0`; `a = b - c`, the deviation
bound is `cinc = (1 - δ)c/δ`, and all-`C` is worth `W* = 2b - c`.
In the rotation, a player's own defection is `j` periods away: in the
defection period the other two cooperate, so the payoff is `2b`; in a
cooperation period one co-player defects and one cooperates, so the
payoff is `b - c`.  `Vj` is the normalised discounted value
`(1 - δ) ∑ₜ δᵗ uₜ` of that payoff stream (`uₜ = 2b` if `t ≡ j`
mod 3, else `b - c`), defined below by the series itself.

The paper states that the rotation is an equilibrium iff
`Σrot := V1 - cinc ≥ 0` and that the `(C,D,C)` branch of the
no-randomization recursion is available iff
`Σseg := (1 - δ)a + δW* - cinc ≥ 0`; those two criteria are taken as
the definitions of `SigmaRot` and `SigmaSeg` here.  What is proved
is the content of Theorem D: with `Q(δ) = bδ + bδ² - c`, for all
`b, c > 0` and `δ ∈ (0, 1)`,

  `Σseg = Q/δ`,  `Σrot = (1 + δ)Q/(δ(1 + δ + δ²))`,
  `V0 - W* = -Q/(1 + δ + δ²)`,

so both thresholds equal `δ3(r) = (√(1 + 4r) - 1)/2`, `r = c/b`,
for every `r`: `Σseg ≥ 0 ↔ δ ≥ δ3(c/b)` and likewise for `Σrot`.
-/

namespace GoldenWindow

namespace TheoremD

/-- `Q(δ) = bδ + bδ² - c` (§4.4). -/
def Q (b c δ : ℝ) : ℝ := b * δ + b * δ ^ 2 - c

/-- The deviation bound `cinc = (1 - δ)c/δ` (§4.4). -/
noncomputable def cinc (c δ : ℝ) : ℝ := (1 - δ) * c / δ

/-- The value of all-`C`, `W* = 2b - c` (§4.4). -/
def Wstar (b c : ℝ) : ℝ := 2 * b - c

/-- The rotation payoff `j` periods before one's own defection, at
time `t`: `2b` in the defection period (`t ≡ j` mod 3, both
co-players cooperate), `b - c` in a cooperation period (one co-player
defects, one cooperates). -/
def payoff (b c : ℝ) (j t : ℕ) : ℝ :=
  if t % 3 = j % 3 then 2 * b else b - c

/-- `Vj`, the value in the rotation of a player whose own defection
is `j` periods away: the normalised discounted value
`(1 - δ) ∑ₜ δᵗ uₜ` of the rotation payoff stream. -/
noncomputable def V (b c δ : ℝ) (j : ℕ) : ℝ :=
  (1 - δ) * ∑' t : ℕ, δ ^ t * payoff b c j t

/-- `Σseg = (1 - δ)a + δW* - cinc` with `a = b - c`: the `(C,D,C)`
branch of the no-randomization recursion is available iff
`Σseg ≥ 0` (§4.4). -/
noncomputable def SigmaSeg (b c δ : ℝ) : ℝ :=
  (1 - δ) * (b - c) + δ * Wstar b c - cinc c δ

/-- `Σrot = V1 - cinc`: the rotation is an equilibrium iff
`Σrot ≥ 0` (§4.4). -/
noncomputable def SigmaRot (b c δ : ℝ) : ℝ :=
  V b c δ 1 - cinc c δ

/-- The threshold `δ3(r) = (√(1 + 4r) - 1)/2` (§4.4). -/
noncomputable def delta3 (r : ℝ) : ℝ := (Real.sqrt (1 + 4 * r) - 1) / 2

/-! ## The rotation values: summability, shift, closed forms -/

theorem summable_payoff_series {b c δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (j : ℕ) :
    Summable (fun t : ℕ => δ ^ t * payoff b c j t) := by
  apply Summable.of_norm_bounded
    (fun t : ℕ => (|2 * b| + |b - c|) * δ ^ t)
  · exact (summable_geometric_of_lt_one hδ0 hδ1).mul_left _
  · intro t
    have hpay : |payoff b c j t| ≤ |2 * b| + |b - c| := by
      unfold payoff
      split
      · exact le_add_of_nonneg_right (abs_nonneg _)
      · exact le_add_of_nonneg_left (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hδ0]
    calc δ ^ t * |payoff b c j t|
        ≤ δ ^ t * (|2 * b| + |b - c|) :=
          mul_le_mul_of_nonneg_left hpay (pow_nonneg hδ0 t)
      _ = (|2 * b| + |b - c|) * δ ^ t := by ring

/-- `Vj` depends only on `j mod 3`. -/
theorem V_mod (b c δ : ℝ) (j : ℕ) : V b c δ j = V b c δ (j % 3) := by
  unfold V payoff
  congr 2
  ext t
  rw [Nat.mod_mod]

/-- One-step shift of the rotation value: peeling off the first
period moves one's own defection one period closer, i.e. from `j`
periods away to `j + 2` periods away in the shifted stream. -/
theorem V_shift {b c δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (j : ℕ) :
    V b c δ j = (1 - δ) * payoff b c j 0 + δ * V b c δ (j + 2) := by
  have hsum := sum_add_tsum_nat_add (f := fun t : ℕ => δ ^ t * payoff b c j t) 1
      (summable_payoff_series (b := b) (c := c) hδ0 hδ1 j)
  simp only [Finset.sum_range_one, pow_zero, one_mul] at hsum
  have htail : (∑' t : ℕ, δ ^ (t + 1) * payoff b c j (t + 1))
      = δ * ∑' t : ℕ, δ ^ t * payoff b c (j + 2) t := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro t
    have hiff : (t + 1) % 3 = j % 3 ↔ t % 3 = (j + 2) % 3 := by omega
    unfold payoff
    rw [pow_succ]
    by_cases h : t % 3 = (j + 2) % 3
    · rw [if_pos h, if_pos (hiff.2 h)]; ring
    · rw [if_neg h, if_neg (fun hh => h (hiff.1 hh))]; ring
  unfold V
  rw [← hsum, htail]
  ring

/-- The three shift equations for `V0, V1, V2`. -/
theorem V_zero_eq {b c δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    V b c δ 0 = (1 - δ) * (2 * b) + δ * V b c δ 2 := by
  have h := V_shift (b := b) (c := c) hδ0 hδ1 0
  simpa [payoff] using h

theorem V_one_eq {b c δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    V b c δ 1 = (1 - δ) * (b - c) + δ * V b c δ 0 := by
  have h := V_shift (b := b) (c := c) hδ0 hδ1 1
  have h3 : V b c δ (1 + 2) = V b c δ 0 := by
    rw [V_mod b c δ (1 + 2)]
  rw [h3] at h
  simpa [payoff] using h

theorem V_two_eq {b c δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    V b c δ 2 = (1 - δ) * (b - c) + δ * V b c δ 1 := by
  have h := V_shift (b := b) (c := c) hδ0 hδ1 2
  have h4 : V b c δ (2 + 2) = V b c δ 1 := by
    rw [V_mod b c δ (2 + 2)]
  rw [h4] at h
  simpa [payoff] using h

/-- Closed form of `V0`: the normalised discounted value of the
stream `2b, b - c, b - c, 2b, …`, i.e.
`(1 - δ)(2b + (b - c)(δ + δ²))/(1 - δ³)` with the factor `1 - δ`
cancelled against `1 - δ³ = (1 - δ)(1 + δ + δ²)`. -/
theorem V_zero_closed {b c δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    V b c δ 0 = (2 * b + (b - c) * (δ + δ ^ 2)) / (1 + δ + δ ^ 2) := by
  have h0 := V_zero_eq (b := b) (c := c) hδ0.le hδ1
  have h1 := V_one_eq (b := b) (c := c) hδ0.le hδ1
  have h2 := V_two_eq (b := b) (c := c) hδ0.le hδ1
  have hD : (0:ℝ) < 1 + δ + δ ^ 2 := by positivity
  have key : (1 - δ) * ((1 + δ + δ ^ 2) * V b c δ 0)
      = (1 - δ) * (2 * b + (b - c) * (δ + δ ^ 2)) := by
    linear_combination h0 + δ * h2 + δ ^ 2 * h1
  have hcancel := mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm hδ1.ne)) key
  rw [eq_div_iff hD.ne']
  linarith [hcancel]

/-- Closed form of `V1`: the normalised discounted value of the
stream `b - c, 2b, b - c, b - c, 2b, …`, i.e.
`(1 - δ)((b - c) + 2bδ + (b - c)δ²)/(1 - δ³)` with the factor
`1 - δ` cancelled against `1 - δ³ = (1 - δ)(1 + δ + δ²)`. -/
theorem V_one_closed {b c δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    V b c δ 1 = ((b - c) + 2 * b * δ + (b - c) * δ ^ 2)
      / (1 + δ + δ ^ 2) := by
  have h0 := V_zero_eq (b := b) (c := c) hδ0.le hδ1
  have h1 := V_one_eq (b := b) (c := c) hδ0.le hδ1
  have h2 := V_two_eq (b := b) (c := c) hδ0.le hδ1
  have hD : (0:ℝ) < 1 + δ + δ ^ 2 := by positivity
  have key : (1 - δ) * ((1 + δ + δ ^ 2) * V b c δ 1)
      = (1 - δ) * ((b - c) + 2 * b * δ + (b - c) * δ ^ 2) := by
    linear_combination h1 + δ * h0 + δ ^ 2 * h2
  have hcancel := mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm hδ1.ne)) key
  rw [eq_div_iff hD.ne']
  linarith [hcancel]

/-! ## The three identities of Theorem D -/

/-- `Σseg = Q/δ` (an algebraic identity, needing only `δ ≠ 0`). -/
theorem sigmaSeg_eq {b c δ : ℝ} (hδ : δ ≠ 0) :
    SigmaSeg b c δ = Q b c δ / δ := by
  unfold SigmaSeg Wstar cinc Q
  field_simp
  ring

/-- `Σrot = (1 + δ)Q/(δ(1 + δ + δ²))`. -/
theorem sigmaRot_eq {b c δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    SigmaRot b c δ
      = (1 + δ) * Q b c δ / (δ * (1 + δ + δ ^ 2)) := by
  have hD : (0:ℝ) < 1 + δ + δ ^ 2 := by positivity
  unfold SigmaRot cinc Q
  rw [V_one_closed hδ0 hδ1]
  field_simp
  ring

/-- `V0 - W* = -Q/(1 + δ + δ²)`. -/
theorem V_zero_sub_Wstar {b c δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    V b c δ 0 - Wstar b c = -Q b c δ / (1 + δ + δ ^ 2) := by
  have hD : (0:ℝ) < 1 + δ + δ ^ 2 := by positivity
  unfold Wstar Q
  rw [V_zero_closed hδ0 hδ1]
  field_simp
  ring

/-! ## Signs and the common threshold `δ3(c/b)` -/

/-- `Σseg ≥ 0 ↔ Q ≥ 0` for `δ > 0`: the sign of `Σseg` is the sign
of `Q`. -/
theorem sigmaSeg_nonneg_iff {b c δ : ℝ} (hδ0 : 0 < δ) :
    0 ≤ SigmaSeg b c δ ↔ 0 ≤ Q b c δ := by
  rw [sigmaSeg_eq hδ0.ne']
  constructor
  · intro h
    have := mul_nonneg h hδ0.le
    rwa [div_mul_cancel₀ _ hδ0.ne'] at this
  · intro h
    exact div_nonneg h hδ0.le

/-- `Σrot ≥ 0 ↔ Q ≥ 0` for `δ ∈ (0, 1)`: the sign of `Σrot` is the
sign of `Q`. -/
theorem sigmaRot_nonneg_iff {b c δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 ≤ SigmaRot b c δ ↔ 0 ≤ Q b c δ := by
  have hD : (0:ℝ) < 1 + δ + δ ^ 2 := by positivity
  rw [sigmaRot_eq hδ0 hδ1]
  constructor
  · intro h
    have hden : (0:ℝ) < δ * (1 + δ + δ ^ 2) := mul_pos hδ0 hD
    have := mul_nonneg h hden.le
    rw [div_mul_cancel₀ _ hden.ne'] at this
    by_contra hQ
    push_neg at hQ
    have : (1 + δ) * Q b c δ < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hQ
    linarith
  · intro h
    apply div_nonneg _ (mul_pos hδ0 hD).le
    exact mul_nonneg (by linarith) h

/-- `δ3(r) ≥ 0` for `r ≥ 0`. -/
theorem delta3_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ delta3 r := by
  unfold delta3
  have h1 : (1:ℝ) ≤ Real.sqrt (1 + 4 * r) := by
    have h := Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1 + 4 * r by linarith)
    rwa [Real.sqrt_one] at h
  linarith

/-- `δ3(r)` is the non-negative root of `x² + x = r` (for `r ≥ 0`):
`δ3(r)² + δ3(r) = r`. -/
theorem delta3_sq_add {r : ℝ} (hr : 0 ≤ r) :
    delta3 r ^ 2 + delta3 r = r := by
  have hs : Real.sqrt (1 + 4 * r) ^ 2 = 1 + 4 * r :=
    Real.sq_sqrt (by linarith)
  unfold delta3
  have heq : ((Real.sqrt (1 + 4 * r) - 1) / 2) ^ 2
        + (Real.sqrt (1 + 4 * r) - 1) / 2
      = (Real.sqrt (1 + 4 * r) ^ 2 - 1) / 4 := by ring
  rw [heq, hs]
  ring

/-- `Q ≥ 0 ↔ δ ≥ δ3(c/b)` for `b, c > 0` and `δ ≥ 0`: the quadratic
`bδ² + bδ - c` factors as `b(δ - δ3(c/b))(δ + δ3(c/b) + 1)`, and
the last factor is positive. -/
theorem Q_nonneg_iff {b c δ : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hδ0 : 0 ≤ δ) :
    0 ≤ Q b c δ ↔ delta3 (c / b) ≤ δ := by
  have hr : (0:ℝ) ≤ c / b := div_nonneg hc.le hb.le
  have hd : 0 ≤ delta3 (c / b) := delta3_nonneg hr
  have hroot : delta3 (c / b) ^ 2 + delta3 (c / b) = c / b :=
    delta3_sq_add hr
  have hbr : b * (c / b) = c := mul_div_cancel₀ c hb.ne'
  have hfactor : Q b c δ
      = b * ((δ - delta3 (c / b)) * (δ + delta3 (c / b) + 1)) := by
    unfold Q
    linear_combination b * hroot + hbr
  rw [hfactor, mul_nonneg_iff_of_pos_left hb,
    mul_nonneg_iff_of_pos_right (show (0:ℝ) < δ + delta3 (c / b) + 1
      by linarith),
    sub_nonneg]

/-- Theorem D (§4.4): for all `b, c > 0` and `δ ∈ (0, 1)`, the
three identities hold, and both thresholds — the rotation
equilibrium threshold `Σrot ≥ 0` and the `(C,D,C)`-branch threshold
`Σseg ≥ 0` — equal `δ3(c/b)`. -/
theorem theoremD {b c δ : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    SigmaSeg b c δ = Q b c δ / δ
      ∧ SigmaRot b c δ
          = (1 + δ) * Q b c δ / (δ * (1 + δ + δ ^ 2))
      ∧ V b c δ 0 - Wstar b c = -Q b c δ / (1 + δ + δ ^ 2)
      ∧ (0 ≤ SigmaSeg b c δ ↔ delta3 (c / b) ≤ δ)
      ∧ (0 ≤ SigmaRot b c δ ↔ delta3 (c / b) ≤ δ) :=
  ⟨sigmaSeg_eq hδ0.ne',
   sigmaRot_eq hδ0 hδ1,
   V_zero_sub_Wstar hδ0 hδ1,
   (sigmaSeg_nonneg_iff hδ0).trans (Q_nonneg_iff hb hc hδ0.le),
   (sigmaRot_nonneg_iff hδ0 hδ1).trans (Q_nonneg_iff hb hc hδ0.le)⟩

end TheoremD

end GoldenWindow
