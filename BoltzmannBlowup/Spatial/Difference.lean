module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Spatial differences along the parallel lines in §2

The implications from the derivative expansion following `eq:profile` to `eq:difference` are
`third_endpoint` and `fifth_endpoint`. For fixed velocity and scale, `A`
and `B` include the full positive prefactor in that expansion. The centre
has derivative near `-A`, each other line near `-B`, with absolute error
at most `ε`. A positive gap survives when the error is sufficiently small.
We use the mean value theorem in place of time integration.

`endpoint_norm_tendsto` records the last power comparison. The analytic
derivative estimates and upper bounds on spatial differences are inputs.

§2.8, `eq:difference` (2.10).
-/

@[expose] public section

namespace BoltzmannBlowup

open Set Filter Topology

/-- Forward difference of order three on samples indexed by the offset. -/
noncomputable def thirdDiff (u : ℕ → ℝ) : ℝ :=
  u 3 - 3 * u 2 + 3 * u 1 - u 0

/-- Forward difference of order five on samples indexed by the offset. -/
noncomputable def fifthDiff (u : ℕ → ℝ) : ℝ :=
  u 5 - 5 * u 4 + 10 * u 3 - 10 * u 2 + 5 * u 1 - u 0

/-- The error in the third difference is at most eight times the input
error in the direction needed for the lower bound. -/
theorem third_gap {u : ℕ → ℝ} {A B ε : ℝ}
    (hc : |u 0 + A| ≤ ε) (ho : ∀ j : ℕ, 0 < j → j ≤ 3 → |u j + B| ≤ ε) :
    A - B - 8 * ε ≤ thirdDiff u := by
  unfold thirdDiff
  linarith only [(abs_le.mp hc).2, (abs_le.mp (ho 1 (by decide) (by decide))).1,
    (abs_le.mp (ho 2 (by decide) (by decide))).2, (abs_le.mp (ho 3 (by decide) (by decide))).1]

/-- The corresponding loss in the fifth difference is at most 32 times
the uniform error. -/
theorem fifth_gap {u : ℕ → ℝ} {A B ε : ℝ}
    (hc : |u 0 + A| ≤ ε) (ho : ∀ j : ℕ, 0 < j → j ≤ 5 → |u j + B| ≤ ε) :
    A - B - 32 * ε ≤ fifthDiff u := by
  unfold fifthDiff
  linarith only [(abs_le.mp hc).2, (abs_le.mp (ho 1 (by decide) (by decide))).1,
    (abs_le.mp (ho 2 (by decide) (by decide))).2, (abs_le.mp (ho 3 (by decide) (by decide))).1,
    (abs_le.mp (ho 4 (by decide) (by decide))).2, (abs_le.mp (ho 5 (by decide) (by decide))).1]

/-- A signed lower derivative bound forces at least one large endpoint. -/
theorem endpoint_of_deriv_lower {a b L : ℝ} {F G : ℝ → ℝ} (hab : a < b)
    (hd : ∀ s ∈ Icc a b, HasDerivAt F (G s) s)
    (hl : ∀ s ∈ Ioo a b, L ≤ G s) :
    L * (b - a) / 2 ≤ max |F a| |F b| := by
  have hcont : ContinuousOn F (Icc a b) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope F G hab hcont
    (fun x hx => hd x ⟨hx.1.le, hx.2.le⟩)
  have h := hl s hs
  rw [he] at h
  have h₁ : -F a ≤ max |F a| |F b| := (neg_le_abs _).trans (le_max_left _ _)
  have h₂ : F b ≤ max |F a| |F b| := (le_abs_self _).trans (le_max_right _ _)
  linarith only [h₁, h₂, (le_div_iff₀ (sub_pos.mpr hab)).mp h]

/-- Constant kernel, §2 `eq:difference`. The samples are the values along the four
parallel characteristics, and `g j` is the derivative on line `j`. -/
theorem third_endpoint {a b A B ε : ℝ} {f g : ℕ → ℝ → ℝ} (hab : a < b)
    (hd : ∀ j ≤ 3, ∀ s ∈ Icc a b, HasDerivAt (f j) (g j s) s)
    (hc : ∀ s ∈ Ioo a b, |g 0 s + A| ≤ ε)
    (ho : ∀ s ∈ Ioo a b, ∀ j : ℕ, 0 < j → j ≤ 3 → |g j s + B| ≤ ε) :
    (A - B - 8 * ε) * (b - a) / 2 ≤
      max |thirdDiff (fun j => f j a)| |thirdDiff (fun j => f j b)| := by
  refine endpoint_of_deriv_lower (F := fun s => thirdDiff (fun j => f j s))
    (G := fun s => thirdDiff (fun j => g j s)) hab ?_ ?_
  · intro s hs
    have d := fun (j : ℕ) (hj : j ≤ 3) => hd j hj s hs
    exact (((d 3 (by decide)).sub ((d 2 (by decide)).const_mul 3)).add
      ((d 1 (by decide)).const_mul 3)).sub (d 0 (by decide))
  · exact fun s hs => third_gap (u := fun j => g j s) (hc s hs) (ho s hs)

/-- Hard spheres, §2 `eq:difference`. The six line estimates are needed on a common
interval, with a common bound on the error. -/
theorem fifth_endpoint {a b A B ε : ℝ} {f g : ℕ → ℝ → ℝ} (hab : a < b)
    (hd : ∀ j ≤ 5, ∀ s ∈ Icc a b, HasDerivAt (f j) (g j s) s)
    (hc : ∀ s ∈ Ioo a b, |g 0 s + A| ≤ ε)
    (ho : ∀ s ∈ Ioo a b, ∀ j : ℕ, 0 < j → j ≤ 5 → |g j s + B| ≤ ε) :
    (A - B - 32 * ε) * (b - a) / 2 ≤
      max |fifthDiff (fun j => f j a)| |fifthDiff (fun j => f j b)| := by
  refine endpoint_of_deriv_lower (F := fun s => fifthDiff (fun j => f j s))
    (G := fun s => fifthDiff (fun j => g j s)) hab ?_ ?_
  · intro s hs
    have d := fun (j : ℕ) (hj : j ≤ 5) => hd j hj s hs
    exact (((((d 5 (by decide)).sub ((d 4 (by decide)).const_mul 5)).add
      ((d 3 (by decide)).const_mul 10)).sub ((d 2 (by decide)).const_mul 10)).add
      ((d 1 (by decide)).const_mul 5)).sub (d 0 (by decide))
  · exact fun s hs => fifth_gap (u := fun j => g j s) (hc s hs) (ho s hs)

/-- The two strict gaps between the centre and off-axis powers in `eq:profile`.
The exponent is `1-q`. -/
theorem spatial_coefficient_gaps :
    ((47 / 200 : ℝ) / (1 / 3)) ^ (1 - 9 / 10 : ℝ) <
      (1 / (1 + 1 / 3) : ℝ) ^ (1 - 9 / 10 : ℝ) ∧
    ((37 / 100 : ℝ) / (2 / 3)) ^ (1 - 9 / 10 : ℝ) <
      (1 / (1 + 2 / 3) : ℝ) ^ (1 - 9 / 10 : ℝ) := by
  constructor <;> apply Real.rpow_lt_rpow <;> norm_num

/-- Exponents for the fifth and third differences, including the last
Hölder estimate of the remark after Theorem 1. -/
theorem spatial_exponents :
    1 < (47 / 200 : ℝ) * (9 / 2) ∧ 1 < (37 / 100 : ℝ) * 3 ∧
      1 < (37 / 100 : ℝ) * (11 / 4) := by
  norm_num

/-- Once `eq:difference` and the spatial upper bound give `k τ ≤ τ^p N(τ)`, where
`N` is the larger of the two endpoint norms, this maximum diverges.
No conclusion is drawn about which endpoint is large. -/
theorem endpoint_norm_tendsto {N : ℝ → ℝ} {k p : ℝ} (hk : 0 < k) (hp : 1 < p)
    (h : ∀ᶠ τ in 𝓝[>] (0 : ℝ), k * τ ≤ τ ^ p * N τ) :
    Tendsto N (𝓝[>] (0 : ℝ)) atTop := by
  have hlim : Tendsto (fun τ : ℝ => k * τ ^ (1 - p)) (𝓝[>] 0) atTop :=
    (tendsto_const_mul_atTop_of_pos hk).mpr (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hp))
  refine tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [h, eventually_mem_nhdsWithin] with τ hτ hpos
  change 0 < τ at hpos
  change k * τ ^ (1 - p) ≤ N τ
  rw [Real.rpow_sub hpos, Real.rpow_one, ← mul_div_assoc, div_le_iff₀ (Real.rpow_pos_of_pos hpos p),
    mul_comm (N τ)]
  exact hτ

end BoltzmannBlowup
