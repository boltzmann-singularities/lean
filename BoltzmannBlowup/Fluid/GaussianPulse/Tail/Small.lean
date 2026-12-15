module

public import BoltzmannBlowup.Fluid.GaussianPulse.Tail.Sharp

/-!
# Strict smallness threshold for late Gaussian tails

The pointwise bound at the sharp power in `eq:data` holds uniformly,
but its constant stays bounded below as the lower cutoff increases.
At every smaller power there is uniform smallness.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Bornology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Tail

open Pulse Lift

variable {S : Packets} {N : ℕ} {ε T d t m : ℝ} {x v : Vel}

/-- At a nonzero point the velocity is at least half the first physical speed. -/
theorem Controls.velocity_lower (hN : Controls S d N) (hε : 0 < ε)
    (hv : series ε T S d N t x v ≠ 0) : velocity ε N / 2 ≤ ‖v‖ := by
  by_contra hh
  have hz (j : ℕ) : shell ε T S d (N+j) t x v = 0 := by
    by_contra h
    have hu := (shell_velocity_support hε (hN.valid j) h).1
    exact hh ((div_le_div_of_nonneg_right
      (velocity_mono hε (Nat.le_add_right N j)) zero_le_two).trans hu)
  exact hv (by simp only [series,hz,tsum_zero])

/-- The first velocity controls the gain in every subcritical weighted bound. -/
theorem Controls.subcritical (hN : Controls S d N) (hε : 0 < ε) (hd : 0 < order d)
    (hm : m < order d) (T t : ℝ) (x v : Vel) :
    bracket v ^ m * |series ε T S d N t x v| ≤
      (velocity ε N / 2)^(-(order d-m)) * (6 * ((1+4*ε)^order d * (ε^3)⁻¹)) := by
  have hp := velocity_pos hε N
  by_cases hv : series ε T S d N t x v = 0
  · rw [hv,abs_zero,mul_zero]
    positivity
  have hu := (hN.weighted_series hε hd T t x v).trans
    (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (sq_nonneg _))))
  have hb := bracket_pos v
  have he := Real.rpow_le_rpow_of_nonpos (half_pos hp)
    ((hN.velocity_lower hε hv).trans (norm_le_bracket v))
    (neg_nonpos.mpr (sub_nonneg.mpr hm.le))
  refine le_trans ?_ (mul_le_mul he hu (by positivity) (by positivity))
  rw [← mul_assoc,← Real.rpow_add hb,show -(order d-m)+order d = m by ring]

/-- The uniform velocity-weighted amplitude tends to zero exactly below
the endpoint, uniformly over all physical times. -/
theorem small_iff (hS : Slow S) (hε : 0 < ε) (hd : d ≤ 1/128)
    (ho : 0 < order d) (T m : ℝ) :
    (∀ δ > (0:ℝ), ∀ᶠ N in atTop, ∀ t x v,
      bracket v ^ m * |series ε T S d N t x v| ≤ δ) ↔ m < order d := by
  constructor
  · intro h
    by_contra! hm
    let c := ε ^ order d * (ε^3)⁻¹ / 2
    have hc : 0 < c := by unfold c;positivity
    obtain ⟨N,hN,hδ⟩ := ((eventually_controls hS hd).and (h (c/2) (half_pos hc))).exists
    obtain ⟨v,hv⟩ := (eventually_cobounded_le_norm (E := Vel) (velocity ε N)).exists
    have hl := hN.weighted_lower hε ho (VelocityTail.ray_zero ε T 0 v) hv
    refine (half_lt_self hc).not_ge (hl.trans (le_trans ?_
      (hδ 0 (VelocityTail.ray ε T 0 v) v)))
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (one_le_bracket v) hm) (le_abs_self _)
      (hN.series_nonneg hε _ _ _ _) (Real.rpow_nonneg (bracket_pos _).le _)
  · intro hm δ hδ
    have hv := (velocity_top hε).atTop_mul_const (by norm_num : (0:ℝ) < 2⁻¹)
    simp only [← div_eq_mul_inv] at hv
    have hu := ((tendsto_rpow_neg_atTop (sub_pos.mpr hm)).comp hv).mul_const
      (6 * ((1+4*ε)^order d * (ε^3)⁻¹))
    rw [zero_mul] at hu
    filter_upwards [eventually_controls hS hd,hu.eventually (gt_mem_nhds hδ)] with N hN h t x v
    exact (hN.subcritical hε ho hm T t x v).trans h.le

end BoltzmannBlowup.Fluid.GaussianPulse.Tail
