module

public import BoltzmannBlowup.Fluid.GaussianPulse.Tail.Velocity
public import BoltzmannBlowup.Fluid.GaussianPulse.Data.Factors
public import BoltzmannBlowup.Fluid.VelocityTail.Sharp

/-!
# Sharp uniform velocity bound with the Gaussian retained

For the data of `eq:pulse`, both sides of the comparison with a
power of the velocity use the exponent 3 + d/(1+κ). The upper bound
retains the actual Gaussian at the transported position. This also
controls the spatial maximum at each velocity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Bornology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Tail

open Pulse Lift

variable {S : Packets} {N n : ℕ} {ε d : ℝ}

private theorem shell_upper (hN : Controls S d N) (hε : 0 < ε) (hn : N ≤ n)
    (T t : ℝ) (x v : Vel) :
    shell ε T S d n t x v ≤
      2 * ((velocity ε n ^ 3)⁻¹ * sc n (-d)) * Real.exp (-‖Y ε T t x v‖^2) := by
  let p := chart ε T n t x v
  have hc := correction_le d n p
  have hg := gaussian_chart ε T n t x v
  have hp : 0 ≤ gaussian n p.1 := (Real.exp_pos _).le
  have hu := (hN.compare n hn p).2.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hp) (by norm_num : (0:ℝ) ≤ 2))
  refine (mul_le_mul_of_nonneg_left hu
    (pow_nonneg (div_pos (radius_pos n) hε).le 3)).trans_eq ?_
  rw [← height hε,← hg]
  unfold p
  ring

/-- A single contributing velocity shell obeys the endpoint inequality. -/
theorem Controls.weighted_shell (hN : Controls S d N) (hε : 0 < ε) (hd : 0 < order d)
    (j : ℕ) (T t : ℝ) (x v : Vel) :
    bracket v ^ order d * shell ε T S d (N+j) t x v ≤
      2 * ((1+4*ε)^order d * (ε^3)⁻¹) * Real.exp (-‖Y ε T t x v‖^2) := by
  by_cases hs : shell ε T S d (N+j) t x v = 0
  · rw [hs,mul_zero]
    positivity
  have hv := Data.bracket_upper (shell_velocity_support hε (hN.valid j) hs).2
  have hc := Real.rpow_le_rpow (bracket_pos _).le hv hd.le
  have hn := Nat.le_add_right N j
  refine (mul_le_mul hc (shell_upper hN hε hn T t x v)
    (hN.nonneg hε hn _ _ _ _) (Real.rpow_nonneg ((bracket_pos _).le.trans hv) _)).trans_eq ?_
  rw [← scale_identity (N+j) ε d (1+4*ε) (by positivity)]
  ring

/-- The endpoint bound for a finite segment uses only bounded multiplicity. -/
theorem Controls.weighted_segment (hN : Controls S d N) (hε : 0 < ε) (hd : 0 < order d)
    (J : ℕ) (T t : ℝ) (x v : Vel) :
    bracket v ^ order d * segment ε T S d N J t x v ≤
      6 * ((1+4*ε)^order d * (ε^3)⁻¹) * Real.exp (-‖Y ε T t x v‖^2) := by
  classical
  let A := 2 * ((1+4*ε)^order d * (ε^3)⁻¹) * Real.exp (-‖Y ε T t x v‖^2)
  let f := fun j => shell ε T S d (N+j) t x v
  let s := (Finset.range J).filter (fun j => f j ≠ 0)
  have hc : s.card ≤ 3 := overlap (N := N) (v := v) hε s fun j hj =>
    shell_velocity_support hε (hN.valid j) (Finset.mem_filter.mp hj).2
  have he : (∑ j ∈ s, f j) = segment ε T S d N J t x v := by
    rw [Data.segment_apply]
    exact Finset.sum_filter_of_ne fun _ _ h => h
  rw [← he,Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul s _ A
    (fun j _ => hN.weighted_shell hε hd j T t x v)).trans ?_
  rw [nsmul_eq_mul]
  have hcard : (s.card : ℝ) ≤ 3 := by exact_mod_cast hc
  exact (mul_le_mul_of_nonneg_right hcard (by unfold A; positivity : 0 ≤ A)).trans_eq
    (by unfold A;ring)

/-- The infinite series has the same bound with the full spatial Gaussian. -/
theorem Controls.weighted_series (hN : Controls S d N) (hε : 0 < ε) (hd : 0 < order d)
    (T t : ℝ) (x v : Vel) :
    bracket v ^ order d * |series ε T S d N t x v| ≤
      6 * ((1+4*ε)^order d * (ε^3)⁻¹) * Real.exp (-‖Y ε T t x v‖^2) := by
  obtain ⟨J,hJ⟩ := (Data.eventually_segment hε T S d N ‖v‖).exists
  rw [abs_of_nonneg (hN.series_nonneg hε _ _ _ _),← hJ t x v le_rfl]
  exact hN.weighted_segment hε hd J T t x v

/-- Two-sided velocity estimates in the common interface. -/
theorem Controls.sharp (hN : Controls S d N) (hε : 0 < ε) (hd : 0 < order d) (T t : ℝ) :
    VelocityTail.Sharp ε T t (order d) (series ε T S d N t) := by
  refine ⟨⟨6 * ((1+4*ε)^order d * (ε^3)⁻¹),by positivity,fun x v => ?_⟩,
    ⟨ε ^ order d * (ε^3)⁻¹ / 2,by positivity,?_⟩⟩
  · exact (hN.weighted_series hε hd T t x v).trans
      (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (sq_nonneg _))))
  · filter_upwards [eventually_cobounded_le_norm (velocity ε N)] with v hv
    exact hN.weighted_lower hε hd (VelocityTail.ray_zero ε T t v) hv

end BoltzmannBlowup.Fluid.GaussianPulse.Tail
