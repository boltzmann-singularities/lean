module

public import BoltzmannBlowup.Fluid.GaussianPulse.Data.Factors
public import BoltzmannBlowup.Fluid.Pulse.Limits

/-!
# Exact scaling of the weighted integrals for one shell

Section 3.4, `eq:data`. Integrate the full axial profile first. The
velocity volume cancels the three inverse powers of the velocity,
leaving one axial length B and the power requested in the moment.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift Gain

variable {ε T t d η δ B A C : ℝ} {n N : ℕ} {S : Packets} {x y v z : Vel}

namespace Data

variable {f : Vel → Vel → ℝ} {m : ℝ}

/-- The physical integral of the spatial profile at a fixed velocity.
The shift by the transport characteristic costs no volume. -/
theorem spatial_mass :
    ∃ C > (0:ℝ), ∀ ε T n t v,
      IntegralBound volume (fun x => profile12 n (chart ε T n t x v).1
        (chart ε T n t x v).2) ((radius n)^3 * (axialScale n * C)) := by
  obtain ⟨C,hC,hc⟩ := profile12_mass
  refine ⟨C,hC,fun ε T n t v => ?_⟩
  have hu := (hc n ((sc n (-1)/ε) • v)).affine
    (sc n 1 • (((T-t)/ε) • v)) (sc_pos n 1).ne'
  rw [abs_of_pos (sc_pos n 1),← radius_inv,inv_inv,
    show Module.finrank ℝ Vel = 3 by simp [Vel]] at hu
  simp only [chart,Y,freeX,smul_add]
  simpa only [radius_inv,add_comm (sc n 1 • (((T-t)/ε) • v))] using hu

private theorem volume_bound :
    ∃ C > (0:ℝ), ∀ {R : ℝ}, 0 < R → ∀ {h : Phase → ℝ}, Measurable h →
      ∀ {D : ℝ}, 0 ≤ D → (∀ v, IntegralBound volume (fun x => h (x,v)) D) →
      (∀ x v, h (x,v) ≠ 0 → ‖v‖ ≤ 4 * R) →
      IntegralBound (volume.prod volume) h (D * (R^3 * C)) := by
  let s := Metric.closedBall (0:Vel) 4
  let g : Vel → ℝ := s.indicator (fun _ => 1)
  have hi : Integrable g := (integrableOn_const (isCompact_closedBall (0:Vel) 4).measure_lt_top.ne
    (C := (1:ℝ))).integrable_indicator measurableSet_closedBall
  have hn (v : Vel) : 0 ≤ g v := indicator_nonneg (fun _ _ => zero_le_one) v
  let C := 1 + ∫ v, g v
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg hn)
  have hh : IntegralBound volume g C := IntegralBound.of_nonneg hn hi
    (le_add_of_nonneg_left zero_le_one)
  refine ⟨C,hC,?_⟩
  intro R hR h hm D hD hd ha
  have hb := (hh.affine (0:Vel) (inv_pos.mpr hR).ne').const_mul hD
  simp only [zero_add,abs_of_pos (inv_pos.mpr hR),inv_inv,
    show Module.finrank ℝ Vel = 3 by simp [Vel]] at hb
  refine ⟨hb.nonneg,?_⟩
  rw [lintegral_prod_symm' _ (by fun_prop)]
  refine (lintegral_mono (fun v => ?_)).trans hb.le
  by_cases hv : ‖v‖ ≤ 4 * R
  · have hm' : R⁻¹ • v ∈ s := by
      rw [show s = Metric.closedBall (0:Vel) 4 by rfl,Metric.mem_closedBall,
        dist_zero_right,norm_smul_of_nonneg (by positivity),inv_mul_le_iff₀ hR,mul_comm]
      exact hv
    unfold g
    rw [indicator_of_mem hm',mul_one,abs_of_nonneg hD]
    exact (hd v).le
  · have hz (x : Vel) : h (x,v) = 0 := not_ne_iff.mp fun hn => hv (ha x v hn)
    simp only [hz,abs_zero,ENNReal.ofReal_zero,lintegral_zero]
    exact zero_le

private theorem cost_eq (ε m A C D : ℝ) (n : ℕ) :
    A * comparison ε m * sc n ((1+speedPower)*(m-3)) *
      (radius n ^ 3 * (axialScale n * C)) * (velocity ε n ^ 3 * D) =
    A * (comparison ε m * C * ε^3 * D) * sc n (-3+β+(1+speedPower)*m) := by
  have he : sc n (-3+β+(1+speedPower)*m) =
      sc n ((1+speedPower)*(m-3)) * sc n (-1)^3 * sc n β * sc n (1+speedPower)^3 := by
    rw [sc_pow,sc_pow,sc_mul,sc_mul,sc_mul]
    congr 1
    push_cast
    ring
  rw [he,radius,axialScale,velocity]
  ring

/-- A shell with amplitude A costs exactly the velocity growth
(K/r)^m and the spatial volume r³ B, up to a uniform constant.
The estimate holds for all nonnegative velocity orders. -/
theorem moment (hε : 0 < ε) (hm : 0 ≤ m) :
    ∃ C > (0:ℝ), ∀ {T t : ℝ} {n : ℕ} {A : ℝ} {f : Vel → Vel → ℝ},
      ShellBound ε T t n A f → Integrable (phaseWeight m f) (volume.prod volume) ∧
        phaseNorm m f ≤ A * C * sc n (-3+β+(1+speedPower)*m) := by
  obtain ⟨C,hC,hc⟩ := spatial_mass
  obtain ⟨D,hD,hd⟩ := volume_bound
  have hp := comparison_pos hε m
  refine ⟨comparison ε m * C * ε^3 * D,by positivity,?_⟩
  intro T t n A f hf
  have hs := sc_pos n ((1+speedPower)*(m-3))
  have ha := hf.nonneg
  have hr := radius_pos n
  have hB := axialScale_pos n
  have hm' := (phase_continuous hf.continuous m).measurable
  have hi : IntegralBound (volume.prod volume) (phaseWeight m f)
      (A * (comparison ε m * C * ε^3 * D) * sc n (-3+β+(1+speedPower)*m)) := by
    rw [← cost_eq]
    refine hd (velocity_pos hε n) hm' (by positivity) (fun v => ?_) (fun x v h => ?_)
    · refine (hc ε T n t v).dom (by positivity) (fun x => ?_)
      rw [abs_of_nonneg (phase_nonneg ..)]
      exact hf.weighted hε hm x v
    · exact (hf.bound x v (by intro he; simp [phaseWeight,he] at h)).2.1
  exact ⟨hi.integrable hm',(le_abs_self _).trans hi.abs_le⟩

end Data

end BoltzmannBlowup.Fluid.GaussianPulse
