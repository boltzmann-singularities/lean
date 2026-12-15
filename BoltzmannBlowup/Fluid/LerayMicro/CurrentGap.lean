module

public import BoltzmannBlowup.Fluid.LerayMicro.Acoustic
public import BoltzmannBlowup.Fluid.Current.VelocityTail

/-!
# The physical current on all time slices

For Remark 4 (`sec:conclude`) the chosen global extension of the gas
need only be nonnegative almost everywhere. On each velocity fibre
with finite energy the current is the sum of the moment of the
square-root fluctuation and a quadratic error.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro.Physical

open Averaging LerayAveraging LerayEntropy Energy

/-- Difference between the physical current and the projected
momentum of the square-root fluctuations. -/
def gap (ε : ℝ) (F : Gas) : Field :=
  current ε F - velocity (fluct ε F)

variable {ε t : ℝ} {x : Vel} {F H : Gas}

/-- The first-order velocity integral is absolutely convergent and
gives the velocity defined through the three coordinate moments. -/
theorem linear_integral (hh : MemLp (H t x) 2 volume) :
    Integrable (fun v => linearPart H t x v • v) ∧
    (∫ v, linearPart H t x v • v) = velocity H t x := by
  have hi : Integrable (fun v => linearPart H t x v • v) := by
    simpa only [linearPart,mul_assoc,mul_smul,Pi.smul_apply] using!
      (Expansion.integrable_momentum hh).smul (2:ℝ)
  refine ⟨hi,?_⟩
  ext j
  exact ((EuclideanSpace.proj j : Vel →L[ℝ] ℝ).integral_comp_comm hi).symm

/-- The quadratic correction dominates the norm of the full vector
difference, requiring no pointwise positivity on exceptional velocities. -/
theorem gap_le (hε : 0 < ε) (hn : ∀ᵐ v, 0 ≤ F t x v)
    (hh : MemLp (fluct ε F t x) 2 volume)
    (hq : Integrable (fun v => quadraticMoment ε F t (x,v))) :
    ‖gap ε F t x‖ ≤ ∫ v, quadraticMoment ε F t (x,v) := by
  let H := fluct ε F
  let r := fun v => (ε * H t x v ^ 2) • v
  have hr : Integrable r := by
    have hm : AEStronglyMeasurable r volume :=
      ((hh.aestronglyMeasurable.pow 2).const_mul ε).smul continuous_id.aestronglyMeasurable
    refine hq.mono' hm (ae_of_all _ fun v => ?_)
    unfold r
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hε.le (sq_nonneg _))]
    exact le_rfl
  obtain ⟨hl,hv⟩ := linear_integral (t := t) (x := x) (H := H) hh
  let L := fun v => linearPart H t x v • v
  have he : (fun v => F t x v • v) =ᵐ[volume]
      fun v => M v • v + ε • (L v + r v) := by
    filter_upwards [hn] with v hp
    have hd := deviation_eq (G := F) (t := t) (x := x) (v := v) hε hp
    change (F t x v - M v)/ε = linearPart H t x v + ε * H t x v ^ 2 at hd
    unfold L r
    rw [← add_smul,← mul_smul,← add_smul]
    exact congrArg (· • v) (by linarith only [(div_eq_iff hε.ne').mp hd])
  have he' : gap ε F t x = ∫ v, r v := by
    change ε⁻¹ • (∫ v, F t x v • v) - velocity H t x = _
    have hj : Integrable (fun v => ε • (L v + r v)) := (hl.add hr).smul ε
    rw [integral_congr_ae he,integral_add Expansion.integrable_M_smul hj,
      Expansion.integral_M_smul,zero_add,integral_smul,inv_smul_smul₀ hε.ne']
    unfold L
    rw [integral_add hl hr,hv,add_sub_cancel_left]
  rw [he']
  refine norm_integral_le_of_norm_le hq (ae_of_all _ fun v => ?_)
  unfold r
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hε.le (sq_nonneg _))]
  exact le_rfl

/-- The projected field is measurable whenever the original fluctuation is. -/
theorem velocity_meas (hm : Measurable (field H)) :
    Measurable (Function.uncurry (velocity H)) := by
  refine (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp
    (f := fun z : ST => momentum (H z.1 z.2)) (measurable_pi_iff.mpr fun i => ?_)
  have he : Measurable (fun p : ST × Vel => 2 * sqrtM p.2 * field H p * p.2 i) :=
    (((continuous_sqrtM.measurable.comp measurable_snd).const_mul 2).mul hm).mul
      (show Continuous (fun p : ST × Vel => p.2 i) by fun_prop).measurable
  exact he.stronglyMeasurable.integral_prod_right'.measurable

/-- Joint measurability of the current and the gap. -/
theorem gap_meas (hm : Measurable (field F)) (ε : ℝ) :
    Measurable (Function.uncurry (gap ε F)) := by
  have hc : Measurable (Function.uncurry (current ε F)) :=
    (((hm.smul measurable_snd).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure Vel))).const_smul ε⁻¹).measurable
  have hh : Measurable (field (fluct ε F)) :=
    (hm.sqrt.sub (continuous_sqrtM.measurable.comp measurable_snd)).div_const _
  exact hc.sub (velocity_meas hh)

end BoltzmannBlowup.Fluid.LerayMicro.Physical
