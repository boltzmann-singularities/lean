module

public import BoltzmannBlowup.Collision.Radial
public import BoltzmannBlowup.Fluid.Gain.Bounds

/-!
# A positive collision volume at zero velocity

For the loss comparison following `6.2, `eq:diff`, restrict the zero-velocity
gain to collisions with both final speeds comparable to the incoming speed.
The radial formula gives the exact measure of this set.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace BoltzmannBlowup.Fluid.GaussianPulse.Floor

/-- The outgoing velocity is restricted to a bounded open annulus. -/
def annulus : Set Vel := {w | ‖w‖ ∈ Ioo (1/4 : ℝ) (1/2)}

/-- The incoming speed lies in a fixed interval depending on the outgoing speed. -/
def region : Set CollisionSpace := {p |
  postW 0 p.1 p.2 ∈ annulus ∧
    ‖p.1‖ ∈ Icc (3*‖postW 0 p.1 p.2‖/2) (2*‖postW 0 p.1 p.2‖)}

private theorem annulus_open : IsOpen annulus :=
  isOpen_Ioo.preimage continuous_norm

/-- Measurability of the collision subset. -/
theorem region_measurable : MeasurableSet region := by
  have hw : Measurable (fun p : CollisionSpace => postW 0 p.1 p.2) := by
    unfold postW
    fun_prop
  exact (hw annulus_open.measurableSet).inter
    ((measurableSet_le (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop)))

private def radial (u : ℝ) : ℝ → ℝ≥0∞ := (Icc (3*u/2) (2*u)).indicator (fun _ => 1)

private theorem radial_measurable : Measurable (Function.uncurry radial) := by
  unfold Function.uncurry radial
  simp only [Set.indicator,mem_Icc]
  exact Measurable.ite ((measurableSet_le (by fun_prop) (by fun_prop)).inter
    (measurableSet_le (by fun_prop) (by fun_prop))) measurable_const measurable_const

private theorem radial_mass {u : ℝ} (hu : 0 < u) :
    ENNReal.ofReal (2 / u) * (∫⁻ r in Ici u, radial u r) = 1 := by
  have hi : Icc (3*u/2) (2*u) ⊆ Ici u := fun _ h => le_trans (by linarith) h.1
  rw [radial,setLIntegral_indicator measurableSet_Icc,inter_eq_self_of_subset_left hi,
    setLIntegral_one,Real.volume_Icc,← ENNReal.ofReal_mul (by positivity),
    show 2 / u * (2*u-3*u/2) = 1 by field_simp;ring,ENNReal.ofReal_one]

/-- In the radial formula the Jacobian $2/u$ cancels the interval length $u/2$. -/
theorem region_measure : collisionMeasure region = volume annulus := by
  let f : Vel → ℝ≥0∞ := annulus.indicator 1
  have hf : Measurable f := measurable_const.indicator annulus_open.measurableSet
  rw [← lintegral_indicator_one region_measurable, ← lintegral_indicator_one
    annulus_open.measurableSet]
  refine Eq.trans ?_ ((lintegral_postW_radial 0 hf radial_measurable).trans ?_)
  · refine lintegral_congr fun p => ?_
    by_cases h₁ : postW 0 p.1 p.2 ∈ annulus <;>
      by_cases h₂ : ‖p.1‖ ∈ Icc (3*‖postW 0 p.1 p.2‖/2) (2*‖postW 0 p.1 p.2‖) <;>
        simp only [f,radial,region,indicator,mem_ofPred,Pi.one_apply,sub_zero,zero_sub,norm_neg,
          h₁,h₂,and_true,and_false,ite_false,ite_true,zero_mul,mul_zero,one_mul]
  · refine lintegral_congr fun z => ?_
    simp only [sub_zero, f]
    by_cases hz : z ∈ annulus
    · rw [radial_mass (lt_trans (by norm_num : (0:ℝ)<1/4) hz.1),mul_one]
    · rw [indicator_of_notMem hz,zero_mul]

/-- The chosen region has finite collision volume. -/
theorem region_finite : collisionMeasure region ≠ ⊤ := by
  rw [region_measure]
  refine (measure_lt_top_mono (t := Metric.closedBall (0:Vel) (1/2)) ?_
    (isCompact_closedBall ..).measure_lt_top).ne
  intro v hv
  simpa only [Metric.mem_closedBall,dist_zero_right] using hv.2.le

/-- Its collision volume is strictly positive. -/
theorem region_pos : 0 < collisionMeasure.real region := by
  apply ENNReal.toReal_pos _ region_finite
  rw [region_measure]
  refine (annulus_open.measure_pos volume ⟨(3/8 : ℝ) • axis 0,?_⟩).ne'
  simp only [annulus,mem_ofPred,mem_Ioo,norm_smul,Real.norm_eq_abs,axis,PiLp.norm_single]
  norm_num

/-- On this region both outgoing velocities lie in the unit ball and
both are far enough from the origin to use the radial estimate. -/
theorem region_bounds {p : CollisionSpace} (hp : p ∈ region) :
    ‖postV 0 p.1 p.2‖ ≤ 1 ∧ ‖postW 0 p.1 p.2‖ ≤ 1 ∧
      ‖p.1‖ ≤ 2 * ‖postV 0 p.1 p.2‖ ∧ ‖p.1‖ ≤ 2 * ‖postW 0 p.1 p.2‖ := by
  have he := collision_energy 0 p.1 p.2 (by
    simpa only [Metric.mem_sphere,dist_zero_right] using p.2.property)
  rw [norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at he
  have hu := hp.1.2
  have hs := hp.2.2
  have ht := hp.2.1
  refine ⟨?_,by linarith only [hu],?_,hs⟩
  · have h : ‖p.1‖ ≤ 1 := by linarith only [hs,hu]
    nlinarith only [he,sq_nonneg ‖postW 0 p.1 p.2‖,
      pow_le_pow_left₀ (norm_nonneg _) h 2]
  · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
    nlinarith only [he,pow_le_pow_left₀ (by positivity) ht 2,sq_nonneg ‖postW 0 p.1 p.2‖]

end BoltzmannBlowup.Fluid.GaussianPulse.Floor
