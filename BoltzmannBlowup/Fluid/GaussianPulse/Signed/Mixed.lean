module

public import BoltzmannBlowup.Fluid.GaussianPulse.Signed.Error
public import BoltzmannBlowup.Fluid.GaussianPulse.Signed.Average
public import BoltzmannBlowup.Fluid.Space.Tails

/-!
# Mixed L¹ in velocity and L² in space

For the intermediate display in §3.3 after `eq:pulse` we may also
take the L² norm before integrating in velocity. The anisotropic weight
has squared integral bounded by its L¹ mass.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Signed

open Pulse Lift

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Vel → Vel → E} {K A : ℝ}

/-- First absolute moment of the spatial L² norm, as a function of velocity. -/
def mixed (f : Vel → Vel → E) (w : Vel) :=
  ‖w‖ * (eLpNorm (fun y => f y w) 2 volume).toReal

private theorem slice_two (hf : Sample f) (hK : 0 < K) (ha : 0 ≤ A)
    (hb : ∀ y w, ‖f y w‖ ≤ A * weight K (K • w) y) (w : Vel) :
    MemLp (fun y => f y w) 2 volume ∧
      (eLpNorm (fun y => f y w) 2 volume).toReal ≤
        A * Real.sqrt weightMass * Real.sqrt K := by
  obtain ⟨hi,hw⟩ := weight_integral hK (K • w)
  have hn (y : Vel) : ‖weight K (K • w) y‖^2 ≤ weight K (K • w) y := by
    rw [Real.norm_of_nonneg (weight_nonneg _ _ _),sq]
    exact mul_le_of_le_one_left (weight_nonneg _ _ _) (weight_le_one _ _ _)
  have hj : Integrable (fun y => ‖weight K (K • w) y‖^2) := by
    refine hi.mono' (hi.aestronglyMeasurable.norm.pow 2) (.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hn y
  have h₂ := (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr hj
  obtain ⟨hm,h⟩ := lp_comparison ha (hf.slice w).continuous h₂ (fun y => hb y w)
  refine ⟨hm,h.trans ?_⟩
  rw [real_eLpNorm_eq h₂ (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  rw [← one_div,← Real.sqrt_eq_rpow,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt
    ((integral_mono hj hi hn).trans hw)).trans_eq (Real.sqrt_mul weightMass_nonneg K)) ha

private theorem mixed_measurable (hf : Sample f)
    (hi : ∀ w, MemLp (fun y => f y w) 2 volume) : StronglyMeasurable (mixed f) := by
  have hm : StronglyMeasurable (fun p : Phase => ‖f p.1 p.2‖^2) :=
    (hf.smooth.continuous.norm.pow 2).stronglyMeasurable
  have he : mixed f = fun w => ‖w‖ * Real.sqrt (∫ y, ‖f y w‖^2) := by
    funext w
    rw [mixed,real_eLpNorm_eq (hi w) (by norm_num) (by norm_num),Real.sqrt_eq_rpow]
    norm_num
  rw [he]
  exact continuous_id.norm.stronglyMeasurable.mul
    (Real.continuous_sqrt.comp_stronglyMeasurable hm.integral_prod_left')

/-- Absolute velocity integral of the spatial L² norm on the fixed ball. -/
theorem mixed_bound (hf : Sample f) (hK : 0 < K) (ha : 0 ≤ A)
    (hb : ∀ y w, ‖f y w‖ ≤ A * weight K (K • w) y) :
    (∀ w, MemLp (fun y => f y w) 2 volume) ∧ Integrable (mixed f) ∧
      (∫ w, mixed f w) ≤ windowMass * (4 * (A * Real.sqrt weightMass * Real.sqrt K)) := by
  have h := slice_two hf hK ha hb
  have hz (w : Vel) (hw : w ∉ Metric.closedBall (0:Vel) 4) : mixed f w = 0 := by
    rw [Metric.mem_closedBall,dist_zero_right] at hw
    have he : (fun y => f y w) = 0 :=
      funext fun y => not_ne_iff.mp fun hn => hw (hf.bound y w hn)
    rw [mixed,he,eLpNorm_zero,ENNReal.toReal_zero,mul_zero]
  let B := 4 * (A * Real.sqrt weightMass * Real.sqrt K)
  have hu (w : Vel) : mixed f w ≤ B := by
    by_cases hw : w ∈ Metric.closedBall (0:Vel) 4
    · rw [Metric.mem_closedBall,dist_zero_right] at hw
      exact mul_le_mul hw (h w).2 ENNReal.toReal_nonneg (by norm_num)
    rw [hz _ hw]
    unfold B
    positivity
  let μ := (volume : Measure Vel).restrict (Metric.closedBall (0:Vel) 4)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hi : Integrable (mixed f) μ := by
    refine Integrable.of_bound (mixed_measurable hf (fun w => (h w).1)).aestronglyMeasurable
      B (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ mixed f w from
      mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)]
    exact hu w
  refine ⟨fun w => (h w).1,IntegrableOn.integrable_of_forall_notMem_eq_zero hi hz,?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact (integral_mono hi (integrable_const B) hu).trans_eq (integral_const B)

end BoltzmannBlowup.Fluid.GaussianPulse.Signed
