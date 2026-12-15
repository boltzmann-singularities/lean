module

public import BoltzmannBlowup.Fluid.JointLift.Mixed

/-!
# Restriction of the joint spectrum to a free line

The restriction argument for `eq:lift` in §3, `sec:inverse`, is an
ordinary Fubini calculation in the mixed variables (t,k). At fixed
velocity z it samples the full spectrum at (k·z,k), without requiring
that the time and space variables of the spectrum separate.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap Metric
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.JointLift

open Lift

/-- Compact support in the spatial frequencies and the common time envelope
give an integrable function of both variables. -/
theorem mixed_joint {g : Mode} (hc : HasCompactSupport g) :
    Integrable (fun p : Space => mixed (inverse g) p.1 p.2) (volume.prod volume) := by
  let W : Set Vel := Prod.snd '' tsupport g
  have hw : IsCompact W := hc.isCompact.image continuous_snd
  have hi : Integrable (W.indicator (fun _ : Vel => (1:ℝ))) :=
    (integrable_indicator_iff hw.measurableSet).mpr
      (continuous_const.continuousOn.integrableOn_compact hw)
  refine ((envelope_integrable (inverse g)).mul_prod hi).mono'
    (mixed_continuous (inverse g)).aestronglyMeasurable (.of_forall fun ⟨t,k⟩ => ?_)
  by_cases hk : k ∈ W
  · rw [indicator_of_mem hk,mul_one]
    exact norm_mixed_le _ _ _
  · have he : ∀ ξ : ℝ, g (ξ,k) = 0 := by
      intro ξ
      by_contra hn
      exact hk ⟨(ξ,k),subset_closure (Function.mem_support.mpr hn),rfl⟩
    rw [indicator_of_notMem hk,mul_zero,mixed_zero he,norm_zero]

/-- Translating the spatial argument samples the spectrum at temporal frequency k·z. -/
theorem ray_frequency (g : Mode) (s : ℝ) (y z k : Vel) :
    (∫ t : ℝ, wave ⟪k,y + (s-t) • z⟫ * mixed (inverse g) t k) =
      wave ⟪k,y⟫ * (wave (s * ⟪k,z⟫) * g (⟪k,z⟫,k)) := by
  have he := time_transform (inverse g) ⟪k,z⟫ k
  rw [transform_inverse,Real.fourier_real_eq] at he
  rw [← he,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [inner_add_right,real_inner_smul_right,sub_eq_add_neg,add_mul,neg_mul,wave_add,
    Circle.smul_def,smul_eq_mul,mul_assoc]
  rfl

/-- Joint Fourier restriction to an arbitrary free transport line. -/
theorem ray_integral {g : Mode} (hc : HasCompactSupport g) (s : ℝ) (y z : Vel) :
    (∫ t : ℝ, inverse g (t,y + (s-t) • z)) =
      ∫ k : Vel, wave ⟪k,y⟫ * (wave (s * ⟪k,z⟫) * g (⟪k,z⟫,k)) := by
  let F := fun (t : ℝ) (k : Vel) =>
    wave ⟪k,y + (s-t) • z⟫ * mixed (inverse g) t k
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (mixed_joint hc).norm.mono' ?_ (.of_forall fun p => ?_)
    · exact ((show Continuous (fun p : Space => wave ⟪p.2,y + (s-p.1) • z⟫)
        from by fun_prop).mul (mixed_continuous (inverse g))).aestronglyMeasurable
    · simp only [Function.uncurry,F,norm_mul,wave_norm,one_mul,le_refl]
  have he := integral_integral_swap (f := F) hi
  simpa only [F,of_mixed,ray_frequency] using he

/-- Inverse spatial transforms recombine the temporal partial inverse. -/
theorem reassemble (g : Mode) (s : ℝ) (y : Vel) :
    (∫ k : Vel, wave ⟪k,y⟫ * (∫ ξ : ℝ, wave (s*ξ) * g (ξ,k))) =
      inverse g (s,y) := by
  simp_rw [← mixed_inverse]
  exact of_mixed _ _ _

end BoltzmannBlowup.Fluid.JointLift
