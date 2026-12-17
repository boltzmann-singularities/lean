module

public import BoltzmannSoft.Plane.Angular.Normalisation
public import BoltzmannSoft.Plane.Data.Gaussian
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Singular relative speed and the partner Gaussian

The local integral in §2.1 (`eq:line`, (2.1)) and domination away
from time one in §2.2 (`eq:log`, (2.6)). The lemma
`collisionWeight_lift` integrates out the angular weight without a
pointwise upper bound on the density. The change to relative velocity
in `gain_relative` keeps it fixed under variation of the observation point.

This is the two-dimensional case of Remark 4, at the end of §2.6.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Filter

namespace BoltzmannSoft.Plane

/-- Local integrability of the singular part of (1.1). -/
theorem speed_integrableOn_ball (k : Kernel) (r : ℝ) :
    IntegrableOn (speed k) (ball 0 r) := by
  have hd : Module.finrank ℝ Vel = 2 := by simp [Vel]
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := -k.γ)
    (by rw [hd]; norm_num) (by rw [hd]; push_cast; linarith [k.gt_neg_two]) ?_
    (speed_measurable k).aestronglyMeasurable
  exact Eventually.of_forall fun w => by
    rw [Real.norm_eq_abs, abs_of_nonneg (speed_nonneg ..), neg_neg, one_mul]
    exact le_rfl

/-- Multiplication by a translated soft speed preserves integrability of
a bounded, integrable profile. -/
theorem speed_mul_integrable (k : Kernel) (v : Vel) {g : Vel → ℝ}
    (hi : Integrable g) (h : ∀ w, ‖g w‖ ≤ 1) :
    Integrable (fun w => speed k (v - w) * g w) := by
  have hs := ((integrable_indicator_iff measurableSet_ball).mpr
    (speed_integrableOn_ball k 1)).comp_sub_left v
  have hm : Measurable (fun w => speed k (v - w)) :=
    (speed_measurable k).comp (measurable_const.sub measurable_id)
  refine (hs.add hi.norm).mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (Eventually.of_forall fun w => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (speed_nonneg k _), Pi.add_apply]
  by_cases hw : v - w ∈ ball (0 : Vel) 1
  · rw [Set.indicator_of_mem hw]
    exact (mul_le_of_le_one_right (speed_nonneg ..) (h w)).trans
      (le_add_of_nonneg_right (norm_nonneg _))
  · rw [Set.indicator_of_notMem hw, zero_add]
    have hh : 1 ≤ ‖v - w‖ := le_of_not_gt (by simpa only [mem_ball, dist_zero_right] using hw)
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos hh k.nonpos)

/-- The partner Gaussian has a finite velocity integral on either side
of the focusing time. -/
theorem focus_gaussian_integrable {t : ℝ} (ht : t ≠ 1) (x : Vel) :
    Integrable (fun w : Vel => Real.exp (-‖focusY t x w‖ ^ 2)) := by
  let G := fun y : Vel => Real.exp (-‖y‖ ^ 2)
  have hi : Integrable G := by
    simpa only [G, sub_zero, one_smul] using
      integrable_focusing_gaussian (by norm_num : (0 : ℝ) < 1)
  have h := (integrable_comp_smul_iff volume (fun z => G (z + x))
    (sub_ne_zero.mpr ht.symm)).mpr (hi.comp_add_right x)
  simpa only [G, focusY, add_comm x] using h

/-- Lifting a scalar integrand to the collision space by the angular law.
The speed factor vanishes on the diagonal with Lean's power convention. -/
theorem collisionWeight_lift (k : Kernel) (v : Vel) {g : Vel → ℝ}
    (hm : Measurable g) (hi : Integrable (fun w => speed k (v - w) * g w)) :
    Integrable (fun z : CollisionSpace => collisionWeight k (v - z.1) z.2 * g z.1)
      collisionMeasure ∧
    (∫ z : CollisionSpace, collisionWeight k (v - z.1) z.2 * g z.1 ∂collisionMeasure) =
      ∫ w, speed k (v - w) * g w := by
  have hsub : Measurable (fun z : CollisionSpace => (v - z.1, z.2)) :=
    (measurable_const.sub measurable_fst).prodMk measurable_snd
  have hm' : Measurable (fun z : CollisionSpace => collisionWeight k (v - z.1) z.2 * g z.1) :=
    ((measurable_collisionWeight k).comp hsub).mul (hm.comp measurable_fst)
  have hprod : Integrable (fun z : CollisionSpace => collisionWeight k (v - z.1) z.2 * g z.1)
      ((volume : Measure Vel).prod scattering) := by
    refine (integrable_prod_iff hm'.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun w => (collisionWeight_integrable k (v-w)).mul_const (g w), ?_⟩
    have he (w : Vel) : (∫ σ, ‖collisionWeight k (v - w) σ * g w‖ ∂scattering) =
        ‖speed k (v - w) * g w‖ := by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (collisionWeight_nonneg ..),
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (v-w)) k.γ), integral_mul_const, integral_collisionWeight, speed]
    simp only [he]
    exact hi.norm
  refine ⟨hprod, ?_⟩
  rw [collisionMeasure, integral_prod _ hprod]
  simp only [integral_mul_const, integral_collisionWeight, speed]

/-- The substitution u = v − w fixes the loss kernel. -/
theorem loss_relative (k : Kernel) (f : Gas) (t : ℝ) (x v : Vel) :
    loss k f t x v = ∫ u : Vel, speed k u * f t x (v-u) := by
  rw [loss, ← integral_sub_left_eq_self (fun w : Vel => ‖v - w‖ ^ k.γ * f t x w) volume v]
  simp only [sub_sub_cancel, speed]

/-- The same change of variables preserves the angular law in the gain. -/
theorem gain_relative (k : Kernel) (f g : Gas) (t : ℝ) (x v : Vel) :
    gain k f g t x v =
    ∫ z : CollisionSpace, collisionWeight k z.1 z.2 *
      (f t x (postV v (v-z.1) z.2.val) * g t x (postW v (v-z.1) z.2.val)) ∂collisionMeasure := by
  let e := (MeasurableEquiv.subLeft v).prodCongr (MeasurableEquiv.refl Dir)
  have h : MeasurePreserving e collisionMeasure collisionMeasure :=
    (Measure.measurePreserving_sub_left (volume : Measure Vel) v).prod
      (MeasurePreserving.id scattering)
  rw [gain, ← h.integral_comp']
  change (∫ z : CollisionSpace, gainTerm k (f t x) (g t x) v (v - z.1, z.2) ∂collisionMeasure) = _
  simp only [gainTerm, sub_sub_cancel]

end BoltzmannSoft.Plane
