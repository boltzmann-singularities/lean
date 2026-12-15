module

public import BoltzmannBlowup.Fluid.Renormalized.Kinetic
public import BoltzmannBlowup.Fluid.Energy.Absorption

/-!
# Weak local mass conservation

For Remark 4, `sec:conclude`, the positive mild solution has enough
integrability for the identity normalisation and for spatial tests
independent of velocity. The change of pairs in `collision_mass` then
gives `MildData.mass` with all boundary terms.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Renormalized

open Energy

variable {ε T U B : ℝ} {F : Gas} {R W V : ℝ → Phase → ℝ}

/-- If one part of the rate has zero phase integral at almost every time,
it may be discarded from the integrated weak balance. -/
theorem Balance.remove_zero (h : Balance 0 U R (fun t z => W t z + V t z))
    (hw : Integrable (Function.uncurry W) (slab 0 U))
    (hv : Integrable (Function.uncurry V) (slab 0 U))
    (he : ∀ t ∈ Icc 0 U, Integrable (V t) (volume.prod volume) →
      (∫ z, V t z ∂volume.prod volume) = 0) : Balance 0 U R W := by
  refine ⟨h.boundary,hw,fun a ha b hb hab => ?_⟩
  rw [h.identity a ha b hb hab]
  refine integral_congr_ae (ae_mono (Measure.restrict_mono_set _
    (Icc_subset_Icc ha.1 hb.2)) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc,hw.prod_right_ae,hv.prod_right_ae]
    with t ht hwt hvt
  rw [integral_add (show Integrable (W t) (volume.prod volume) from hwt)
    (show Integrable (V t) (volume.prod volume) from hvt),he t ht hvt,add_zero]

/-- Conservation of mass in collisions with integrable data. -/
theorem collision_mass {f : Vel → ℝ} (hm : Measurable f) (hf : Integrable f) :
    (∫ v, Q f f v) = 0 := by
  let g (z : Phase) := f z.1 * f z.2
  have hg : Measurable g := by unfold g; fun_prop
  have hi : Integrable (fun p => g (afterPair p)) collisionVolume :=
    after_preserving.integrable_comp_of_integrable (hf.mul_prod hf)
  have hq : Integrable (Qplus f f) := hi.integral_prod_left
  have he : (∫ v, Qplus f f v) = Fluid.mass f * Fluid.mass f := by
    calc
      _ = ∫ p, g (afterPair p) ∂collisionVolume := (integral_prod _ hi).symm
      _ = ∫ z, g z ∂volume.prod volume := preserved_integral after_preserving hg
      _ = _ := integral_prod_mul f f
  simp only [Mild.Q_self]
  rw [integral_sub hq (hf.mul_const (Fluid.mass f)), integral_mul_const, he]
  exact sub_self _

/-- The identity normalisation recovers the original density. -/
theorem normalized_identity (F : Gas) (t : ℝ) (z : Phase) :
    normalized id F t z = F t z.1 z.2 :=
  mul_div_cancel₀ _ (M_pos z.2).ne'

namespace MildData

/-- The tested collision source has zero spatially integrated mass. -/
theorem cancel (h : MildData ε T U B F) (ψ : ℝ × Vel → ℝ)
    (t : ℝ) (ht : t ∈ Icc 0 U)
    (hi : Integrable (fun z : Phase => (ε^2)⁻¹ * source (fun _ => 1) F t z * ψ (t,z.1))
      (volume.prod volume)) :
    (∫ z : Phase, (ε^2)⁻¹ * source (fun _ => 1) F t z * ψ (t,z.1)
      ∂volume.prod volume) = 0 := by
  rw [integral_prod _ hi]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h.collision ht] with x hx
  have hm : Measurable (F t x) :=
    ((h.joint.phase ht).comp (f := fun v => (x,v)) (by fun_prop)).measurable
  simp only [source,one_mul,integral_mul_const,integral_const_mul,
    collision_mass hm hx.1,mul_zero,zero_mul,Pi.zero_apply]

/-- Weak continuity equation for the full particle density. -/
theorem mass (h : MildData ε T U B F) {ψ : ℝ × Vel → ℝ} (hψ : Test ψ) :
    Mass ε 0 U F ψ := by
  have hp := hψ.mass ε
  have hw := (h.probe_int Bounded.identity hp).2
  have hv := h.source_probe Bounded.identity hp
  have hb := h.balance Bounded.identity hp
  have hm := hb.remove_zero
    (W := fun t z => normalized id F t z * drift ε ψ t z)
    (V := fun t z => (ε^2)⁻¹ * source (fun _ => 1) F t z * ψ (t,z.1))
    hw hv (h.cancel ψ)
  simpa only [Mass,normalized_identity] using hm

end MildData

end BoltzmannBlowup.Fluid.Renormalized
