module

public import BoltzmannBlowup.Fluid.Mild.Attenuation

/-!
# Inverse-speed decay of the attenuated mass along a flight

Section 6.1, before `eq:error` (6.1). Keep the full power one in
the inverse-speed convolution for the narrow component alone. The
estimate includes the terminal slice and remains uniform for every
continuous pulse in the same transported envelope.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid.Mild

open Gain

/-- The complete inverse power is available for the narrow part in isolation.
The bound applies to the whole slab, including flights crossing the focus. -/
theorem sharp_flight {ε : ℝ} (hε : 0 < ε) :
    ∃ D > (0 : ℝ), ∀ {T U B : ℝ} {A : Gas}, 0 ≤ B → Joint (Icc 0 U) A →
      (∀ s ∈ Icc 0 U, ∀ x w, |A s x w| ≤ B * narrow ε T decayP s x w) →
      ∀ t ∈ Icc 0 U, ∀ x v,
        IntegrableOn (fun s => rho A s (freeX ε (s - t) x v)) (Icc 0 t) ∧
        (∫ s in Icc 0 t, |rho A s (freeX ε (s - t) x v)|) ≤
          B * D * bracket v ^ (-(1 : ℝ)) := by
  obtain ⟨C,hC,hc⟩ := narrow_time hε
  obtain ⟨R,hR,hr⟩ := convolution_integrable zero_le_one (by norm_num)
    (by norm_num [decayP,transportB] : 3 < decayP + transportB)
  refine ⟨C*R,by positivity,fun {T U B A} hB hA hb t ht x v => ?_⟩
  let f := fun (s : ℝ) (w : Vel) => A (max 0 (min s t)) (freeX ε (s-t) x v) w
  have hm : Measurable (Function.uncurry f) :=
    (ContinuousOn.comp_continuous hA (f := fun z : ℝ × Vel =>
      (max 0 (min z.1 t),freeX ε (z.1-t) x v,z.2)) (by unfold freeX; fun_prop)
      (fun z => ⟨⟨le_max_left _ _,max_le (ht.1.trans ht.2)
        ((min_le_right _ _).trans ht.2)⟩,trivial⟩)).measurable
  have he : (fun s => mass (f s)) =ᵐ[volume.restrict (Icc 0 t)]
      (fun s => rho A s (freeX ε (s - t) x v)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [f,min_eq_left hs.2,max_eq_right hs.1]
    rfl
  have hi : IntegralBound (volume.restrict (Icc 0 t)) (fun s => mass (f s))
      (B * (C * R) * bracket v ^ (-(1 : ℝ))) := by
    rw [mul_assoc B, mul_assoc C]
    refine density_by_velocity hm (((hr v).const_mul hC.le).const_mul hB) ?_
    filter_upwards [volume.ae_ne v] with w hw
    refine (((hc T t x v w hw).const_mul hB).restrict _).mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [f,min_eq_left hs.2,max_eq_right hs.1]
    exact (hb s ⟨hs.1,hs.2.trans ht.2⟩ _ _).trans (le_abs_self _)
  refine ⟨(hi.integrable hm.stronglyMeasurable.integral_prod_right'.measurable).congr he, ?_⟩
  exact (integral_congr_ae (he.mono fun _ hs => congrArg abs hs)).symm.le.trans hi.integral_abs_le

/-- The displayed estimate on the integral of ρ_A in §6.1. One constant
works for all parameters and for all pulses with the same bounds. -/
theorem pulse_flight {ε : ℝ} (hε : 0 < ε) :
    ∃ D > (0 : ℝ), ∀ {T U B c δ : ℝ} {b : Bool} {G H F : Gas}, 0 ≤ B → 0 ≤ δ →
      Perturbation ε T U B c δ b G H F →
      ∀ t ∈ Icc 0 U, ∀ x v,
        IntegrableOn (fun s => rho (pulse ε T H F) s (freeX ε (s - t) x v)) (Icc 0 t) ∧
        (∫ s in Icc 0 t, rho (pulse ε T H F) s (freeX ε (s - t) x v)) ≤
          B * δ * D * bracket v ^ (-(1 : ℝ)) := by
  obtain ⟨D,hD,hd⟩ := sharp_flight hε
  refine ⟨D,hD,fun {_ _ _ _ _ _ _ _ _} hB hδ h t ht x v => ?_⟩
  have hA : Joint _ (pulse _ _ _ _) := h.pulse_continuous
  obtain ⟨hi,hb⟩ := hd (mul_nonneg hB hδ) hA h.pulse_bound t ht x v
  exact ⟨hi,(integral_mono hi hi.abs (fun _ => le_abs_self _)).trans hb⟩

end BoltzmannBlowup.Fluid.Mild
