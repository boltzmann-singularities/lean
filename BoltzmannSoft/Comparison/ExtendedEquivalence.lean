module

public import BoltzmannSoft.Comparison.VelocityInputs

/-!
# Equivalence of the two nonnegative mild formulations

For the uniqueness assertion in Theorem 1 (`theo:main`, §2.3),
velocity-integrability of the loss frequency follows at almost all
points from finite mass. Thus the version of (1.1), `eq:be`, with
extended nonnegative integrals is equivalent to the ordinary one,
without an extra hypothesis at zero-density points.

Main declarations `extendedMildCharacteristic_iff` and
`extendedMassMildOn_iff`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace BoltzmannSoft

variable {k : Kernel} {d T : ℝ} {f : Gas}

private theorem extended_difference {F G : ℝ → ℝ≥0∞} {q l : ℝ → ℝ}
    (hF : FiniteExtendedOn F T) (hG : FiniteExtendedOn G T)
    (hq : ∀ᵐ s ∂volume.restrict (Icc 0 T), F s = ENNReal.ofReal (q s) ∧ 0 ≤ q s)
    (hl : ∀ᵐ s ∂volume.restrict (Icc 0 T), G s = ENNReal.ofReal (l s) ∧ 0 ≤ l s)
    {t : ℝ} (ht : t ≤ T) :
    (∫⁻ s in Icc 0 t, F s).toReal - (∫⁻ s in Icc 0 t, G s).toReal =
      ∫ s in Icc 0 t, q s - l s := by
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht
  rw [hF.accumulation ht,hG.accumulation ht,
    ← integral_sub (hF.integrable.mono_set sub) (hG.integrable.mono_set sub)]
  refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset sub ?_)
  filter_upwards [hq,hl] with s hs hs'
  exact congrArg₂ (· - ·)
    ((congrArg ENNReal.toReal hs.1).trans (ENNReal.toReal_ofReal hs.2))
    ((congrArg ENNReal.toReal hs'.1).trans (ENNReal.toReal_ofReal hs'.2))

/-- On every line satisfying the velocity regularity derived from finite
mass, the extended and ordinary forms of the equation are equivalent. -/
theorem extendedMildCharacteristic_iff {z : Vel × Vel}
    (hv : ∀ᵐ s ∂volume.restrict (Icc 0 T), VelocityInputs k f s (z.1 + s • z.2) z.2) :
    ExtendedMildCharacteristic k d T f z ↔ MildCharacteristic k d T f z := by
  have hl := hv.mono fun _ h => h.loss_eq
  constructor
  · intro h
    have hG := (hv.and h.gain_time.ae_finite).mono fun _ h =>
      h.1.gain_integrable_iff.mpr h.2.ne
    have hq := (hv.and hG).mono fun _ h => h.1.gain_eq h.2
    refine ⟨hG.and (hv.mono fun _ h => h.frequency_integrable),
      (finiteExtendedOn_iff_of_ae hq).mp h.gain_time,
      (finiteExtendedOn_iff_of_ae hl).mp h.loss_time,?_⟩
    intro t ht
    exact (h.equation t ht).trans (congrArg (datum k d z.1 z.2 + ·)
      (extended_difference h.gain_time h.loss_time hq hl ht.2))
  · intro h
    have hq := (hv.and h.velocity).mono fun _ h => h.1.gain_eq h.2.1
    have hF := (finiteExtendedOn_iff_of_ae hq).mpr h.gain_time
    have hG := (finiteExtendedOn_iff_of_ae hl).mpr h.loss_time
    refine ⟨hF,hG,?_⟩
    intro t ht
    exact (h.equation t ht).trans (congrArg (datum k d z.1 z.2 + ·)
      (extended_difference hF hG hq hl ht.2).symm)

/-- Velocity measurability and absolute convergence of the frequency
for competitors in the extended formulation follow from mass and the
integrated equation. -/
theorem ExtendedMassMildOn.velocityInputs (h : ExtendedMassMildOn k d T f) :
    ∀ᵐ z : Vel × Vel ∂volume.prod volume, ∀ᵐ s ∂volume.restrict (Icc 0 T),
      VelocityInputs k f s (z.1 + s • z.2) z.2 := by
  refine velocityInputs_of_mass k ?_ h.nonneg (h.lines.mono fun _ h => h.continuousOn)
  intro s hs
  simpa only [one_mul] using (h.mass s hs).1

/-- Passage to ordinary integrals requires no assumption on the
frequency where the density vanishes. -/
theorem ExtendedMassMildOn.massMildOn (h : ExtendedMassMildOn k d T f) :
    MassMildOn k d T f := by
  refine ⟨h.nonneg,h.mass,?_⟩
  filter_upwards [h.velocityInputs,h.lines] with z hz hl
  exact (extendedMildCharacteristic_iff hz).mp hl

/-- Conversely, the ordinary mild formulation gives the one with
nonnegative extended integrals. -/
theorem MassMildOn.extended (h : MassMildOn k d T f) :
    ExtendedMassMildOn k d T f := by
  have hi (s : ℝ) (hs : s ∈ Icc 0 T) :
      Integrable (fun z : Vel × Vel => f s z.1 z.2) (volume.prod volume) := by
    simpa only [one_mul] using (h.mass s hs).1
  have hv := velocityInputs_of_mass k hi h.nonneg (h.lines.mono fun _ h => h.continuousOn)
  refine ⟨h.nonneg,h.mass,?_⟩
  filter_upwards [hv,h.lines] with z hz hl
  exact (extendedMildCharacteristic_iff hz).mpr hl

/-- The two formulations define exactly the same competitors in the
uniqueness assertion of Theorem 1. -/
theorem extendedMassMildOn_iff :
    ExtendedMassMildOn k d T f ↔ MassMildOn k d T f :=
  ⟨ExtendedMassMildOn.massMildOn, MassMildOn.extended⟩

end BoltzmannSoft
