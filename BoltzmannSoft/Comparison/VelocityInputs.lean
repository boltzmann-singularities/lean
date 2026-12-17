module

public import BoltzmannSoft.Comparison.ExtendedData
public import BoltzmannSoft.Comparison.FrequencyMass
public import BoltzmannSoft.Comparison.RepresentativeCollision
public import BoltzmannSoft.Mild.Measurable

/-!
# Velocity integrals of competitors with finite mass

The definition `ExtendedMassMildOn` uses lower Lebesgue integrals for
the two terms in (1.1), `eq:be`. The integrands are measurable at
almost all times along almost all free lines and the frequency is
finite there. In §2.3 of Theorem 1 (`theo:main`) this permits comparison
without requiring a jointly measurable version of the competitor in
the hypotheses.

Main declarations `VelocityInputs.frequency_eq`,
`VelocityInputs.gain_integrable_iff` and `velocityInputs_of_mass`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace BoltzmannSoft

/-- The velocity integrals at a typical spacetime point. Finiteness of
the gain does not enter here, since it will follow from the line integral. -/
structure VelocityInputs (k : Kernel) (f : Gas) (t : ℝ) (x v : Vel) : Prop where
  /-- Measurable collision integrand for the gain. -/
  gain_measurable : AEStronglyMeasurable (gainTerm k (f t x) (f t x) v) collisionMeasure
  /-- Nonnegative gain integrand up to null sets. -/
  gain_nonneg : 0 ≤ᵐ[collisionMeasure] gainTerm k (f t x) (f t x) v
  /-- Absolute convergence for the frequency. -/
  frequency_integrable : Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * f t x w)
  /-- Nonnegative partner velocities up to null sets. -/
  partner_nonneg : 0 ≤ᵐ[volume] f t x
  /-- Nonnegative density at the reference velocity. -/
  nonneg : 0 ≤ f t x v

variable {T t : ℝ} {x v : Vel} {k : Kernel} {f : Gas}

/-- On a regular slice the extended gain is finite exactly when the
gain velocity integral exists in the ordinary sense. -/
theorem VelocityInputs.gain_integrable_iff (h : VelocityInputs k f t x v) :
    Integrable (gainTerm k (f t x) (f t x) v) collisionMeasure ↔
      extendedGain k f t x v ≠ ⊤ :=
  (lintegral_ofReal_ne_top_iff_integrable h.gain_measurable h.gain_nonneg).symm

/-- Identification of the two versions of gain when the velocity
integral converges. -/
theorem VelocityInputs.gain_eq (h : VelocityInputs k f t x v)
    (hi : Integrable (gainTerm k (f t x) (f t x) v) collisionMeasure) :
    extendedGain k f t x v = ENNReal.ofReal (gain k f f t x v) ∧ 0 ≤ gain k f f t x v :=
  ⟨(ofReal_integral_eq_lintegral_ofReal hi h.gain_nonneg).symm,
    integral_nonneg_of_ae h.gain_nonneg⟩

/-- At regular points the frequency is finite and both versions coincide. -/
theorem VelocityInputs.frequency_eq (h : VelocityInputs k f t x v) :
    extendedFrequency k f t x v = ENNReal.ofReal (loss k f t x v) ∧ 0 ≤ loss k f t x v := by
  have hn : 0 ≤ᵐ[volume] (fun w : Vel => ‖v - w‖ ^ k.γ * f t x w) :=
    h.partner_nonneg.mono fun w hw => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hw
  exact ⟨(ofReal_integral_eq_lintegral_ofReal h.frequency_integrable hn).symm,
    integral_nonneg_of_ae hn⟩

/-- The full extended loss also agrees with the ordinary product. -/
theorem VelocityInputs.loss_eq (h : VelocityInputs k f t x v) :
    extendedLoss k f t x v = ENNReal.ofReal (f t x v * loss k f t x v) ∧
      0 ≤ f t x v * loss k f t x v := by
  rw [extendedLoss, h.frequency_eq.1, ENNReal.ofReal_mul h.nonneg]
  exact ⟨rfl,mul_nonneg h.nonneg h.frequency_eq.2⟩

private theorem VelocityInputs.of_borel (hm : BorelGas f) (hn : ∀ t x v, 0 ≤ f t x v)
    (hi : Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * f t x w)) :
    VelocityInputs k f t x v := by
  unfold BorelGas at hm
  have hmG := (gainTerm_measurable k (f := f) (g := f) hm hm).comp
    (show Measurable (fun q : CollisionSpace => ((t,x,v),q)) by fun_prop)
  simp only [Function.comp_def] at hmG
  refine ⟨hmG.aestronglyMeasurable, ?_, hi, ae_of_all _ (hn t x), hn t x v⟩
  exact ae_of_all _ fun q => mul_nonneg (collisionWeight_nonneg k _ _)
    (mul_nonneg (hn t x _) (hn t x _))

private theorem VelocityInputs.congr {g : Gas} (h : VelocityInputs k g t x v)
    (he : f t x v = g t x v)
    (hG : gainTerm k (f t x) (f t x) v =ᵐ[collisionMeasure] gainTerm k (g t x) (g t x) v)
    (hL : f t x =ᵐ[volume] g t x) :
    VelocityInputs k f t x v := by
  refine ⟨h.gain_measurable.congr hG.symm,?_,?_,?_,h.nonneg.trans_eq he.symm⟩
  · exact (h.gain_nonneg.and hG).mono fun _ hh => hh.1.trans_eq hh.2.symm
  · exact h.frequency_integrable.congr (hL.symm.mono fun w hw =>
      congrArg (‖v - w‖ ^ k.γ * ·) hw)
  · exact (h.partner_nonneg.and hL).mono fun _ hh => hh.1.trans_eq hh.2.symm

/-- The velocity inputs are regular at almost every time on almost every
line for any finite-mass competitor with continuous line traces. This
also covers competitors with no prior bounds on either velocity integral. -/
theorem velocityInputs_of_mass (k : Kernel)
    (hM : ∀ s ∈ Icc 0 T, Integrable (fun z : Vel × Vel => f s z.1 z.2) (volume.prod volume))
    (hN : ∀ s ∈ Icc 0 T, ∀ᵐ z : Vel × Vel ∂volume.prod volume, 0 ≤ f s z.1 z.2)
    (hL : ∀ᵐ z : Vel × Vel ∂volume.prod volume,
      ContinuousOn (fun t : ℝ => f t (z.1 + t • z.2) z.2) (Icc 0 T)) :
    ∀ᵐ z : Vel × Vel ∂volume.prod volume, ∀ᵐ s ∂volume.restrict (Icc 0 T),
      VelocityInputs k f s (z.1 + s • z.2) z.2 := by
  by_cases hT : 0 ≤ T
  swap
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge hT)]
  obtain ⟨g,hm,hn,he⟩ := borel_version_of_continuous_lines hT
    (fun s hs => (hM s hs).aemeasurable) hN hL
  have hi := frequency_integrable_on_lines k (T := T) hm
    (fun s hs => (hM s hs).congr (he.slice hs))
  filter_upwards [hi,he,he.collision_terms k] with z hz he' hc
  filter_upwards [hz,hc,ae_restrict_mem measurableSet_Icc] with s hs h hs'
  exact (VelocityInputs.of_borel hm hn hs).congr (he' s hs') h.1 h.2

end BoltzmannSoft
