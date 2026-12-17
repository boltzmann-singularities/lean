module

public import BoltzmannSoft.Comparison.RepresentativeLines

/-!
# Nonnegative mild equation with extended collision integrals

The terms in (1.1), `eq:be`, are locally integrable in time along almost
every line. We take the velocity integrals in the extended nonnegative
reals and subtract the finite accumulated loss from the accumulated gain.
Only the full loss including its density factor must be integrable, so
the frequency may be infinite where the density vanishes.

Main declarations `extendedGain`, `extendedLoss`,
`ExtendedMildCharacteristic` and `ExtendedMassMildOn`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace BoltzmannSoft

/-- Nonnegative velocity integral for the gain in (1.1). -/
def extendedGain (k : Kernel) (f : Gas) (t : ℝ) (x v : Vel) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal (gainTerm k (f t x) (f t x) v q) ∂collisionMeasure

/-- Nonnegative velocity integral for the frequency, possibly infinite. -/
def extendedFrequency (k : Kernel) (f : Gas) (t : ℝ) (x v : Vel) : ℝ≥0∞ :=
  ∫⁻ w : Vel, ENNReal.ofReal (‖v - w‖ ^ k.γ * f t x w)

/-- Full nonnegative loss in (1.1), using the convention `0 * ⊤ = 0`. -/
def extendedLoss (k : Kernel) (f : Gas) (t : ℝ) (x v : Vel) : ℝ≥0∞ :=
  ENNReal.ofReal (f t x v) * extendedFrequency k f t x v

/-- Integrability of a nonnegative, possibly extended-valued time term. -/
structure FiniteExtendedOn (F : ℝ → ℝ≥0∞) (T : ℝ) : Prop where
  /-- Measurability in completed Lebesgue measure on the slab. -/
  measurable : AEMeasurable F (volume.restrict (Icc 0 T))
  /-- Finite total integral on the slab. -/
  finite : (∫⁻ s in Icc 0 T, F s) ≠ ⊤

/-- Both nonnegative terms in (1.1) are integrated separately before
conversion to real values. -/
structure ExtendedMildCharacteristic (k : Kernel) (d T : ℝ) (f : Gas)
    (z : Vel × Vel) : Prop where
  /-- Finite accumulated gain. -/
  gain_time : FiniteExtendedOn (fun s => extendedGain k f s (z.1 + s • z.2) z.2) T
  /-- Finite accumulated quadratic loss. -/
  loss_time : FiniteExtendedOn (fun s => extendedLoss k f s (z.1 + s • z.2) z.2) T
  /-- Equality for every endpoint of the line. -/
  equation : ∀ t ∈ Icc 0 T, f t (z.1 + t • z.2) z.2 = datum k d z.1 z.2 +
    ((∫⁻ s in Icc 0 t, extendedGain k f s (z.1 + s • z.2) z.2).toReal -
     (∫⁻ s in Icc 0 t, extendedLoss k f s (z.1 + s • z.2) z.2).toReal)

/-- Nonnegative competitors in Theorem 1 with finite conserved mass
and the extended-value version of the mild equation. -/
structure ExtendedMassMildOn (k : Kernel) (d T : ℝ) (f : Gas) : Prop where
  /-- Nonnegative almost everywhere on every time slice. -/
  nonneg : ∀ t ∈ Icc 0 T, ∀ᵐ z : Vel × Vel ∂volume.prod volume, 0 ≤ f t z.1 z.2
  /-- The mass is finite and equal to the initial mass. -/
  mass : ∀ t ∈ Icc 0 T, ConservesMoment k d f t (fun _ => 1)
  /-- The characteristic equation with individually integrable nonnegative terms. -/
  lines : ∀ᵐ z : Vel × Vel ∂volume.prod volume, ExtendedMildCharacteristic k d T f z

variable {T t d : ℝ} {F : ℝ → ℝ≥0∞} {g : ℝ → ℝ} {k : Kernel} {f : Gas}

/-- A finite nonnegative integral is finite almost everywhere. -/
theorem FiniteExtendedOn.ae_finite (h : FiniteExtendedOn F T) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T), F s < ⊤ :=
  ae_lt_top' h.measurable h.finite

/-- The real version of a finite term is integrable. -/
theorem FiniteExtendedOn.integrable (h : FiniteExtendedOn F T) :
    IntegrableOn (fun s => (F s).toReal) (Icc 0 T) :=
  integrable_toReal_of_lintegral_ne_top h.measurable h.finite

/-- On every subinterval starting at zero, the finite extended integral
agrees with the integral of the real version. -/
theorem FiniteExtendedOn.accumulation (h : FiniteExtendedOn F T) (ht : t ≤ T) :
    (∫⁻ s in Icc 0 t, F s).toReal = ∫ s in Icc 0 t, (F s).toReal := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht
  exact (integral_toReal (h.measurable.mono_measure (volume.restrict_mono_set hsub))
    (ae_restrict_of_ae_restrict_of_subset hsub h.ae_finite)).symm

/-- If the velocity integral agrees with a finite nonnegative function
almost everywhere, its time integrability is equivalent to ordinary
integrability of that function. -/
theorem finiteExtendedOn_iff_of_ae (he : ∀ᵐ s ∂volume.restrict (Icc 0 T),
    F s = ENNReal.ofReal (g s) ∧ 0 ≤ g s) :
    FiniteExtendedOn F T ↔ IntegrableOn g (Icc 0 T) := by
  constructor
  · intro h
    exact h.integrable.integrable.congr (he.mono fun _ hs => by
      exact (congrArg ENNReal.toReal hs.1).trans (ENNReal.toReal_ofReal hs.2))
  · intro h
    have h' : F =ᵐ[volume.restrict (Icc 0 T)] fun s => ENNReal.ofReal (g s) :=
      he.mono fun _ hs => hs.1
    refine ⟨h.integrable.aemeasurable.ennreal_ofReal.congr h'.symm,?_⟩
    rw [lintegral_congr_ae h', ← ofReal_integral_eq_lintegral_ofReal h (he.mono fun _ hs => hs.2)]
    exact ENNReal.ofReal_ne_top

/-- The extended equation also gives continuous traces on the good lines. -/
theorem ExtendedMildCharacteristic.continuousOn {z : Vel × Vel}
    (h : ExtendedMildCharacteristic k d T f z) :
    ContinuousOn (fun t : ℝ => f t (z.1 + t • z.2) z.2) (Icc 0 T) := by
  refine continuousOn_of_integrated_equation (a := datum k d z.1 z.2)
    (h.gain_time.integrable.integrable.sub h.loss_time.integrable) ?_
  intro t ht
  rw [h.equation t ht, h.gain_time.accumulation ht.2, h.loss_time.accumulation ht.2]
  exact congrArg (datum k d z.1 z.2 + ·)
    (integral_sub (h.gain_time.integrable.mono_set (Icc_subset_Icc le_rfl ht.2))
      (h.loss_time.integrable.mono_set (Icc_subset_Icc le_rfl ht.2))).symm

end BoltzmannSoft
