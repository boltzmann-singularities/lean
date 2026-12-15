module

public import BoltzmannBlowup.Fluid.Renormalized.Integrability

/-!
# Renormalisation of a mild solution through the exceptional time

In Remark 4, `sec:conclude`, the positive mild solution already has
an absolutely integrable collision source along each free flight.
`MildData.balance` transports the normalised density times a test
and `MildData.kinetic` gives the weak equation for every GSR normaliser.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Renormalized

variable {ε T U B : ℝ} {F : Gas} {Γ γ : ℝ → ℝ} {p q : ℝ → Phase → ℝ}

/-- Restrict a spacetime-continuous function to a free flight. -/
theorem on_flight {f : ℝ × Phase → ℝ}
    (hc : ContinuousOn f (Icc 0 U ×ˢ univ)) (ε : ℝ) (z : Phase) :
    ContinuousOn (fun s => f (s,flight ε s z)) (Icc 0 U) :=
  hc.comp (f := fun s => (s,flight ε s z))
    (by unfold flight freeX; fun_prop) (fun _ hs => ⟨hs,mem_univ _⟩)

namespace MildData

/-- On each flight the renormalised source times the test is integrable
even when the interval includes the exceptional time. -/
theorem flight_source (h : MildData ε T U B F) (hn : Bounded Γ γ)
    (hp : Probe ε p q) (z : Phase) :
    IntegrableOn (fun s => (ε^2)⁻¹ * source γ F s (flight ε s z) * p s (flight ε s z))
      (Icc 0 U) := by
  have hc := on_flight ((h.ratio_cont hn.continuous).mul hp.continuous.continuousOn) ε z
  refine ((h.integrable z.1 z.2).mul_continuousOn hc isCompact_Icc).congr ?_
  filter_upwards with s
  simp only [Pi.mul_apply,Function.uncurry,source,flight]
  ring

/-- The time-interval weak equation with controlled test and
normalisation. The product rule is needed only off the exceptional time. -/
theorem balance (h : MildData ε T U B F) (hn : Bounded Γ γ)
    (hp : Probe ε p q) :
    Balance 0 U (fun t z => normalized Γ F t z * p t z)
      (fun t z => normalized Γ F t z * q t z + (ε^2)⁻¹ * source γ F t z * p t z) := by
  obtain ⟨hr,hw⟩ := h.probe_int hn hp
  refine Balance.of_flight (ε := ε) h.focus h.endpoint hr (hw.add (h.source_probe hn hp))
    (fun z => on_flight ((h.normalized_cont hn).mul hp.continuous.continuousOn) ε z)
    (fun z => ?_) (fun z t ht => ?_)
  · have hc := on_flight ((h.normalized_cont hn).mul hp.derivative_cont.continuousOn) ε z
    exact hc.integrableOn_Icc.add (h.flight_source hn hp z)
  · have hd := (h.derivative hn z ht).mul (hp.derivative t z).hasDerivWithinAt
    rwa [add_comm] at hd

/-- The kinetic identity for every admissible normalising function
and every compactly supported C¹ test. -/
theorem kinetic (h : MildData ε T U B F) (hn : Normalizer Γ γ)
    {φ : ℝ × Phase → ℝ} (hφ : Test φ) : Kinetic ε 0 U Γ γ F φ :=
  h.balance hn.bounded (hφ.kinetic ε)

/-- Local integrability in the formulation of Definition 2.1 of GSR. -/
theorem source_local (h : MildData ε T U B F) (hn : Normalizer Γ γ) (K : Set Phase) :
    Integrable (Function.uncurry (source γ F))
      ((volume.restrict (Icc 0 U)).prod ((volume.prod volume).restrict K)) :=
  (h.source_int hn.bounded).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)

end MildData

end BoltzmannBlowup.Fluid.Renormalized
