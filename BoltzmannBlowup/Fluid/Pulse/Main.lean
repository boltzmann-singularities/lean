module

public import BoltzmannBlowup.Fluid.Lift.Main
public import BoltzmannBlowup.Fluid.Pulse.Data
public import BoltzmannBlowup.Fluid.Pulse.Matching
public import BoltzmannBlowup.Fluid.Pulse.DensityGradient
public import BoltzmannBlowup.Fluid.Pulse.Concentration
public import BoltzmannBlowup.Fluid.Pulse.Gap

/-!
# A free pulse matching any prescribed profile

Theorem `exists_output` realises the construction in `sec:inverse`,
including `eq:free` and `eq:data`, and gives the free density bounds
needed for `sec:conclude`. The common compact cutoff makes the series
locally finite for each velocity. It preserves the transport identity
and leaves all estimates uniform in the upper truncation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {ε T δ : ℝ} {u : Field} {S : Packets}

/-- Every sufficiently late starting shell gives all properties required of the pulse. -/
theorem Tracks.output (hS : Tracks T u S) (hε : 0 < ε) (hT : 0 < T)
    (hu : Profile T u) (bounded : Bool) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, Output ε T u bounded δ (pulse ε T S (densityPower bounded) N) := by
  have hl := densityPower_lower bounded
  have hd := densityPower_upper bounded
  filter_upwards [S.ready_from, S.cut_bounds hε T bounded hδ,
    hS.matching hε hT hu hl] with N hN hb hm
  have hj := hN.cut_derivatives hε hT hl hd
  refine ⟨hN.pulse_bounds hε hb, ?_, pulse_derivatives hε hj, hN.pulse_three hε T hl hd,
    fun _ ht => pulse_velocity hε ht S _ N,
    fun _ ht => hN.rho_pulse_smooth hε _ ht, hm.1, hm.2, ?_, ?_, ?_⟩
  · refine ⟨cut ε T S (densityPower bounded) N, hb,
      fun j => cut_compact hε T S _ _ j 0, ?_, fun _ hη => hN.cut_converges hε T hl hd hη, hj⟩
    exact fun j t x v => ⟨hN.cut_mono hε T hd (Nat.le_succ j) t x v, hN.cut_le hε T hd j t x v⟩
  · rintro rfl
    exact hN.concentration hε T
  · rintro rfl
    exact hN.density_gradient hε T
  · rintro rfl
    exact hN.gap hε T

/-- For each positive ε and tolerance there is a nonnegative free pulse
with the prescribed limiting current and either density behaviour. -/
theorem exists_output (hε : 0 < ε) (hT : 0 < T) (hu : Profile T u) (bounded : Bool)
    (hδ : 0 < δ) : ∃ H, Output ε T u bounded δ H := by
  obtain ⟨S,hS⟩ := exists_packets Lift.approximation hT hu
  obtain ⟨N,hN⟩ := (hS.output hε hT hu bounded hδ).exists
  exact ⟨_,hN⟩

end BoltzmannBlowup.Fluid.Pulse
