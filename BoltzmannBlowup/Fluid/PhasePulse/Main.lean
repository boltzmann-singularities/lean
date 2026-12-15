module

public import BoltzmannBlowup.Fluid.PhasePulse.Sums
public import BoltzmannBlowup.Fluid.PhasePulse.Improved
public import BoltzmannBlowup.Fluid.Pulse.Main

/-!
# Full phase estimates for the prescribed free pulses

This supplies all the bounds of `eq:data` (3.6) in §3 for the same
packets as `eq:pulse` (3.4), including the six coordinate derivatives
and every fixed 0 < η < 1/130 in the bounded case. The single tolerance
bounds the sum of the two weighted integrals. The estimates hold on
the closed time interval and for every upper truncation.
`eventually_data` and `eventually_output` give smallness as the lower
cutoff tends to infinity. `exists_output` pairs these bounds with
`Pulse.Output` and `exists_family` chooses the packets before the
tolerances and velocity exponents.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.PhasePulse

open Pulse

/-- Full data estimates in `eq:data` and the following paragraph.
The inherited pointwise and weighted estimates use the Euclidean
length of the six-component gradient. -/
structure Data (ε T δ η : ℝ) (bounded : Bool) (H : Gas) : Prop
    extends GradientBounds ε T δ H where
  /-- Smoothness justifies all classical phase derivatives. -/
  smooth : ∀ t, ContDiff ℝ ∞ (Function.uncurry (H t))
  /-- Value estimate with velocity order p. -/
  value : ∀ t x v, |H t x v| ≤ δ * narrow ε T decayP t x v
  /-- The stronger integrable velocity order for the bounded case. -/
  improved : bounded = true → ∀ t x v, |H t x v| ≤ δ * narrow ε T (3+η) t x v
  /-- Integrability of the weighted value. -/
  second : ∀ t, Integrable (phaseWeight 2 (H t)) (volume.prod volume)
  /-- The two weighted phase norms are small together. -/
  total : ∀ t ∈ Icc 0 T, phaseNorm 2 (H t) + phaseNorm (7/4) (gradient H t) ≤ δ

variable {ε T δ η : ℝ} {H : Gas} {S : Packets} {u : Field} {b : Bool}

private theorem data_of_bounds (hδ : 0 < δ) (hb : Bounds ε T (δ/2) b H)
    (hg : GradientBounds ε T (δ/2) H)
    (hi : b = true → ∀ t x v, |H t x v| ≤ δ * narrow ε T (3+η) t x v) :
    Data ε T δ η b H := by
  have hle : δ/2 ≤ δ := half_le_self hδ.le
  refine ⟨⟨?_, ?_⟩, hb.smooth, ?_, hi, fun t => (hb.moment t).1, ?_⟩
  · exact fun t ht x v => (hg.pointwise t ht x v).trans
      (mul_le_mul_of_nonneg_right hle (narrow_pos _ _ _ _ _ _).le)
  · exact fun t ht => ⟨(hg.moment t ht).1, (hg.moment t ht).2.trans hle⟩
  · intro t x v
    rw [abs_of_nonneg (hb.nonneg t x v)]
    exact (hb.value t x v).trans (mul_le_mul_of_nonneg_right hle (narrow_pos _ _ _ _ _ _).le)
  · exact fun t ht => (add_le_add (hb.moment t).2 (hg.moment t ht).2).trans_eq (add_halves _)

/-- Uniform o(1) in `eq:data` as the lower index tends to infinity
for any packet family, simultaneously for every upper truncation. -/
theorem eventually_data (S : Packets) (hε : 0 < ε) (hT : 0 ≤ T) (b : Bool)
    (hη : 0 < η) (hη' : η < 1/130) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, Data ε T δ η b (pulse ε T S (densityPower b) N) ∧
      ∀ J, Data ε T δ η b (cut ε T S (densityPower b) N J) := by
  have hhalf := half_pos hδ
  filter_upwards [S.ready_from, S.cut_bounds hε T b hhalf,
    eventually_gradient S hε hT (densityPower_lower b) (densityPower_upper b) hhalf,
    eventually_improved S hε T hη hη' hδ] with N hN hb hg hi
  refine ⟨data_of_bounds hδ (hN.pulse_bounds hε hb) hg.1 ?_,
    fun J => data_of_bounds hδ (hb J) (hg.2 J) ?_⟩
  · rintro rfl
    exact hi.1
  · rintro rfl
    exact hi.2 J

/-- Every sufficiently late starting shell supplies the prescribed
current, density behaviour and all the estimates of (3.6). -/
theorem eventually_output (hS : Tracks T u S) (hε : 0 < ε) (hT : 0 < T)
    (hu : Profile T u) (b : Bool) (hη : 0 < η) (hη' : η < 1/130) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, Output ε T u b δ (pulse ε T S (densityPower b) N) ∧
      Data ε T δ η b (pulse ε T S (densityPower b) N) ∧
      ∀ J, Data ε T δ η b (cut ε T S (densityPower b) N J) :=
  (hS.output hε hT hu b hδ).and (eventually_data S hε hT.le b hη hη' hδ)

/-- The same packets work at every fixed positive ε, for both density
behaviours and every admissible velocity improvement and tolerance. -/
theorem exists_family (hT : 0 < T) (hu : Profile T u) :
    ∃ S : Packets, Tracks T u S ∧ ∀ ε > (0:ℝ), ∀ b : Bool,
      ∀ η ∈ Ioo (0:ℝ) (1/130), ∀ δ > (0:ℝ), ∀ᶠ N in atTop,
        Output ε T u b δ (pulse ε T S (densityPower b) N) ∧
        Data ε T δ η b (pulse ε T S (densityPower b) N) ∧
        ∀ J, Data ε T δ η b (cut ε T S (densityPower b) N J) := by
  obtain ⟨S,hS⟩ := Pulse.exists_packets Lift.approximation hT hu
  exact ⟨S,hS,fun _ hε b _ hη _ hδ => eventually_output hS hε hT hu b hη.1 hη.2 hδ⟩

/-- The prescribed free pulse with the original output contract and
the full phase estimates, including the weighted Euclidean gradient. -/
theorem exists_output (hε : 0 < ε) (hT : 0 < T) (hu : Profile T u) (b : Bool)
    (hη : 0 < η) (hη' : η < 1/130) (hδ : 0 < δ) :
    ∃ H, Output ε T u b δ H ∧ Data ε T δ η b H := by
  obtain ⟨S,_,h⟩ := exists_family hT hu
  obtain ⟨N,hN,hdata,_⟩ := (h ε hε b η ⟨hη,hη'⟩ δ hδ).exists
  exact ⟨pulse ε T S (densityPower b) N,hN,hdata⟩

end BoltzmannBlowup.Fluid.PhasePulse
