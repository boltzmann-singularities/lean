module

public import BoltzmannBlowup.Fluid.GaussianPulse.Construction.Stage

/-!
# One sequence for the literal Gaussian construction

The common parabolic diagonal of Theorem 1 and Remark 2 preserves the
coefficients of (3.4) (`eq:pulse`) and works for both density exponents.
The packet sequence may be selected before the parabolic scales.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

variable {T : ℝ} {u w : Field}

/-- One decreasing sequence for a given choice of temperature seed and
packet approximants. There is no need to choose separate packets for the
bounded and concentrating branches. -/
theorem selection_with {ψ : Vel → ℝ} {P : Packets} (hT : 0 < T) (hu : NS T u)
    (hw : Profile T w) (hψ : Thermal.Seed ψ) (hP : Slow P) (hp : Tracks T w P) :
    ∃ e, Selection e T u w ∧ ∀ n, ∃ G, AtScale (e n) T u w ψ P n G := by
  obtain ⟨e,he,hm,hl,h⟩ :=
    decreasing_selection (eventual_scale hT hu hw hψ hP hp)
  exact ⟨e,⟨he,hm,hl,ψ,hψ,P,hp,hP,h⟩,h⟩

/-- Alternative diagonal extraction using the Gaussian pulse with the
radial lift for separated fields. The theorem `exact_construction` uses
the transverse plane formula as well. -/
theorem selection (hT : 0 < T) (hu : NS T u) (hw : Profile T w) :
    ∃ e, Selection e T u w := by
  obtain ⟨_,hψ⟩ := Thermal.seed_exists
  obtain ⟨_,hp,hP⟩ := exists_slow_packets Lift.approximation hT hw
  obtain ⟨e,he,_⟩ := selection_with hT hu hw hψ hP hp
  exact ⟨e,he⟩

end BoltzmannBlowup.Fluid.GaussianPulse
