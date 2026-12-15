module

public import BoltzmannBlowup.Conventions

/-!
# Supremum moments for Remark 3

The two sides of `eq:moment` in `rem:schwartz` use ordinary pointwise
suprema, followed by integration in velocity. The nonnegative extended
values retain the possibility of a divergent moment. The suprema are
Borel for continuous velocity slices by lower semicontinuity.

Main declarations `spaceSup`, `futureSup` and `supMoment`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoltzmannBlowup

/-- Pointwise supremum in position for the nonnegative datum in `eq:moment`. -/
def spaceSup (g : Vel → Vel → ℝ) (v : Vel) : ℝ≥0∞ :=
  ⨆ x : Vel, ENNReal.ofReal (g x v)

/-- Pointwise supremum in nonnegative time and position in `eq:moment`. -/
def futureSup (f : Gas) (v : Vel) : ℝ≥0∞ :=
  ⨆ t : Ici (0 : ℝ), spaceSup (f t) v

/-- Extended moment with the weight V^γ in `eq:moment`. -/
def supMoment (k : Kernel) (F : Vel → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (bracket v ^ k.γ) * F v

/-- Each value at a given velocity is bounded by its spatial supremum. -/
theorem le_spaceSup (g : Vel → Vel → ℝ) (x v : Vel) :
    ENNReal.ofReal (g x v) ≤ spaceSup g v :=
  le_iSup (fun y => ENNReal.ofReal (g y v)) x

/-- The supremum over all future times bounds every value on the half-line. -/
theorem le_futureSup (f : Gas) {t : ℝ} (ht : 0 ≤ t) (x v : Vel) :
    ENNReal.ofReal (f t x v) ≤ futureSup f v :=
  (le_spaceSup (f t) x v).trans
    (le_iSup (fun u : Ici (0 : ℝ) => spaceSup (f u) v) ⟨t,ht⟩)

/-- The spatial supremum is lower semicontinuous for continuous velocity slices. -/
theorem spaceSup_lowerSemicontinuous {g : Vel → Vel → ℝ} (hg : ∀ x, Continuous (g x)) :
    LowerSemicontinuous (spaceSup g) :=
  lowerSemicontinuous_iSup fun x => (ENNReal.continuous_ofReal.comp (hg x)).lowerSemicontinuous

/-- A continuous datum has a Borel spatial supremum. -/
theorem spaceSup_measurable {g : Vel → Vel → ℝ} (hg : ∀ x, Continuous (g x)) :
    Measurable (spaceSup g) :=
  (spaceSup_lowerSemicontinuous hg).measurable

/-- The full supremum on the half-line is Borel by lower semicontinuity. -/
theorem futureSup_measurable {f : Gas} (hf : ∀ t ≥ 0, ∀ x, Continuous (f t x)) :
    Measurable (futureSup f) := by
  have hl : LowerSemicontinuous (futureSup f) :=
    lowerSemicontinuous_iSup fun t => spaceSup_lowerSemicontinuous (hf t t.property)
  exact hl.measurable

end BoltzmannBlowup
