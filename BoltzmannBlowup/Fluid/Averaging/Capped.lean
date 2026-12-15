module

public import BoltzmannBlowup.Fluid.Averaging.Finite
public import BoltzmannBlowup.Fluid.Averaging.CappedFlow

/-!
# Averaging bounded normalizations of the approximants

Remark 4 in `sec:conclude`. The local integral estimate on the absolute
logarithmic source gives short-flight control, hence compactness of all
the finitely many velocity tests used to compare the capped gains.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Averaging

variable {ε B : ℝ} {f : Vel → Vel → ℝ} {a : ℕ → ℝ} {F : ℕ → Gas}

/-- Each fixed positive truncation level yields a family to which both single and
simultaneous compactness of averages apply. -/
theorem capped_family (ha : Global.Approximation ε f a F) (hB : 0 < B)
    (hL : ∀ U R : ℝ, 0 < U → 0 < R → ∃ C > (0 : ℝ), ∀ i,
      (∫ z, Global.logBall R (a i) (F i z.1 z.2) ∂box U R) ≤ C) :
    FlightFamily (fun _ => ε) (fun i t x v => Renormalized.trunc B (F i t x v)) := by
  have hε := ha.knudsen
  refine FlightFamily.of_source (H := fun i => majorant ε (a i) B (F i))
    ⟨ε, hε, fun _ => ⟨hε.le, le_rfl⟩⟩ (fun i => trunc_joint (ha.solution i) hB) ?_
    (fun i => majorant_joint (ha.solution i) B) ?_ ?_
    (fun i _ hs => trunc_flight (ha.solution i) hB hs)
  · intro U R _ _
    refine ⟨B, hB, fun i t ht x v _ _ => ?_⟩
    obtain ⟨h₁, h₂, _⟩ := Renormalized.trunc_bounds hB ((ha.solution i).positive t ht.1 x v).le
    rwa [abs_of_nonneg h₁]
  · intro i t ht x v
    exact mul_nonneg (by positivity)
      (Global.logCost_nonneg (fun y => ((ha.solution i).positive t ht x y).le) _ v)
  · intro U R hU hR
    obtain ⟨C, hC, hc⟩ := hL U R hU hR
    refine ⟨(B + 1) / ε * C, by positivity, fun i => ?_⟩
    let W := fun t x => Global.logCost (a i) (F i t x)
    have hi := field_integrable (Global.logCost_joint (ha.solution i)) U R
    change (∫ p, (B + 1) / ε * field W p ∂phaseBox U R) ≤ _
    rw [integral_const_mul, integral_prod _ hi]
    exact mul_le_mul_of_nonneg_left (hc i) (by positivity)

end BoltzmannBlowup.Fluid.Averaging
