module

public import BoltzmannBlowup.Fluid.HeatExpansion.Bounds

/-!
# The corrected profile for transported temperature

This is the expansion step in §2 (`sec:regular`, `eq:approx`).
`corrected` supplies a comparison profile and an order-ε residual
outside the explicit collision terms. The estimates continue to
hold for every positive ε at most one and every amplitude of absolute
value at most one, independently of the preparation interval.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal

open Expansion Energy

variable {S : ℝ} {U : Field} {p θ : ℝ → Vel → ℝ}

/-- The controlled profile works throughout the unit interval of amplitudes. -/
theorem corrected_uniform (hS : 0 ≤ S) (hu : HydroSolution S U p) (h : Heat S U θ) :
    ∃ B V : ℝ, 0 ≤ B ∧ 0 ≤ V ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ a : ℝ, |a| ≤ 1 →
      let A := Profile.approximation ε S U p θ a
      Approximation ε S B V (V * ε^2) A ∧
      SmallInitial (V * ε^2) (A 0) (leading U θ a 0) ∧
      ∀ t ∈ Icc 0 S, ∀ x, SquareBound volume
        (fun v => A t x v - leading U θ a t x v) (V * ε^2) := by
  obtain ⟨H,hb⟩ := Profile.bounds hu h
  have hH := hb.nonneg
  refine ⟨4*H,correctionBound H,by positivity,
    (show 0 ≤ 10*H by positivity).trans (correctionBound_ge hH),?_⟩
  intro ε he a ha
  let α : Amplitude := ⟨a,ha⟩
  exact ⟨hb.equation hu h he.1 he.2 α,hb.initial hS ε α,fun _ ht => hb.slice ε α ht⟩

/-- Existence of a corrected profile for the exact heat evolution in (2.1). -/
theorem corrected (hS : 0 < S) (hu : HydroSolution S U p) (h : Heat S U θ) :
    ∃ B V : ℝ, 0 ≤ B ∧ 0 ≤ V ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), Corrected ε S B V U θ := by
  obtain ⟨B,V,hB,hV,hc⟩ := corrected_uniform hS.le hu h
  refine ⟨B,V,hB,hV,?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε he
  intro a ha
  obtain ⟨hq,hi,hs⟩ := hc ε he a (amplitude_small he.1 he.2 ha).1
  exact ⟨_,hq,hi,fun t ht x => ⟨(hs t ht x).int,(hs t ht x).le⟩⟩

end BoltzmannBlowup.Fluid.Thermal
