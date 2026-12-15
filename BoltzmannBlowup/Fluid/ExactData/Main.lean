module

public import BoltzmannBlowup.Fluid.ExactData.Small
public import BoltzmannBlowup.Fluid.ExactData.Positive
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Exact initial Maxwellian for the thermal approximation

The data in §2 (`eq:approx`) have all phase derivatives with rapid
decay, satisfy a uniform lower Maxwellian bound and differ from the
leading mode by O(ε) in the spatial Sobolev norm with values in
velocity L². These properties hold simultaneously over the full
amplitude interval.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Thermal

/-- Preparation from any compact smooth velocity and scalar field. -/
theorem prepare {u : Vel → Vel} {ψ : Vel → ℝ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (hp : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), PositiveData ε (datum ε u ψ) ∧
      ∀ a ∈ Regular.parameters ε, SmallInitial (D * ε^2) (datum ε u ψ a)
        (fun x v => sqrtM v * Expansion.lead (u x) (a*ψ x) v) := by
  obtain ⟨r,χ,hw⟩ := ExactData.window_exists hc hk hp.continuous
  obtain ⟨F,hF⟩ := hw.extension hu hp
  obtain ⟨D,hD,hd⟩ := hF.small_initial
  refine ⟨D,hD,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hw.pos)] with ε hε he hr
  exact ⟨hw.positive_data hu hp hF hε he.le hr.le,
    fun a ha => hd ε a hε hr.le (ExactData.amplitude he.le ha)⟩

variable {S : ℝ} {U : Field} {p θ : ℝ → Vel → ℝ}

/-- Exact initial preparation for the viscosity-two fluid and transported
heat profile of §2, with a common squared-error bound. -/
theorem maxwell_data (hS : 0 < S) (hu : HydroSolution S U p) (h : Heat S U θ) (hp : Seed (θ 0)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), PositiveData ε (datum ε (U 0) (θ 0)) ∧
    ∀ a ∈ Regular.parameters ε, SmallInitial (D * ε^2) (datum ε (U 0) (θ 0) a) (leading U θ a 0) := by
  have ht : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl,hS.le⟩
  have hs : ContDiff ℝ ∞ (U 0) :=
    (contDiff_piLp 2).mpr fun i => (hu.velocity i).smooth 0 ht
  exact prepare hs hu.compact (h.smooth 0 ht) hp.compact

end BoltzmannBlowup.Fluid.Thermal
