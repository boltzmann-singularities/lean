module

public import BoltzmannBlowup.Fluid.HeatExpansion.Bounds
public import BoltzmannBlowup.Fluid.HeatExpansion.Source

/-!
# Uniform estimates for both residuals

The coefficients and residuals of the expansion in §2
(`sec:regular`, `eq:approx`) obey a common squared Sobolev bound.
The estimate in `uniform` uses six spatial derivatives, including
the required first and second derivatives. The leading residual and
all its spatial derivatives have vanishing hydrodynamic projection.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal.Profile

open Expansion Energy BoltzmannBlowup.Fluid.Regular

variable {S : ℝ} {U : Field} {p θ : ℝ → Vel → ℝ}

/-- Uniform control and collision orthogonality of the entire leading defect. -/
theorem leading_defect (hu : HydroSolution S U p) (h : Heat S U θ) :
    MicroFamily S (fun a : Amplitude => fun t x => (value S U p θ a.val t x).residualZero) := by
  have hf := family hu h
  have hs := MicroFamily.linear (hf.preimage.scale (-2))
  have hb := (MicroFamily.gamma hf.jet.zeroth hf.first).scale (-2)
  refine (hs.add hb).congr fun a t ht x v => ?_
  let P := value S U p θ a.val t x
  change Γ sqrtM P.source₁ v + -2 * Γ P.g₀ P.g₁ v = P.residualZero v
  have hp : P.Compatible := compatible hu h a.val ht x
  rw [Point.residualZero,hp.second_balance]
  ring

/-- Uniform control of the coefficient of ε in the defect. -/
theorem next_defect (hu : HydroSolution S U p) (h : Heat S U θ) :
    ∃ B, 0 ≤ B ∧ ∀ a : Amplitude,
      Controlled S (fun t x => (value S U p θ a.val t x).residualOne) B := by
  have hf := family hu h
  obtain ⟨A,hA,ha⟩ := hf.timeFirst.controlled
  obtain ⟨B,hB,hb⟩ := (MicroFamily.gamma hf.first hf.first).controlled
  exact ⟨2*(A+B),by positivity,fun a => (ha a).sub (hb a)⟩

/-- The two coefficients and both unscaled defects are uniformly bounded in
the differentiated space for every amplitude of absolute value at most one. -/
theorem uniform (hu : HydroSolution S U p) (h : Heat S U θ) :
    ∃ B, 0 ≤ B ∧ ∀ a : ℝ, |a| ≤ 1 →
      let P := value S U p θ a
      Controlled S (fun t x => (P t x).g₀) B ∧
      Controlled S (fun t x => (P t x).g₁) B ∧
      Controlled S (fun t x => (P t x).residualZero) B ∧
      Controlled S (fun t x => (P t x).residualOne) B ∧
      ∀ t ∈ Icc 0 S, ∀ l : List Idx, ∀ x,
        Spectral.P (xJet l (fun y => (P t y).residualZero) x) = 0 := by
  obtain ⟨H,hb⟩ := bounds hu h
  have hH := hb.nonneg
  have hr := leading_defect hu h
  obtain ⟨R,hR,h₀⟩ := hr.controlled
  obtain ⟨D,hD,h₁⟩ := next_defect hu h
  refine ⟨H+R+D,by positivity,fun a ha => ?_⟩
  let α : Amplitude := ⟨a,ha⟩
  refine ⟨(hb.zero α).widen ?_,(hb.first α).widen ?_,(h₀ α).widen ?_,(h₁ α).widen ?_,
    fun t ht l x => hr.projection α ht l x⟩
  all_goals linarith only [hH,hR,hD]

end BoltzmannBlowup.Fluid.Thermal.Profile
