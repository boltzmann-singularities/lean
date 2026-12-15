module

public import BoltzmannBlowup.Fluid.Regular.Basic
public import Mathlib.Data.Set.Finite.List

/-!
# Approximate fluctuations and the energy comparison

In §2, `sec:regular` and `eq:approx`, the comparison uses finitely many
spatial derivatives with values in velocity L². We use six derivatives
so that the product rule always puts at most three derivatives on one
of the factors. The microscopic residual is retained in collision form,
which allows an energy argument without a spectral gap.

The interface consists of `Controlled`, `Approximation`, `InitialError`
and `Comparison`. All energy bounds refer to **squared** L² norms.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.Energy

open Regular

/-- Squared spatial derivative density on phase space. -/
def jetSquare (l : List (Fin 3)) (f : Vel → Vel → ℝ) (z : Phase) : ℝ :=
  xJet l f z.1 z.2 ^ 2

/-- An L² bound and the regularity used to justify differentiation.
The auxiliary uniform bound need not be small or independent of the parameters. -/
structure Controlled (S : ℝ) (f : Gas) (B : ℝ) : Prop where
  /-- Spatial smoothness of the slices. -/
  smooth : ∀ t ∈ Icc 0 S, ∀ v, ContDiff ℝ ∞ (fun x => f t x v)
  /-- Continuity on the full strip. -/
  xcont : ∀ l : List (Fin 3), l.length ≤ 6 →
    ContinuousOn (fun p : ℝ × Phase => xJet l (f p.1) p.2.1 p.2.2) (Icc 0 S ×ˢ univ)
  /-- Uniform bounds to pass derivatives through velocity integrals. -/
  bound : ∀ l : List (Fin 3), l.length ≤ 6 → ∃ K : ℝ, 0 ≤ K ∧
    ∀ t ∈ Icc 0 S, ∀ x v, |xJet l (f t) x v| ≤ K
  /-- Velocity L² integrability at each point. -/
  slice : ∀ l : List (Fin 3), l.length ≤ 6 → ∀ t ∈ Icc 0 S, ∀ x,
    Integrable (fun v => xJet l (f t) x v ^ 2)
  /-- Uniform bound on each squared phase L² norm. -/
  phase : ∀ l : List (Fin 3), l.length ≤ 6 → ∀ t ∈ Icc 0 S,
    Integrable (jetSquare l (f t)) ∧ (∫ z, jetSquare l (f t) z) ≤ B

/-- Equation for a comparison profile with three auxiliary coefficients
representing a microscopic error, and a remaining small residual. -/
def Approximation (ε S U V W : ℝ) (A : Gas) : Prop :=
  Controlled S A U ∧ ∃ f₁ f₂ f₃ r : Gas,
    Controlled S f₁ V ∧ Controlled S f₂ V ∧ Controlled S f₃ V ∧ Controlled S r W ∧
    ∀ t ∈ Icc 0 S, ∀ y v, HasDerivWithinAt (fun s => A s (freeX ε s y v) v)
      (ε⁻¹ * Γ (A t (freeX ε t y v)) (A t (freeX ε t y v)) v +
        2 * ε⁻¹ ^ 2 * Γ sqrtM (A t (freeX ε t y v)) v +
        Γ sqrtM (f₁ t (freeX ε t y v)) v +
        Γ (f₂ t (freeX ε t y v)) (f₃ t (freeX ε t y v)) v +
        r t (freeX ε t y v) v) (Icc 0 S) t

/-- Size of the initial difference, with one bound for each spatial derivative. -/
def InitialError (D : ℝ) (g₀ A₀ : Vel → Vel → ℝ) : Prop :=
  ∀ l : List (Fin 3), l.length ≤ 6 →
    (∫ z, jetSquare l (fun x v => g₀ x v - A₀ x v) z) ≤ D

/-- A priori comparison on every closed subinterval of the construction.
The growth constant is uniform in the bounds on the residuals. -/
def Comparison (T U C : ℝ) : Prop :=
  ∀ {ε S V W D : ℝ} {g A : Gas}, 0 < ε → 0 ≤ S → S ≤ T → 0 ≤ V → 0 ≤ W → 0 ≤ D →
    Fluctuation ε S g → Approximation ε S U V W A → InitialError D (g 0) (A 0) →
    C * (D + ε ^ 2 * (V + V ^ 2) + W) ≤ 1 / 2 →
    ∀ t ∈ Icc 0 S, ∀ x,
      (∫ v, (g t x v - A t x v) ^ 2) ≤ C * (D + ε ^ 2 * (V + V ^ 2) + W) ∧
      (∫ v, g t x v ^ 2) ≤ C

end BoltzmannBlowup.Fluid.Energy
