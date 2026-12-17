module

public import Boltzmann.Theorem.Focus
public import Boltzmann.Construction.Family
public import Boltzmann.Data.Conclusions
public import Boltzmann.Fast.Regularity
public import Boltzmann.Angular.Weak.Main
public import Boltzmann.Limit.Weight

/-!
# Solutions and their estimates from the uniform construction

An arbitrary index labels free families, including both the untruncated
and truncated data from the paper. We retain an actual regularised
sequence with uniform estimates for every member of the family. This
permits a single smallness threshold for every differential order.

Proposition 3 (`prop:uniform`). See `Constructed.conservative` and `Constructed.regularity`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Set Filter MeasureTheory
open scoped ContDiff

/-- The limit of a family of regularised solutions of the Boltzmann equation. -/
structure Constructed (p γ s : ℝ) {N : Bool} (L : AngularLaw s N)
    {α : Type*} (ε : α → ℝ) (G : α → Gas) (F : α → ℕ → Gas) (φ : α → ℕ → ℕ)
    (f : α → Gas) : Prop where
  /-- Admissible parameters from Theorem 1. -/
  params : Parameters p γ s N
  /-- All amplitudes are positive and at most one. -/
  small : ∀ a, ε a ∈ Ioc (0 : ℝ) 1
  /-- Smooth free evolution. -/
  smooth : ∀ a, ContDiff ℝ ∞ (Fast.jointGas (G a))
  /-- Invariance of the reference family along free lines. -/
  flow : ∀ a t y v, G a t (y + t • v) v = G a 0 y v
  /-- The approximating equations use positive regularisation indices. -/
  equations : ∀ a i, Regularized p (radialApprox γ (↑(i+1 : ℕ)))
    (L.μn (i+1)) (G a 0) 2 (F a i)
  /-- Uniform commuted bounds including the transported derivative. -/
  uniform : UniformWords p (eta p γ s) (fun a : α × ℕ => ε a.1)
    (fun a => F a.1 a.2) (collisionWeight p γ s L)
  /-- Subsequence limits for every outer parameter. -/
  limit : UniformPhaseLimit p ε F G φ f

variable {p γ s ε₀ : ℝ} {N : Bool} {L : AngularLaw s N} {U : WordConstants}
  {α : Type*} {ε : α → ℝ} {G f : α → Gas} {F : α → ℕ → Gas} {φ : α → ℕ → ℕ}

/-- Existence, compactness and construction of the limit. -/
theorem UniformEstimates.construct (hu : UniformEstimates p γ s L U ε₀)
    (hp : Parameters p γ s N) (hε : ∀ a, ε a ∈ Ioc (0 : ℝ) 1) (hs : ∀ a, ε a ≤ ε₀)
    (hg : ∀ a, WeightedData p (ε a) U (G a 0))
    (hsmooth : ∀ a, ContDiff ℝ ∞ (Fast.jointGas (G a)))
    (hfree : ∀ a t y v, G a t (y + t • v) v = G a 0 y v) :
    ∃ F φ f, Constructed p γ s L ε G F φ f := by
  obtain ⟨A, ha, hw⟩ := hu.sequence hp (fun a => (hε a).1) hs hg
  have hG (a : α) (t : ℝ) : ContDiff ℝ ∞ (fun z : Vel × Vel => G a t z.1 z.2) :=
    (hsmooth a).comp (show ContDiff ℝ ∞ (fun z : Vel × Vel => (t,z)) by fun_prop)
  obtain ⟨ψ, g, h⟩ := hw.compactness (by linarith [hp.p_gt]) (transportWeight_collisionWeight hp L)
    (fun a => (hε a).1) hG hfree (fun a i => funext fun x => funext ((ha a i).initial x))
    (fun a i => (ha a i).nonneg)
  exact ⟨A, ψ, g, hp, hε, hsmooth, hfree, ha, hw, h⟩

namespace Constructed

variable (h : Constructed p γ s L ε G F φ f)
include h

/-- Positivity of each amplitude. -/
theorem pos (a : α) : 0 < ε a := (h.small a).1

/-- Uniform upper bound on amplitudes. -/
theorem le_one (a : α) : ε a ≤ 1 := (h.small a).2

/-- Passage to the original scattering equation and to the integral
equation along characteristics. -/
theorem solution (a : α) :
    Solves γ L.μ (G a 0) (f a) ∧ CharacteristicIdentity (f a) (source γ L.μ (f a)) :=
  h.limit.solves h.params L (fun a => (h.pos a).le) (tendsto_add_atTop_nat 1)
    Nat.succ_pos (transportWeight_collisionWeight h.params L) h.uniform h.equations a

/-- The equation in the sense of Theorem 1. -/
theorem solves (a : α) : Solves γ L.μ (G a 0) (f a) := (h.solution a).1

/-- The symmetric weak form from §5. -/
theorem symmetric (a : α) : SymmetricDistributional γ L.μ (f a) :=
  (h.solves a).symmetric h.params (fun a => (h.pos a).le) h.limit.wordEstimates

/-- Classical validity also at the focusing time in the differentiable range. -/
theorem through (a : α) (hk : 1 ≤ k p γ s) (x v : Vel) :
    ClassicalAt γ L.μ (f a) 2 1 x v :=
  h.limit.classical_through h.params L h.pos a (h.solution a).2 hk x v

/-- Section 6 for all small members of the family, including arbitrary truncations. -/
theorem unique :
    ∃ r : ℝ, 0 < r ∧ ∀ a, ε a ≤ r → UniqueSolution p γ L.μ N (G a 0) (f a) :=
  unique_of_wordEstimates h.params h.pos h.limit.wordEstimates h.solves

/-- Conservation at every time on the closed slab. -/
theorem conservative (a : α) : Conservative (f a) :=
  h.limit.conservative h.params L h.pos h.le_one Nat.succ_pos h.uniform h.equations a

/-- The two mixed-derivative estimates with strictly positive constants
chosen uniformly over all parameters of the family. -/
theorem regularity :
    (∀ a, PhaseRegular (k p γ s) (f a)) ∧
    ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧
      ∀ a, Approximation p (ε a) (k p γ s) C (f a) (G a) := by
  obtain ⟨hr, A, ha⟩ := Fast.regularity h.params L h.small h.limit.regular h.solves
    h.smooth h.flow h.limit.words h.limit.error
  refine ⟨hr, fun j => |A j| + 1, fun _ => by positivity, ?_⟩
  intro a i hi j t ht x v
  refine (ha a i hi j t ht x v).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
      (h.pos _).le) (pow_nonneg (bracket_pos _).le _)) (W_pos _ _ _ _).le

end Constructed
end Boltzmann
