module

public import Boltzmann.Limit.Pointwise
public import Boltzmann.Uniqueness.Original

/-!
# The Eulerian equation in the original scattering variables

Theorems `FocusingSolution.eulerian` and `FocusingSolution.eulerian_focus`
write `eq:boltz` (1.1) in the variables of §1. In (C) the scattering
integral is absolutely convergent with no angular restriction. In (N)
each integral with θ ≥ b is absolutely convergent, and its limit gives
the time derivative plus the derivative in position in direction v.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Filter Topology
open scoped Real

variable {p γ s ε δ c C t : ℝ} {N : Bool} {L : AngularLaw s N}
variable {f : Gas} {A : ℕ → ℝ} {x v : Vel}

/-- The collision value using only the original scattering integral,
with the prescription of §1 in each of the two angular regimes. -/
def ScatteringValue (γ : ℝ) {s : ℝ} {N : Bool} (L : AngularLaw s N)
    (g : Vel → ℝ) (v : Vel) (q : ℝ) : Prop :=
  if N then
    (∀ b ∈ Ioc (0 : ℝ) (π / 2),
      FiniteScattering (fun r => r ^ γ) (L.truncatedAngle b) g g v) ∧
    Tendsto (fun b => scatteringIntegral (fun r => r ^ γ) (L.truncatedAngle b) g g v)
      (𝓝[>] 0) (𝓝 q)
  else
    FiniteScattering (fun r => r ^ γ) L.μ g g v ∧
    scatteringIntegral (fun r => r ^ γ) L.μ g g v = q

/-- The characteristic formulation implies the original scattering
prescription for a profile with the prescribed velocity tail. -/
theorem ClassicalAt.scatteringValue (h : ClassicalAt γ L.μ f 2 t x v)
    (hp : Parameters p γ s N) {D : ℝ} (hg : Uniqueness.Profile p t x D (f t x)) :
    ScatteringValue γ L (f t x) v (Boltzmann.collision γ L.μ (f t x) (f t x) v) := by
  cases N with
  | true =>
    refine ⟨?_, h.collision.tendsto_angle⟩
    intro b hb
    rw [L.truncatedAngle_eq hb]
    exact h.collision.1 _ (rho_mem hb).1
  | false =>
    have ha := hg.finite (μ := L.μ) hg hp v
    exact ⟨ha, (scatteringIntegral_eq_carleman (by fun_prop) hg.continuous.measurable
      hg.continuous.measurable ha).trans (carleman_power _ _ _ _ _)⟩

private theorem velocity_profile (h : FocusingSolution p γ s L ε δ c C A f)
    (hε : 0 < ε) (ht : t ∈ Icc (0 : ℝ) 2) (x : Vel) :
    Uniqueness.Profile p t x |A 0 * ε| (f t x) := by
  refine ⟨abs_nonneg _, Uniqueness.OnSlab.velocity h.solves.continuous ht x, ?_⟩
  intro w
  have hb := (h.approximation.bounds hε (Nat.zero_le _) 0 ht x w).1
  simp only [phaseD, slabD_zero, norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (W_pos _ _ _ _).le)

/-- Equation (1.1) away from the focus, with one-sided derivatives at
the two endpoints. The right hand side is evaluated in scattering
coordinates without using any Carleman formula in the statement. -/
theorem FocusingSolution.eulerian (h : FocusingSolution p γ s L ε δ c C A f)
    (hp : Parameters p γ s N) (hε : 0 < ε) (ht : t ∈ Icc (0 : ℝ) 2)
    (ht' : t ≠ 1) (x v : Vel) :
    ScatteringValue γ L (f t x) v
      (derivWithin (fun a => f a x v) (Icc 0 2) t + fderiv ℝ (fun y => f t y v) x v) := by
  have he := h.pointwise ht ht' x v
  rw [slabD, iteratedDerivWithin_one] at he
  rw [he]
  exact (h.solves.classical t ht ht' x v).scatteringValue hp (velocity_profile h hε ht x)

/-- Equation (1.1) at time one if the regularity order is positive. -/
theorem FocusingSolution.eulerian_focus (h : FocusingSolution p γ s L ε δ c C A f)
    (hp : Parameters p γ s N) (ha : Additional p γ s L ε f)
    (hε : 0 < ε) (hk : 1 ≤ k p γ s) (x v : Vel) :
    ScatteringValue γ L (f 1 x) v
      (deriv (fun a => f a x v) 1 + fderiv ℝ (fun y => f 1 y v) x v) := by
  have he := h.pointwise_focus ha hk x v
  rw [timeD, iteratedDeriv_one] at he
  rw [he]
  exact (ha.through hk x v).scatteringValue hp (velocity_profile h hε (by norm_num) x)

end Boltzmann
