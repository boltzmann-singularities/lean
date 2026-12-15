module

public import BoltzmannBlowup.Regularity.FamilyPhysical
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.OfFn

/-!
# Uniform polynomial bounds for space-time partial derivatives

In §2.5 after (2.7), `eq:product`, the coefficients in the polynomial
growth estimate may depend on the slab and the order. There are only
finitely many lists of coordinate directions of a given length. In
`mixed_growth_order` the constant and polynomial degree are chosen
before the kernel, amplitude, solution and sequence of differentiations.
-/

@[expose] public section
noncomputable section

open Set

namespace BoltzmannBlowup.Regular

/-- The time direction and the three directions in each phase variable. -/
def spaceTimeAxis : Option (Fin 3 ⊕ Fin 3) → Point
  | none => (1,0,0)
  | some (.inl i) => (0,EuclideanSpace.single i 1,0)
  | some (.inr i) => (0,0,EuclideanSpace.single i 1)

/-- A common polynomial times Gaussian bounds every ordered mixed partial of
order `j`. This includes the one-sided derivatives at time zero. -/
theorem mixed_growth_order {T : ℝ} (h₀ : 0 < T) (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n : ℕ,
      ∀ k : Kernel, ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold →
      ∀ f : Gas, IsMildFixedPoint k d f →
      ∀ a : Fin j → Option (Fin 3 ⊕ Fin 3), ∀ p : Point, p.1 ∈ Icc 0 T →
        |mixedWithin T (fun q => f q.1 q.2.1 q.2.2) (List.ofFn (spaceTimeAxis ∘ a)) p| ≤
          C * (bracket p.2.2 + ‖focusY p.1 p.2.1 p.2.2‖) ^ n *
            Real.exp (-(‖focusY p.1 p.2.1 p.2.2‖ ^ 2) / 4) := by
  choose A hA hb using fun a : Fin j → Option (Fin 3 ⊕ Fin 3) =>
    Uniform.mixed_growth_uniform h₀ hT (List.ofFn (spaceTimeAxis ∘ a))
  choose m h using hb
  obtain ⟨B,hB⟩ := (Set.finite_range A).bddAbove
  obtain ⟨n,hn⟩ := (Set.finite_range m).bddAbove
  refine ⟨max B 0 * 2 ^ n,by positivity,n,fun k d hd hs f hf a p hp => ?_⟩
  let z := backward p.1 p.2
  have h₁ : A a ≤ max B 0 := (hB (show A a ∈ Set.range A from ⟨a,rfl⟩)).trans (le_max_left ..)
  have h₂ : m a ≤ n := hn (show m a ∈ Set.range m from ⟨a,rfl⟩)
  have h₃ : radius z ^ m a ≤ (2 * paperRadius z) ^ n :=
    (pow_le_pow_right₀ (radius_one z) h₂).trans
      (pow_le_pow_left₀ (radius_pos z).le (paperRadius_le z).2 n)
  have h₄ : paperRadius z = bracket p.2.2 + ‖focusY p.1 p.2.1 p.2.2‖ :=
    congrArg (fun y : Vel => bracket p.2.2 + ‖y‖) (Y_backward p.1 p.2)
  rw [mul_pow,h₄] at h₃
  refine (h a ⟨k,d,f,hd,hs,hf⟩ p hp).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [mul_assoc]
  exact mul_le_mul h₁ h₃ (pow_nonneg (radius_pos z).le _) ((hA a).trans h₁)

end BoltzmannBlowup.Regular
