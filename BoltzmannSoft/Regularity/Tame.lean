module

public import BoltzmannSoft.Regularity.Bilinear
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Growth classes for differentiating the equation

After `eq:product` (2.8) in §2.4, mixed derivatives may carry additional
polynomial factors. `Poly` permits a single soft cross section with
arbitrary measurable angular density times a polynomially bounded factor.
`Coefficient` describes the extra multipliers from the chain rule.
`Tame` records the uniform polynomial Gaussian bound on a closed slab.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology

namespace BoltzmannSoft.Regular

/-- A measurable factor of at most polynomial growth. -/
structure Coefficient (a : CollisionSpace → ℝ) : Prop where
  /-- The coefficient depends only on the integration variables. -/
  meas : Measurable a
  /-- Polynomial control independent of the angular variable. -/
  bound : ∃ A : ℝ, 0 ≤ A ∧ ∃ n : ℕ,
    ∀ p : CollisionSpace, |a p| ≤ A * (1 + ‖p.1‖) ^ n

/-- The class of kernels in nested differentiated collision terms. Each
collision integrates its own single copy of the singular factor. -/
structure Poly (a : CollisionSpace → ℝ) : Prop where
  /-- Measurability in the relative velocity and angular variable. -/
  meas : Measurable a
  /-- A polynomial bound relative to an admissible cross section. -/
  bound : ∃ k : Kernel, ∃ A : ℝ, 0 ≤ A ∧ ∃ n : ℕ,
    ∀ p : CollisionSpace, |a p| ≤ multiplier k p * (A * (1 + ‖p.1‖) ^ n)

/-- A continuous field with a polynomial times Gaussian majorant on the slab. -/
structure Tame (T : ℝ) (F : Field) : Prop where
  /-- Continuity up to the endpoints. -/
  cont : ContinuousOn (fun p : ℝ × Phase => F p.1 p.2) (Icc 0 T ×ˢ univ)
  /-- A uniform bound on the whole slab. -/
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∃ n : ℕ, ∀ t ∈ Icc 0 T, ∀ z : Phase,
    |F t z| ≤ C * radius z ^ n * Real.exp (-(‖Y z‖ ^ 2) / 4)

variable {T : ℝ} {F G : Field} {a b : CollisionSpace → ℝ}

/-- The original multiplier belongs to the class of kernels. -/
theorem poly_multiplier (k : Kernel) : Poly (multiplier k) := by
  refine ⟨measurable_multiplier k,k,1,zero_le_one,0,fun p => ?_⟩
  rw [pow_zero,one_mul,mul_one,abs_of_nonneg (multiplier_nonneg k _)]

/-- Multiplication by a chain-rule coefficient preserves the kernel class. -/
theorem Poly.mul (ha : Poly a) (hb : Coefficient b) : Poly (fun p => a p * b p) := by
  obtain ⟨k,A,hA,m,hm⟩ := ha.bound
  obtain ⟨B,hB,n,hn⟩ := hb.bound
  refine ⟨ha.meas.mul hb.meas,k,A*B,by positivity,m+n,fun p => ?_⟩
  rw [abs_mul,pow_add]
  refine (mul_le_mul (hm p) (hn p) (abs_nonneg _) ((abs_nonneg _).trans (hm p))).trans_eq ?_
  ring

/-- The zero field is tame. -/
theorem tame_zero (T : ℝ) : Tame T (fun _ _ => 0) :=
  ⟨continuousOn_const,0,le_rfl,0,fun _ _ _ => by simp⟩

/-- Addition preserves the growth class. -/
theorem Tame.add (hF : Tame T F) (hG : Tame T G) : Tame T (fun t z => F t z + G t z) := by
  obtain ⟨A,hA,m,hm⟩ := hF.bound
  obtain ⟨B,hB,n,hn⟩ := hG.bound
  refine ⟨hF.cont.add hG.cont,A+B,by positivity,max m n,fun t ht z => ?_⟩
  refine (abs_add_le _ _).trans ((add_le_add (hm t ht z) (hn t ht z)).trans ?_)
  rw [add_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (radius_one z) (le_max_left ..)) hA) (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (radius_one z) (le_max_right ..)) hB) (Real.exp_pos _).le)

/-- Multiplication by a real constant preserves the growth class. -/
theorem Tame.scale (hF : Tame T F) (b : ℝ) : Tame T (fun t z => b * F t z) := by
  obtain ⟨A,hA,n,hn⟩ := hF.bound
  refine ⟨continuousOn_const.mul hF.cont,|b| * A,by positivity,n,fun t ht z => ?_⟩
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (hn t ht z) (abs_nonneg _)).trans_eq (by ring)

end BoltzmannSoft.Regular
