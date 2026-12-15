module

public import BoltzmannBlowup.Regularity.Equation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Growth classes for differentiating the equation

After `eq:product` (2.7) in §2.5 the terms in mixed time and phase
derivatives may carry additional polynomial factors. Here `Poly` describes
the allowed kernel multipliers, and `Tame` records the uniform polynomial
Gaussian bound on each closed pre-focus slab.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology

namespace BoltzmannBlowup.Regular

/-- A continuous multiplier which grows at most polynomially in the
relative velocity. -/
structure Poly (a : CollisionSpace → ℝ) : Prop where
  /-- Joint continuity in the integration variables. -/
  cont : Continuous a
  /-- Polynomial control independent of the angular variable. -/
  bound : ∃ A : ℝ, 0 ≤ A ∧ ∃ n : ℕ,
    ∀ p : CollisionSpace, |a p| ≤ A * (1 + ‖p.1‖) ^ n

/-- A continuous field with a polynomial times Gaussian majorant on the slab. -/
structure Tame (T : ℝ) (F : Field) : Prop where
  /-- Continuity up to the endpoints. -/
  cont : ContinuousOn (fun p : ℝ × Phase => F p.1 p.2) (Icc 0 T ×ˢ univ)
  /-- A uniform bound on the whole slab. -/
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∃ n : ℕ, ∀ t ∈ Icc 0 T, ∀ z : Phase,
    |F t z| ≤ C * radius z ^ n * Real.exp (-(‖Y z‖ ^ 2) / 4)

variable {T : ℝ} {F G : Field} {a b : CollisionSpace → ℝ}

/-- The original speed multiplier belongs to the allowed class for all kernels. -/
theorem poly_multiplier (k : Kernel) : Poly (multiplier k) := by
  have hs : Continuous (speed k) := (Real.continuous_rpow_const k.nonneg).comp continuous_norm
  refine ⟨hs.comp continuous_fst,1,zero_le_one,1,fun p => ?_⟩
  rw [pow_one,one_mul,multiplier,abs_of_nonneg (speed_nonneg k _)]
  refine (speed_le_bracket k p.1).trans ?_
  nlinarith only [bracket_sq p.1,bracket_pos p.1,norm_nonneg p.1]

/-- Products of multipliers again have polynomial growth. -/
theorem Poly.mul (ha : Poly a) (hb : Poly b) : Poly (fun p => a p * b p) := by
  obtain ⟨A,hA,m,hm⟩ := ha.bound
  obtain ⟨B,hB,n,hn⟩ := hb.bound
  refine ⟨ha.cont.mul hb.cont,A*B,by positivity,m+n,fun p => ?_⟩
  rw [abs_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (hm p) (hn p) (abs_nonneg _) (by positivity)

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

end BoltzmannBlowup.Regular
