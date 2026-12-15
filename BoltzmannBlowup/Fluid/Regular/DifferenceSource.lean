module

public import BoltzmannBlowup.Fluid.Regular.Relative

/-!
# Mixed differences of the characteristic source

In the proof of smoothness in `sec:regular`, a fixed highest difference
of the material quotient occurs only linearly. All the lower differences
are already known. The partner Maxwellian and its differences are a
common integrable factor in the relative velocity variable.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open BoltzmannBlowup.Regular (Split outgoing incoming shift diff diff_shift diff_sub
  diff_integral diff_const_mul)

namespace BoltzmannBlowup.Fluid.Regular

private theorem relativePair_difference (ε t : ℝ) (P : Split) {L D C : ℝ} {F : Phase → ℝ}
    {l : List Phase} (hl : Short l) (hf : DiffAt l L D F) (p : CollisionSpace) (z : Phase)
    (hC : 0 ≤ C)
    (hc : ∀ a : List Phase, Short a → a.length ≤ l.length →
      ∀ z s : Phase, ‖s‖ ≤ (l.length:ℝ) → |diff equilibrium a (z+s)| ≤ C * tail z.2 * steps a) :
    |diff (relativePair P ε t F p) l z| ≤
      (2^l.length * C * (2 * productCost l.length L) * (D + steps l)) * tail (z.2+p.1) := by
  have ht := (tail_pos (z.2+p.1)).le
  have hD := (abs_nonneg _).trans (hf.top z)
  have hL := (abs_nonneg _).trans (hf.value z)
  have hP := productCost_nonneg l.length hL
  have h := (hf.shift ((-(t/ε)) • P.left p,P.left p)).mul
    (hf.shift ((-(t/ε)) • P.right p,P.right p)) hl
  refine (h.kernel_mul (G := fun y => equilibrium (y+(0,p.1))) hl (mul_nonneg hC ht)
    z ?_).trans ?_
  · intro a ha hn s hs
    rw [diff_shift,add_right_comm z s]
    exact hc a ha hn (z+(0,p.1)) s hs
  · have h₁ : productCost l.length L * steps l ≤ productCost l.length L * (D + steps l) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hD) hP
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₁) (mul_nonneg hC ht))
        (by positivity : 0 ≤ (2:ℝ) ^ l.length)).trans_eq ?_
    ring

/-- Pointwise mixed difference estimate for the difference of gain and loss. -/
theorem relativeTerm_difference (ε L : ℝ) (n : ℕ) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : ℝ) (F : Phase → ℝ) (l : List Phase) (D : ℝ),
      Short l → l.length = n → DiffAt l L D F →
      ∀ p z, |diff (relativeTerm ε t F p) l z| ≤ K * (D + steps l) * tail (z.2+p.1) := by
  obtain ⟨C,hC,hc⟩ := equilibrium_difference n
  have := productCost_nonneg n hL
  refine ⟨2 * (2^n * C * (2 * productCost n L)),by positivity,fun t F l D hl hn hf p z => ?_⟩
  subst n
  unfold relativeTerm
  rw [diff_sub]
  refine (abs_sub _ _).trans ((add_le_add (relativePair_difference ε t outgoing hl hf p z hC hc)
    (relativePair_difference ε t incoming hl hf p z hC hc)).trans_eq ?_)
  ring

/-- The collision source obeys a linear estimate in the specified
highest difference. The constant is independent of time and of all
increments in the unit ball. -/
theorem source_difference (ε L : ℝ) (n : ℕ) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : ℝ) (F : Phase → ℝ) (l : List Phase) (D : ℝ),
      Short l → l.length = n → Continuous F → DiffAt l L D F →
      ∀ z, |diff (source ε t F) l z| ≤ K * (D + steps l) := by
  obtain ⟨A,hA,ha⟩ := relativeTerm_difference ε L n hL
  have hi : 0 ≤ ∫ u, tail u := integral_nonneg fun u => (tail_pos u).le
  refine ⟨ε⁻¹ ^ 2 * A * (∫ u, tail u),by positivity,fun t F l D hl hn hc hf z => ?_⟩
  have he := funext (source_relative ε t F)
  rw [he,diff_const_mul,diff_integral (integrable_relativeTerm hc hf.value ε t),
    abs_mul,abs_of_nonneg (sq_nonneg _),← Real.norm_eq_abs]
  have hb := norm_integral_le_of_norm_le (f := fun p => diff (relativeTerm ε t F p) l z)
    ((integrable_translated_tail z.2).const_mul (A * (D + steps l)))
    (Eventually.of_forall (fun p => by
      rw [Real.norm_eq_abs]
      exact ha t F l D hl hn hf p z))
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq ?_
  rw [integral_const_mul,integral_translated_tail]
  ring

end BoltzmannBlowup.Fluid.Regular
