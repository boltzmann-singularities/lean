module

public import BoltzmannSoft.Regularity.Growth
public import BoltzmannSoft.Regularity.Solution

/-!
# Uniform mixed time and phase derivative bounds

For Theorem 1 (`theo:main`, §2.4 following `eq:product` (2.8)),
`PreFocus.joint_derivative_gaussian` and `joint_derivative_gaussian`
control the full operator norm of every joint derivative by a Gaussian
times a polynomial in the velocity and the transported position. The
proof first bounds the finitely many components in a fixed basis. At
the endpoints the derivative is taken within the closed time slab.
-/

@[expose] public section
noncomputable section

open Set

namespace BoltzmannSoft.Regular

variable {k : Kernel} {d T : ℝ} {f : Gas}

private theorem polynomial_norm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {j : ℕ} {S : Set X}
    (A : X → ContinuousMultilinearMap ℝ (fun _ : Fin j => X) ℝ)
    {R W : X → ℝ} (hR : ∀ p, 1 ≤ R p) (hW : ∀ p, 0 ≤ W p)
    (h : ∀ u, ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ p ∈ S, |A p u| ≤ C * R p ^ N * W p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ p ∈ S, ‖A p‖ ≤ C * R p ^ N * W p := by
  let b := Module.finBasis ℝ X
  let L := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  let I := Fin (Module.finrank ℝ X)
  choose C hC m hm using fun r : Fin j → I => h (fun i => b (r i))
  obtain ⟨N,hN⟩ := (finite_range m).bddAbove
  let B := fun r : Fin j → I => (∏ i, ‖L (r i)‖) * C r
  have hB (r : Fin j → I) : 0 ≤ B r :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _) (hC r)
  have hsum : 0 ≤ ∑ r, B r := Finset.sum_nonneg fun r _ => hB r
  refine ⟨_,hsum,N,fun p hp => ?_⟩
  have hr := zero_le_one.trans (hR p)
  have hw := hW p
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun u => ?_
  have hb : (fun i => ∑ a : I, L a (u i) • b a) = u := funext fun i => b.sum_repr (u i)
  have he : A p u = ∑ r : Fin j → I, A p (fun i => L (r i) (u i) • b (r i)) :=
    (congrArg (A p) hb.symm).trans
      ((A p).map_sum (α := fun _ => I) (fun i a => L a (u i) • b a))
  rw [he,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [(A p).map_smul_univ,norm_smul,norm_prod,Real.norm_eq_abs]
  have hc : |A p (fun i => b (r i))| ≤ C r * R p ^ N * W p := by
    refine (hm r p hp).trans (mul_le_mul_of_nonneg_right ?_ hw)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (hR p) (hN (mem_range_self r))) (hC r)
  have hl := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => norm_nonneg (L (r i) (u i))) (fun i _ => (L (r i)).le_opNorm (u i))
  rw [Finset.prod_mul_distrib] at hl
  refine (mul_le_mul hl hc (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold B
  ring

/-- Polynomial Gaussian bounds on every mixed time, position and velocity
derivative as an operator on the product of all three spaces. -/
theorem PreFocus.joint_derivative_gaussian (hf : PreFocus k d f)
    (h₀ : 0 < T) (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ t ∈ Icc 0 T, ∀ x v : Vel,
      ‖iteratedFDerivWithin ℝ j (fun p : ℝ × Phase => f p.1 p.2.1 p.2.2)
        (Icc 0 T ×ˢ univ) (t,x,v)‖ ≤ C * (1 + ‖v‖ + ‖focusY t x v‖) ^ N *
          Real.exp (-(‖focusY t x v‖ ^ 2) / 4) := by
  let A := iteratedFDerivWithin ℝ j (fun p : ℝ × Phase => f p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ)
  let R := fun p => radius (tracePoint p).2
  let W := fun p => Real.exp (-(‖Y (tracePoint p).2‖ ^ 2) / 4)
  have hb (u : Fin j → ℝ × Phase) :
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ p ∈ Icc 0 T ×ˢ (univ : Set Phase),
        |A p u| ≤ C * R p ^ N * W p := by
    obtain ⟨V,hV,he⟩ := hf.joint_evaluation h₀ hT u
    obtain ⟨C,hC,N,h⟩ := hV.growth hf hT
    exact ⟨C,hC,N,fun p hp => (congrArg abs (he p hp)).le.trans (h p hp)⟩
  obtain ⟨C,hC,N,h⟩ := polynomial_norm A (R := R) (W := W) (fun p => radius_one _)
    (fun p => (Real.exp_pos _).le) hb
  refine ⟨C,hC,N,fun t ht x v => ?_⟩
  have he : Y (x - t • v,v) = focusY t x v := by unfold Y focusY; dsimp; module
  simpa only [A,R,W,tracePoint,backward_apply,radius,he] using h (t,x,v) ⟨ht,mem_univ _⟩

/-- The bound on all joint derivatives for the continuous mild fixed point. -/
theorem joint_derivative_gaussian (hf : IsMildFixedPoint k d f)
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => f p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ))
    (h₀ : 0 < T) (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ t ∈ Icc 0 T, ∀ x v : Vel,
      ‖iteratedFDerivWithin ℝ j (fun p : ℝ × Phase => f p.1 p.2.1 p.2.2)
        (Icc 0 T ×ˢ univ) (t,x,v)‖ ≤ C * (1 + ‖v‖ + ‖focusY t x v‖) ^ N *
          Real.exp (-(‖focusY t x v‖ ^ 2) / 4) :=
  (preFocus_of_mild hf hc).joint_derivative_gaussian h₀ hT j

end BoltzmannSoft.Regular
