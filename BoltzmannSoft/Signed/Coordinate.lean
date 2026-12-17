module

public import BoltzmannSoft.Signed.Product

/-!
# Coordinate derivatives in phase space

Section 2.4 after `eq:product` (2.8) defines the maximum over the usual
mixed partial derivatives of a fixed order. In `coordinate_norm_le` the
six Cartesian directions control arbitrary directions by multilinearity.
Theorem `iteratedFDeriv_mixed` identifies the resulting evaluations with
the ordered directional derivatives of `signed_jet_step`.
-/

@[expose] public section
noncomputable section

open scoped ContDiff

namespace BoltzmannSoft.Regular

/-- The three spatial directions followed by the three velocity directions. -/
abbrev PhaseIndex := Fin 3 ⊕ Fin 3

/-- Unit vector for a Cartesian phase derivative. -/
def phaseAxis : PhaseIndex → Phase
  | .inl i => (EuclideanSpace.basisFun (Fin 3) ℝ i,0)
  | .inr i => (0,EuclideanSpace.basisFun (Fin 3) ℝ i)

/-- Every Cartesian direction has norm one in the product norm. -/
theorem phaseAxis_norm (i : PhaseIndex) : ‖phaseAxis i‖ = 1 := by
  cases i <;> simp [phaseAxis, Prod.norm_def]

private def component (z : Phase) : PhaseIndex → ℝ
  | .inl i => z.1 i
  | .inr i => z.2 i

private theorem component_le (z : Phase) (i : PhaseIndex) : ‖component z i‖ ≤ ‖z‖ := by
  cases i with
  | inl i => exact (PiLp.norm_apply_le z.1 i).trans (norm_fst_le z)
  | inr i => exact (PiLp.norm_apply_le z.2 i).trans (norm_snd_le z)

private theorem sum_component (z : Phase) : ∑ i, component z i • phaseAxis i = z := by
  have h (v : Vel) : ∑ i, v i • EuclideanSpace.basisFun (Fin 3) ℝ i = v :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  rw [Fintype.sum_sum_type]
  apply Prod.ext <;> simp [component, phaseAxis, Prod.fst_sum, Prod.snd_sum, -EuclideanSpace.basisFun_apply, h]

/-- All entries of a multilinear form determine a bound on its operator norm.
Each argument costs at most the dimension of phase space. -/
theorem coordinate_norm_le {j : ℕ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin j => Phase) ℝ)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ r : Fin j → PhaseIndex, |A (phaseAxis ∘ r)| ≤ M) :
    ‖A‖ ≤ 6 ^ j * M := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro u
  have he := A.map_sum (α := fun _ => PhaseIndex) (fun i a => component (u i) a • phaseAxis a)
  simp only [sum_component] at he
  rw [he]
  refine (norm_sum_le ..).trans ?_
  have hb (r : Fin j → PhaseIndex) :
      ‖A (fun i => component (u i) (r i) • phaseAxis (r i))‖ ≤ M * ∏ i, ‖u i‖ := by
    rw [A.map_smul_univ, norm_smul, norm_prod, mul_comm]
    apply mul_le_mul _ _ (by positivity) hM
    · rw [Real.norm_eq_abs]
      exact h r
    · exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => component_le _ _)
  refine (Finset.sum_le_sum (fun r _ => hb r)).trans_eq ?_
  simp [PhaseIndex, mul_assoc]

/-- Evaluation of a smooth iterated derivative in a tuple of directions
is the successive directional derivative for the associated list. -/
theorem iteratedFDeriv_mixed {G : Phase → ℝ} (hG : ContDiff ℝ ∞ G)
    {j : ℕ} (u : Fin j → Phase) (z : Phase) :
    iteratedFDeriv ℝ j G z u = InitialChain.mixed G (List.ofFn u) z := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ j G) z :=
      ContDiff.differentiable_iteratedFDeriv (m := j) (n := ((j + 1 : ℕ) : ℕ∞ω))
        (by exact_mod_cast Nat.lt_succ_self j) (contDiff_infty.mp hG (j+1)) z
    have he : InitialChain.mixed G (List.ofFn (fun i : Fin j => u i.succ)) =
        fun w => iteratedFDeriv ℝ j G w (Fin.tail u) :=
      funext fun w => (ih (Fin.tail u) w).symm
    rw [hd.iteratedFDeriv_succ_apply_left', List.ofFn_succ, InitialChain.mixed, he]
    exact ((hd.continuousMultilinear_apply_const (Fin.tail u)).lineDeriv_eq_fderiv
      (v := u 0)).symm

/-- The operator norm controls the same derivative in list notation. -/
theorem mixed_abs_le_norm {G : Phase → ℝ} (hG : ContDiff ℝ ∞ G)
    (l : List Phase) (z : Phase) :
    |InitialChain.mixed G l z| ≤ ‖iteratedFDeriv ℝ l.length G z‖ * (l.map norm).prod := by
  have he := (iteratedFDeriv ℝ l.length G z).le_opNorm l.get
  have hp : (l.map norm).prod = ∏ i, (norm ∘ l.get) i := by
    simpa only [← List.map_ofFn, List.ofFn_get] using
      (List.prod_ofFn (f := norm ∘ l.get))
  rw [Real.norm_eq_abs, iteratedFDeriv_mixed hG, List.ofFn_get] at he
  rw [hp]
  exact he

end BoltzmannSoft.Regular
