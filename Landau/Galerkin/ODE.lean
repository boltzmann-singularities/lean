module

public import Landau.Galerkin.Project
public import Landau.Galerkin.FixedPoint
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Solving the finite-dimensional Galerkin equation

Section 3.1 of the manuscript. Testing the Hessian of each individual
mode gives the columns of the matrix in the coefficient system. They
are continuous and uniformly bounded in time. This localises all
dimension dependence to the ODE, before taking energy estimates.
-/

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped ContDiff

namespace Landau.Galerkin
open Linear (SpatiallySmooth)

variable {a b : ℝ} {Q K : Set Phase} {V : Fin 3 → ℝ → Phase → Phase}
  {F : ℝ → Phase → ℝ}

namespace Projector

variable (P : Projector Q)

/-- Finite synthesis commutes with the frozen linear operator. -/
theorem op_synth (W : Fin 3 → Phase → Phase) (c : P.ι → ℝ) (x : Phase) :
    op W (P.synth c) x = ∑ j, c j * op W (P.mode j) x := by
  have hd : iteratedFDeriv ℝ 2 (P.synth c) x =
      ∑ j, c j • iteratedFDeriv ℝ 2 (P.mode j) x := by
    change iteratedFDeriv ℝ 2 (fun y => ∑ j, c j • P.mode j y) x = _
    have hm (j) : ContDiffAt ℝ 2 (P.mode j) x := (P.smooth j).contDiffAt.of_le (by simp)
    rw [iteratedFDeriv_fun_sum_apply (f := fun j y => c j • P.mode j y)
      (fun j _ => (hm j).const_smul _)]
    exact Finset.sum_congr rfl fun j _ => iteratedFDeriv_const_smul_apply' (hm j)
  unfold op Linear.diffusion
  simp only [hd, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The coefficients of the unprojected right-hand side in the test basis. -/
def vectorField (V : Fin 3 → ℝ → Phase → Phase) (F : ℝ → Phase → ℝ)
    (t : ℝ) (c : P.ι → ℝ) : P.ι → ℝ :=
  P.analyse (fun x => op (fun l => V l t) (P.synth c) x + F t x)

/-- Each column is obtained by applying the principal part to one mode. -/
def column (V : Fin 3 → ℝ → Phase → Phase) (j : P.ι) (t : ℝ) : P.ι → ℝ :=
  P.analyse (op (fun l => V l t) (P.mode j))

/-- A time-independent mode is an admissible trial function for every slab. -/
theorem op_mode_smooth (H : Slab a b K V F) (j : P.ι) :
    SpatiallySmooth a b (fun t => op (fun l => V l t) (P.mode j)) :=
  H.op_smooth (SpatiallySmooth.of_contDiff (P.smooth j))

/-- Continuity of the columns on the closed time interval. -/
theorem continuousOn_column (H : Slab a b K V F) (hQ : IsCompact Q) (j : P.ι) :
    ContinuousOn (P.column V j) (Icc a b) :=
  P.continuousOn_analyse hQ
    ((P.op_mode_smooth H j).continuousOn.mono (prod_mono_right (subset_univ _)))

/-- The vector field is affine in the coefficient vector. -/
theorem vectorField_eq (H : Slab a b K V F) (hQ : IsCompact Q)
    (t : ℝ) (ht : t ∈ Icc a b) (c : P.ι → ℝ) :
    P.vectorField V F t c = (∑ j, c j • P.column V j t) + P.analyse (F t) := by
  funext i
  let A (j : P.ι) (x : Phase) := op (fun l => V l t) (P.mode j) x
  have hA (j) : Continuous (A j) := ((P.op_mode_smooth H j).smooth t ht).continuous
  have hi (j) : IntegrableOn (fun x => c j * (P.test i x * A j x)) Q :=
    (continuous_const.mul ((P.continuous i).mul (hA j))).continuousOn.integrableOn_compact hQ
  have hj : IntegrableOn (fun x => P.test i x * F t x) Q :=
    ((P.continuous i).mul (H.forcing.smooth t ht).continuous).continuousOn.integrableOn_compact hQ
  have hf : (fun x => P.test i x * (op (fun l => V l t) (P.synth c) x + F t x)) =
      fun x => (∑ j, c j * (P.test i x * A j x)) + P.test i x * F t x := by
    funext x
    simp only [P.op_synth, mul_add, Finset.mul_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _)
  simp only [vectorField, analyse, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, column]
  rw [hf, integral_add (integrable_finsetSum _ (fun j _ => hi j)) hj,
    integral_finsetSum _ (fun j _ => hi j)]
  exact congrArg (· + _) (Finset.sum_congr rfl fun j _ => integral_const_mul _ _)

/-- A finite sum of uniform column bounds is a common Lipschitz constant. -/
theorem vectorField_lipschitz (H : Slab a b K V F) (hQ : IsCompact Q) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc a b, ∀ c d : P.ι → ℝ,
      ‖P.vectorField V F t c - P.vectorField V F t d‖ ≤ L * ‖c - d‖ := by
  choose B hB using fun j => isCompact_Icc.exists_bound_of_continuousOn
    (P.continuousOn_column H hQ j)
  refine ⟨∑ j, |B j|, by positivity, fun t ht c d => ?_⟩
  rw [P.vectorField_eq H hQ t ht c, P.vectorField_eq H hQ t ht d, add_sub_add_right_eq_sub,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← sub_smul, norm_smul, mul_comm]
  exact mul_le_mul ((hB j t ht).trans (le_abs_self _)) (norm_le_pi_norm (c - d) j)
    (norm_nonneg _) (abs_nonneg _)

/-- Solve the complete projected coefficient system with zero initial data. -/
theorem exists_coefficients (H : Slab a b K V F) (hQ : IsCompact Q) :
    ∃ c : ℝ → P.ι → ℝ, c a = 0 ∧ ∀ t ∈ Icc a b,
      HasDerivWithinAt c (P.vectorField V F t (c t)) (Icc a b) t := by
  obtain ⟨L, hL, hl⟩ := P.vectorField_lipschitz H hQ
  refine exists_ode_zero H.time hL ?_ hl
  intro c hc
  exact P.continuousOn_analyse hQ
    ((H.rhs_smooth (P.spatiallySmooth_synth hc)).continuousOn.mono
      (prod_mono_right (subset_univ _)))

end Projector

/-- Global solution of the Galerkin approximation in §3.1 on the given
closed interval, including all spatial regularity at the endpoints. -/
theorem Slab.exists_solution (H : Slab a b K V F) (hQ : IsCompact Q) (P : Projector Q) :
    ∃ U, GalerkinSolution P a b V F U := by
  obtain ⟨c, h₀, hc⟩ := P.exists_coefficients H hQ
  have hcont : ContinuousOn c (Icc a b) := fun t ht => (hc t ht).continuousWithinAt
  refine ⟨fun t => P.synth (c t), P.spatiallySmooth_synth hcont, ?_,
    fun t _ => ⟨c t, rfl⟩, fun t ht x => ?_⟩
  · ext x
    simp [h₀, Projector.synth]
  · exact HasDerivWithinAt.fun_sum fun i _ =>
      (hasDerivWithinAt_pi.mp (hc t ht) i).mul_const (P.mode i x)

end Landau.Galerkin
