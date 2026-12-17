module

public import BoltzmannSoft.Phase.Plancherel
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The differential operator for the integer Sobolev estimate

§2.4 of Theorem 1 (`theo:main`) uses integration by parts on a
smooth velocity piece. With the 2π Fourier convention the operator
whose symbol is 1 + |ξ|² is 1 − (2π)⁻²Δ. This file constructs its
iterates `power`, proves preservation of integrability of all
derivatives in `RegularField.power`, and bounds the sup norm in
`power_bound` by derivatives up to twice the order of iteration.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real
open scoped FourierTransform ContDiff RealInnerProductSpace

namespace BoltzmannSoft.Helmholtz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : E → ℂ} {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ E)

/-- The factor dictated by the 2π Fourier convention. -/
def factor : ℝ := ((2 * π) ^ 2)⁻¹

/-- Positivity of the coefficient in the normalised Laplacian. -/
theorem factor_pos : 0 < factor := by unfold factor; positivity

/-- First directional derivative. -/
def dir (e : E) (F : E → ℂ) (x : E) : ℂ := fderiv ℝ F x e

/-- Laplacian in the orthonormal frame. -/
def laplace (F : E → ℂ) (x : E) : ℂ := ∑ i, dir (b i) (dir (b i) F) x

/-- The operator with symbol 1 + |ξ|². -/
def step (F : E → ℂ) : E → ℂ := F - factor • laplace b F

/-- Iterates of the operator with symbol 1 + |ξ|². -/
def power (j : ℕ) (F : E → ℂ) : E → ℂ := (step b)^[j] F

/-- The recursion for the differential operator. -/
theorem power_succ (j : ℕ) (F : E → ℂ) : power b (j+1) F = step b (power b j F) :=
  Function.iterate_succ_apply' _ _ _

/-- Smoothness of a first directional derivative. -/
theorem smooth_dir (h : ContDiff ℝ ∞ F) (e : E) : ContDiff ℝ ∞ (dir e F) :=
  (ContinuousLinearMap.apply ℝ ℂ e).contDiff.comp (contDiff_infty_iff_fderiv.mp h).2

/-- Differentiating a smooth function in a unit direction costs one derivative. -/
theorem dir_bound (h : ContDiff ℝ ∞ F) {e : E} (he : ‖e‖ = 1) (j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (dir e F) x‖ ≤ ‖iteratedFDeriv ℝ (j+1) F x‖ := by
  let L := ContinuousLinearMap.apply ℝ ℂ e
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun g => by
    change ‖g e‖ ≤ 1 * ‖g‖
    simpa only [he, mul_one, one_mul] using g.le_opNorm e
  change ‖iteratedFDeriv ℝ j (L ∘ fderiv ℝ F) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_left (contDiff_infty_iff_fderiv.mp h).2.contDiffAt (by simp)]
  refine (L.norm_compContinuousMultilinearMap_le _).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_of_le_one_left (norm_nonneg _) hL

/-- Smoothness of the Laplacian. -/
theorem smooth_laplace (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (laplace b F) :=
  ContDiff.sum fun _ _ => smooth_dir (smooth_dir h _) _

/-- The operator preserves smoothness. -/
theorem smooth_step (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (step b F) :=
  h.sub ((smooth_laplace b h).const_smul factor)

/-- A derivative of the Laplacian is bounded by the derivative two orders higher. -/
theorem laplace_bound (h : ContDiff ℝ ∞ F) (j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (laplace b F) x‖ ≤ m * ‖iteratedFDeriv ℝ (j+2) F x‖ := by
  unfold laplace
  rw [iteratedFDeriv_fun_sum_apply (f := fun i => dir (b i) (dir (b i) F))
    (fun i _ => ((smooth_dir (smooth_dir h _) _).of_le (by simp)).contDiffAt)]
  refine (norm_sum_le _ _).trans ?_
  have hdir (i : Fin m) := (dir_bound (smooth_dir h (b i)) (b.norm_eq_one i) j x).trans
    (dir_bound h (b.norm_eq_one i) (j+1) x)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hdir i)

/-- One application costs a sum of two derivative norms. -/
theorem step_bound (h : ContDiff ℝ ∞ F) (j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (step b F) x‖ ≤ ‖iteratedFDeriv ℝ j F x‖ +
      factor * m * ‖iteratedFDeriv ℝ (j+2) F x‖ := by
  have hL : ContDiff ℝ j (laplace b F) := (smooth_laplace b h).of_le (by simp)
  unfold step
  rw [iteratedFDeriv_sub (h.of_le (by simp)) (show ContDiff ℝ j (factor • laplace b F) from hL.const_smul factor), Pi.sub_apply,
    iteratedFDeriv_const_smul_apply hL.contDiffAt]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_of_nonneg factor_pos.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left (laplace_bound b h _ _) factor_pos.le

/-- Every iterate preserves smoothness. -/
theorem smooth_power (h : ContDiff ℝ ∞ F) (j : ℕ) : ContDiff ℝ ∞ (power b j F) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [power_succ]; exact smooth_step b ih

private theorem power_derivative_bound (h : ContDiff ℝ ∞ F) (j i : ℕ) (x : E) (M : ℝ)
    (hM : ∀ k ≤ i + 2 * j, ‖iteratedFDeriv ℝ k F x‖ ≤ M) :
    ‖iteratedFDeriv ℝ i (power b j F) x‖ ≤ (1 + factor * m)^j * M := by
  induction j generalizing i with
  | zero => simpa only [power, Function.iterate_zero_apply, pow_zero, one_mul] using hM i (by omega)
  | succ j ih =>
    rw [power_succ]
    refine (step_bound b (smooth_power b h j) i x).trans ?_
    refine (add_le_add (ih i (fun k hk => hM k (by omega)))
      (mul_le_mul_of_nonneg_left (ih (i+2) (fun k hk => hM k (by omega)))
        (mul_nonneg factor_pos.le (Nat.cast_nonneg _)))).trans_eq ?_
    ring

/-- Pointwise bound in terms of the maximum of the first 2j derivatives. -/
theorem power_bound (h : ContDiff ℝ ∞ F) (j : ℕ) (x : E) {M : ℝ}
    (hM : ∀ i ≤ 2 * j, ‖iteratedFDeriv ℝ i F x‖ ≤ M) :
    ‖power b j F x‖ ≤ (1 + factor * m)^j * M := by
  simpa only [norm_iteratedFDeriv_zero] using
    power_derivative_bound b h j 0 x M (by simpa only [zero_add])

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Smoothness and absolute integrability of every phase derivative. -/
structure RegularField (F : E → ℂ) : Prop where
  /-- Smoothness on all of phase space. -/
  smooth : ContDiff ℝ ∞ F
  /-- Every derivative is integrable in operator norm. -/
  derivative : ∀ i : ℕ, Integrable (fun x : E => ‖iteratedFDeriv ℝ i F x‖)

/-- The order zero estimate gives integrability of the field. -/
theorem RegularField.integrable (h : RegularField F) : Integrable F := by
  apply (integrable_norm_iff h.smooth.continuous.aestronglyMeasurable).mp
  simpa only [norm_iteratedFDeriv_zero] using h.derivative 0

/-- Integrability of the Fréchet derivative as a map into continuous linear maps. -/
theorem RegularField.fderiv (h : RegularField F) : Integrable (fderiv ℝ F) := by
  apply (integrable_norm_iff
    (contDiff_infty_iff_fderiv.mp h.smooth).2.continuous.aestronglyMeasurable).mp
  simpa only [norm_iteratedFDeriv_one] using h.derivative 1

/-- Directional derivatives preserve the regularity assumptions. -/
theorem RegularField.dir (h : RegularField F) {e : E} (he : ‖e‖ = 1) : RegularField (dir e F) := by
  refine ⟨smooth_dir h.smooth e,fun i => ?_⟩
  have hc := ((smooth_dir h.smooth e).continuous_iteratedFDeriv (m := i) (by simp)).norm
  exact (h.derivative (i+1)).mono' hc.aestronglyMeasurable (ae_of_all _ fun x =>
    (norm_norm _).le.trans (dir_bound h.smooth he i x))

/-- Applying the normalised differential operator preserves regularity. -/
theorem RegularField.step (h : RegularField F) : RegularField (step b F) := by
  refine ⟨smooth_step b h.smooth,fun i => ?_⟩
  have hc := ((smooth_step b h.smooth).continuous_iteratedFDeriv (m := i) (by simp)).norm
  refine ((h.derivative i).add ((h.derivative (i+2)).const_mul (factor * m))).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  exact (norm_norm _).le.trans (step_bound b h.smooth i x)

/-- In particular every iterate is integrable and has all derivatives integrable. -/
theorem RegularField.power (h : RegularField F) (j : ℕ) : RegularField (power b j F) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [power_succ]; exact ih.step b

end BoltzmannSoft.Helmholtz
