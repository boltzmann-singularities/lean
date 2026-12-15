module

public import BoltzmannBlowup.Fluid.LerayEntropy.KornTest
public import BoltzmannBlowup.Fluid.Current.Trajectory

/-!
# Space-time solenoidal tests

To interpret the momentum equation of Remark 4 of `sec:conclude`
against time-dependent tests, one can test the static identity at
the terminal time and against each time derivative on a shorter
interval. The derivative of a spatially solenoidal test remains
solenoidal because the two derivatives commute.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Averaging LerayAveraging

/-- Time derivative of a space-time test, with position held fixed. -/
def testT (φ : ST → ℝ) (z : ST) := fderiv ℝ φ z (1,0)

namespace Korn

variable {φ : ST → ℝ} {W : Fin 3 → ST → ℝ} {t U : ℝ}

/-- The spatial derivative of a smooth space-time test is jointly smooth. -/
theorem testD_smooth (hφ : ContDiff ℝ ∞ φ) (i : Fin 3) : ContDiff ℝ ∞ (testD i φ) := by
  rw [testD_eq hφ]
  exact (hφ.fderiv_right (by simp)).clm_apply contDiff_const

/-- The time derivative preserves smoothness. -/
theorem testT_smooth (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (testT φ) :=
  (hφ.fderiv_right (by simp)).clm_apply contDiff_const

/-- The time derivative preserves compact support. -/
theorem testT_compact (hs : HasCompactSupport φ) : HasCompactSupport (testT φ) :=
  hs.fderiv_apply ℝ (1,0)

/-- Every horizontal slice of a smooth compactly supported space-time test
is a spatial test. -/
theorem slice_kernel (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (t : ℝ) :
    Kernel (fun x => φ (t,x)) := by
  refine ⟨hφ.comp (show ContDiff ℝ ∞ (fun x : Vel => (t,x)) by fun_prop),?_⟩
  exact HasCompactSupport.intro (hs.isCompact.image continuous_snd) fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx ⟨(t,x),h,rfl⟩

/-- Time differentiation on a spatial line. -/
theorem testT_deriv (hφ : ContDiff ℝ ∞ φ) (x : Vel) (t : ℝ) :
    HasDerivAt (fun s => φ (s,x)) (testT φ (t,x)) t :=
  (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (f := fun s => (s,x))
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

/-- Integrating the time derivative between any two ordered times. -/
theorem integral_testT (hφ : ContDiff ℝ ∞ φ) (x : Vel) (ht : t ≤ U) :
    (∫ s in Icc t U, testT φ (s,x)) = φ (U,x) - φ (t,x) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => testT_deriv hφ x s)
    (((testT_smooth hφ).continuous.comp
      (show Continuous (fun s : ℝ => (s,x)) by fun_prop)).intervalIntegrable ..)

/-- Commutation of time and spatial first derivatives of a smooth test. -/
theorem testT_comm (hφ : ContDiff ℝ ∞ φ) (i : Fin 3) :
    testD i (testT φ) = testT (testD i φ) := by
  rw [testD_eq (testT_smooth hφ), testD_eq hφ]
  funext z
  have h : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  have hs := (hφ.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)
  unfold testT
  rw [fderiv_clm_apply h (differentiableAt_const (1,0)),
    fderiv_clm_apply h (differentiableAt_const (0,axis i))]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    (hasFDerivAt_const _ _).fderiv, zero_apply, map_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact hs _ _

/-- The time derivative of a solenoidal field is again solenoidal. -/
theorem testT_div (hw : ∀ i, ContDiff ℝ ∞ (W i))
    (hd : ∀ z, (∑ i, testD i (W i) z) = 0) (z : ST) :
    (∑ i, testD i (testT (W i)) z) = 0 := by
  have he : (∑ i, testD i (W i)) = fun _ => 0 := by
    funext y
    rw [Finset.sum_apply]
    exact hd y
  have hn : fderiv ℝ (∑ i, testD i (W i)) z (1,0) = 0 := by
    rw [he, (hasFDerivAt_const _ _).fderiv]
    rfl
  rw [fderiv_sum (fun i _ => (testD_smooth (hw i) i).differentiable (by simp) z),
    sum_apply] at hn
  simp_rw [testT_comm (hw _)]
  exact hn

end Korn

end BoltzmannBlowup.Fluid.LerayEntropy
