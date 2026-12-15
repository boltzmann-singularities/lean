module

public import BoltzmannBlowup.Fluid.LerayEntropy.KornCompact

/-!
# Space-time testing of the approximate gradients

In the distributional Korn estimate of Remark 4 of `sec:conclude`
only the space variable is mollified. Fubini therefore permits the
use of the original time interval, even when the test does not vanish
at its ends.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy.Korn

open Pressure (D D_comm smooth_D)

open Averaging LerayAveraging

variable {u : Field} {S : MatrixField} {U B : ℝ} {φ : ST → ℝ}

/-- Derivative in a spatial axis of a space-time test. -/
theorem testD_eq (hφ : ContDiff ℝ ∞ φ) (i : Fin 3) :
    testD i φ = fun z => fderiv ℝ φ z (0,axis i) := by
  funext z
  have hp : HasFDerivAt (fun x : Vel => (z.1,x))
      (ContinuousLinearMap.inr ℝ ℝ Vel) z.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  change fderiv ℝ (φ ∘ fun x => (z.1,x)) z.2 (axis i) = _
  rw [((hφ.differentiable (by simp) z).hasFDerivAt.comp _ hp).fderiv]
  rfl

/-- Spatial derivatives of space-time tests are continuous. -/
theorem testD_continuous (hφ : ContDiff ℝ ∞ φ) (i : Fin 3) :
    Continuous (testD i φ) := by
  rw [testD_eq hφ]
  exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

/-- Spatial derivatives retain compact support. -/
theorem testD_compact (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i : Fin 3) :
    HasCompactSupport (testD i φ) := by
  rw [testD_eq hφ]
  exact (hc.fderiv ℝ).comp_left (g := fun L : ST →L[ℝ] ℝ => L (0,axis i)) rfl

/-- Integration by parts for a trial gradient and a smooth space-time test. -/
theorem Data.test (h : Data u S B) (hU : 0 ≤ U) (i j : Fin 3)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (n : ℕ) :
    (∫ z, trial (kernel n) u i j z * φ z ∂slab U) =
      -(∫ z, spatial (kernel n) (fieldComponent u j) z * testD i φ z ∂slab U) := by
  have hm : MemLp φ 2 (slab U) := hφ.continuous.memLp_of_hasCompactSupport hc
  have hd : MemLp (testD i φ) 2 (slab U) :=
    (testD_continuous hφ i).memLp_of_hasCompactSupport (testD_compact hφ hc i)
  have hv := (contraction (h.value_meas j) (h.value_mem j U hU) n).1
  have h₁ : Integrable (fun z => trial (kernel n) u i j z * φ z) (slab U) :=
    (h.trial_mem (kernel_test n) hU i j).integrable_mul hm
  have h₂ : Integrable (fun z => spatial (kernel n) (fieldComponent u j) z * testD i φ z)
      (slab U) := hv.integrable_mul hd
  rw [integral_prod _ h₁,integral_prod _ h₂,← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [h.smooth (kernel_test n) hU, slice_mem hφ.continuous.measurable hm,
    slice_mem (testD_continuous hφ i).measurable hd] with t hs ht ht'
  have ha := hs.1 j
  have hp : ContDiff ℝ ∞ (fun x => φ (t,x)) :=
    hφ.comp (show ContDiff ℝ ∞ (fun x : Vel => (t,x)) by fun_prop)
  have hh : (∫ x, value (kernel n) u t j x * testD i φ (t,x)) =
      -(∫ x, D i (value (kernel n) u t j) x * φ (t,x)) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := value (kernel n) u t j) (g := fun x => φ (t,x)) (v := axis i)
      ((ha.first i).integrable_mul ht) (ha.value.integrable_mul ht')
      (ha.value.integrable_mul ht)
      (fun x _ => ha.smooth.differentiable (by simp) x)
      (fun x _ => hp.differentiable (by simp) x)
  rw [hs.2] at hh
  exact neg_eq_iff_eq_neg.mp hh.symm

/-- The selected limits are the distributional velocity derivatives. -/
theorem Selected.gradient {σ : ℕ → ℕ} {G : MatrixField}
    (hw : Selected u σ G) (hσ : StrictMono σ) (h : Data u S B) : WeakGradient u G := by
  refine ⟨fun i j => (hw i j).1,fun i j => (hw i j).2.limit,?_⟩
  intro i j U hU ψ hψ hc
  have hm : MemLp ψ 2 (slab U) := hψ.continuous.memLp_of_hasCompactSupport hc
  have hd : MemLp (testD i ψ) 2 (slab U) :=
    (testD_continuous hψ i).memLp_of_hasCompactSupport (testD_compact hψ hc i)
  have hg := ((hw i j).2.slab U).test _ hm
  have hu := (spatial_weak (h.value_meas j) (h.value_mem j U hU)).subseq hσ
  refine tendsto_nhds_unique hg ?_
  refine (hu.test _ hd).neg.congr' <| Eventually.of_forall fun n => ?_
  exact (h.test hU i j hψ hc (σ n)).symm

end BoltzmannBlowup.Fluid.LerayEntropy.Korn
