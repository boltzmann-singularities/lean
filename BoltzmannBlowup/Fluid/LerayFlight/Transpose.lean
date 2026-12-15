module

public import BoltzmannBlowup.Fluid.LerayFlight.Acoustic
public import BoltzmannBlowup.Fluid.LerayEntropy.Fiber

/-!
# Cancellation of the transposed weak gradient

For Remark 4 of `sec:conclude`, the symmetric stress contains two
gradient terms. A static solenoidal spatial test annihilates the
transpose term after a second spatial derivative falls on the test.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Averaging LerayAveraging
open Pressure (D)

variable {u : Field} {G : MatrixField} {U : ℝ} {W : LerayFlight.Probe}

/-- Test a spatial weak gradient against a time-independent function
on an arbitrary finite slab, including the degenerate one. -/
theorem WeakGradient.spatial (hg : WeakGradient u G) (hU : 0 ≤ U)
    {ψ : Vel → ℝ} (hs : Korn.Kernel ψ) (i j : Fin 3) :
    (∫ z, G i j z * ψ z.2 ∂slab U) =
      -(∫ z, fieldComponent u j z * D i ψ z.2 ∂slab U) := by
  let χ : ContDiffBump (0:ℝ) := ⟨U+1,U+2,by positivity,by linarith⟩
  let φ (z : ST) := χ z.1 * ψ z.2
  have hc : ContDiff ℝ ∞ φ :=
    (χ.contDiff.comp contDiff_fst).mul (hs.smooth.comp contDiff_snd)
  have hk : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (χ.hasCompactSupport.isCompact.prod hs.compact.isCompact) ?_
    intro z hz
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp (show χ z.1 * ψ z.2 ≠ 0 from hz)
    exact ⟨subset_closure (Function.mem_support.mpr h₁),
      subset_closure (Function.mem_support.mpr h₂)⟩
  have he : ∀ᵐ z ∂slab U, χ z.1 = 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Icc)] with z hz
    apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hz.1]
    exact hz.2.trans (lt_add_one U).le
  refine Eq.trans ?_ ((hg.weak i j U hU φ hc hk).trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [he] with z hz
    simp only [φ,hz,one_mul]
  · refine congrArg Neg.neg (integral_congr_ae ?_)
    filter_upwards [he] with z hz
    simp only [testD,φ,hz,one_mul]

/-- Summation of the mixed spatial derivatives of a solenoidal test. -/
private theorem solenoidal_derivative (hw : ∀ i, Korn.Kernel (W i))
    (hd : ∀ x, (∑ i, D i (W i) x) = 0) (i : Fin 3) (x : Vel) :
    (∑ j, D j (D i (W j)) x) = 0 := by
  have he : (∑ j, D j (W j)) = 0 := by
    ext z
    rw [Finset.sum_apply]
    exact hd z
  have hf (j : Fin 3) := ((hw j).derivative j).smooth.differentiable (by simp)
  have hcomm (j : Fin 3) := Pressure.D_comm (hw j).smooth j i
  simp only [hcomm,← Finset.sum_apply,← Pressure.D_sum hf,he]
  simp [D,Regular.xDeriv]

/-- The transpose part of the weak stress pairs to zero against every
compactly supported smooth solenoidal spatial test. -/
theorem WeakGradient.transpose_zero (hg : WeakGradient u G)
    (hum : MemLp (Function.uncurry u) 2 (slab U)) (hU : 0 ≤ U)
    (hW : ∀ i, Korn.Kernel (W i)) (hd : ∀ x, (∑ i, D i (W i) x) = 0) :
    (∑ j, ∑ i, ∫ z, G j i z * D i (W j) z.2 ∂slab U) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : MemLp (fieldComponent u i) 2 (slab U) :=
    hum.continuousLinearMap_comp (EuclideanSpace.proj i : Vel →L[ℝ] ℝ)
  have hj (j : Fin 3) (_ : j ∈ Finset.univ) :
      Integrable (fun z => fieldComponent u i z * D j (D i (W j)) z.2) (slab U) :=
    hi.integrable_mul ((((hW j).derivative i).derivative j).memLp.comp_snd
      (volume.restrict (Icc 0 U)))
  simp_rw [fun j => hg.spatial hU ((hW j).derivative i) j i]
  rw [Finset.sum_neg_distrib,← integral_finsetSum _ hj]
  simp only [← Finset.mul_sum,solenoidal_derivative hW hd,mul_zero,integral_zero,neg_zero]

end BoltzmannBlowup.Fluid.LerayEntropy
