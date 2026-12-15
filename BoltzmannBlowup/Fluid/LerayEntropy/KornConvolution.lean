module

public import BoltzmannBlowup.Fluid.LerayEntropy.KornSmooth
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Quadratic bounds for spatial convolution

Mollifying the symmetric gradient in Remark 4 of `sec:conclude`
does not increase its squared norm. Derivatives of the same kernel
still map L² into itself, with a scale-dependent bound.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy.Korn

open Pressure (D D_comm smooth_D)

open ContinuousLinearMap (lsmul)

/-- Convolution with the kernel on the right, so derivatives fall on the kernel. -/
def blend (k f : Vel → ℝ) (x : Vel) := ∫ y, f y * k (x-y)

variable {f k : Vel → ℝ} {K : ℝ}

/-- The scalar convolution agrees with the bilinear-map definition. -/
theorem blend_eq (k f : Vel → ℝ) :
    blend k f = convolution f k (lsmul ℝ ℝ) volume := rfl

/-- Smooth compactly supported kernels and all their derivatives are square integrable. -/
structure Kernel (k : Vel → ℝ) : Prop where
  /-- Smoothness. -/
  smooth : ContDiff ℝ ∞ k
  /-- Compact support. -/
  compact : HasCompactSupport k

/-- Differentiation preserves this kernel class. -/
theorem Kernel.derivative (hk : Kernel k) (i : Fin 3) : Kernel (D i k) := by
  exact ⟨smooth_D hk.smooth i,(hk.compact.fderiv ℝ).comp_left
    (g := fun L : Vel →L[ℝ] ℝ => L (axis i)) rfl⟩

/-- Convolution of an L² function with a test kernel is well defined everywhere. -/
theorem Kernel.integrable (hk : Kernel k) (hf : MemLp f 2 volume) (x : Vel) :
    Integrable (fun y => f y * k (x-y)) :=
  hk.compact.convolutionExists_right (lsmul ℝ ℝ) (hf.locallyIntegrable (by norm_num))
    hk.smooth.continuous x

/-- Smoothness of a spatial convolution. -/
theorem Kernel.contDiff (hk : Kernel k) (hf : MemLp f 2 volume) :
    ContDiff ℝ ∞ (blend k f) :=
  hk.compact.contDiff_convolution_right (lsmul ℝ ℝ)
    (hf.locallyIntegrable (by norm_num)) hk.smooth

/-- Apply a partial derivative to the smooth kernel. -/
theorem Kernel.diff (hk : Kernel k) (hf : MemLp f 2 volume) (i : Fin 3) :
    D i (blend k f) = blend (D i k) f := by
  let L := lsmul ℝ ℝ (E := ℝ)
  have hu := hf.locallyIntegrable (by norm_num)
  funext x
  have hd := hk.compact.hasFDerivAt_convolution_right L hu (hk.smooth.of_le (by simp)) x
  have hi := (hk.compact.fderiv ℝ).convolutionExists_right (L.precompR Vel) hu
    (hk.smooth.continuous_fderiv (by simp)) x
  change fderiv ℝ (convolution f k L volume) x (axis i) = _
  rw [hd.fderiv, convolution_def, ContinuousLinearMap.integral_apply hi.integrable]
  rfl

private theorem square_aux (a K t k : ℝ) :
    2 * K * a * (t*k) ≤ K^2 * (t^2*|k|) + a^2 * |k| := by
  rcases le_total 0 k with hk | hk
  · rw [abs_of_nonneg hk]
    nlinarith only [mul_nonneg (sq_nonneg (K*t-a)) hk]
  · rw [abs_of_nonpos hk]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (K*t+a)) hk]

/-- The pointwise weighted square estimate. -/
theorem Kernel.square (hk : Kernel k) (hf : MemLp f 2 volume) (hK : 0 < K)
    (hb : (∫ y, |k y|) ≤ K) (x : Vel) :
    blend k f x ^ 2 ≤ K * blend (fun z => |k z|) (fun y => f y ^ 2) x := by
  let a := blend k f x
  have hn : Integrable (fun y => |k (x-y)|) :=
    (hk.smooth.continuous.abs.comp (show Continuous (fun y : Vel => x-y) by fun_prop)).integrable_of_hasCompactSupport (hk.compact.abs.comp_homeomorph (Homeomorph.subLeft x))
  have hm : Integrable (fun y => f y ^ 2 * |k (x-y)|) :=
    hk.compact.abs.convolutionExists_right (lsmul ℝ ℝ)
      hf.integrable_sq.locallyIntegrable hk.smooth.continuous.abs x
  have ht : (∫ y, 2*K*a*(f y*k (x-y))) ≤
      ∫ y, K^2*(f y ^ 2 * |k (x-y)|) + a^2*|k (x-y)| :=
    integral_mono ((hk.integrable hf x).const_mul _)
      ((hm.const_mul _).add (hn.const_mul _)) (fun y => square_aux ..)
  rw [integral_const_mul,integral_add (hm.const_mul _) (hn.const_mul _),
    integral_const_mul,integral_const_mul,integral_sub_left_eq_self (fun y => |k y|)] at ht
  apply le_of_mul_le_mul_left _ hK
  unfold a blend at *
  nlinarith only [ht,mul_le_mul_of_nonneg_left hb
    (sq_nonneg (∫ y, f y * k (x-y)))]

/-- The L² norm grows by at most the L¹ norm of the kernel. -/
theorem Kernel.bound (hk : Kernel k) (hf : MemLp f 2 volume) (hK : 0 < K)
    (hb : (∫ y, |k y|) ≤ K) :
    MemLp (blend k f) 2 volume ∧ (∫ x, blend k f x ^ 2) ≤ K^2 * ∫ x, f x ^ 2 := by
  have hi : Integrable (fun y => |k y|) :=
    hk.smooth.continuous.abs.integrable_of_hasCompactSupport hk.compact.abs
  have hm : Integrable (blend (fun y => |k y|) (fun x => f x ^ 2)) :=
    Integrable.integrable_convolution (lsmul ℝ ℝ) hf.integrable_sq hi
  have hc := (hk.contDiff hf).continuous.measurable
  have ha : Integrable (fun x => blend k f x ^ 2) := by
    refine (hm.const_mul K).mono' (hc.pow_const _).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_sq]
      exact hk.square hf hK hb x
  refine ⟨(memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr ha,
    (integral_mono ha (hm.const_mul K) (hk.square hf hK hb)).trans ?_⟩
  rw [integral_const_mul,blend_eq,integral_convolution _ hf.integrable_sq hi,
    ContinuousLinearMap.lsmul_apply,smul_eq_mul]
  have hn : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  nlinarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg hK.le hn)]

/-- Unquantified square integrability for all derivatives of the convolution. -/
theorem Kernel.mem (hk : Kernel k) (hf : MemLp f 2 volume) : MemLp (blend k f) 2 volume :=
  (hk.bound hf (lt_max_of_lt_left (show (0:ℝ) < 1 by norm_num)) (le_max_right _ _)).1

/-- The convolution has all the regularity required by the smooth Korn inequality. -/
theorem Kernel.regular (hk : Kernel k) (hf : MemLp f 2 volume) : Smooth (blend k f) where
  smooth := hk.contDiff hf
  value := hk.mem hf
  first i := by rw [hk.diff hf]; exact (hk.derivative i).mem hf
  second i j := by
    rw [hk.diff hf, (hk.derivative j).diff hf]
    exact ((hk.derivative j).derivative i).mem hf

end BoltzmannBlowup.Fluid.LerayEntropy.Korn
