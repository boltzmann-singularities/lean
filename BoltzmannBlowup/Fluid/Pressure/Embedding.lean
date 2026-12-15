module

public import BoltzmannBlowup.Fluid.Pressure.Paths
public import BoltzmannBlowup.Fluid.Energy.Embedding
public import BoltzmannBlowup.Fluid.Expansion.Gaussian

/-!
# Uniform spatial Sobolev embedding for the classical flow

We apply the Sobolev inequality of `sec:regular` to a scalar function
tensored with a normalised Gaussian. This proves joint continuity and
uniform bounds of all spatial derivatives in `eq:NS` from continuity
in each spatial Sobolev space.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Pressure

open BoltzmannBlowup.Fluid.Regular

/-- Finite-order Sobolev bound on the supremum norm. -/
def supBound (f : Vel → ℝ) : ℝ :=
  Real.sqrt (Energy.embedding * ∑ l ∈ Energy.words 6, size (xDeriv l f) ^ 2)

/-- A spatial sup norm estimate for scalar functions. -/
theorem scalar_embed {f : Vel → ℝ} (hf : ContDiff ℝ ∞ f)
    (hm : ∀ l, MemLp (xDeriv l f) 2 volume) (x : Vel) : |f x| ≤ supBound f := by
  let F : Vel → Vel → ℝ := fun y v => sqrtM v * f y
  have hjet (l : List Idx) (y v : Vel) : xJet l F y v = sqrtM v * xDeriv l f y :=
    congrFun (Expansion.coordinate_scale hf l (sqrtM v)) y
  have hs (l : List Idx) (z : Phase) :
      Energy.jetSquare l F z = xDeriv l f z.1 ^ 2 * M z.2 := by
    rw [Energy.jetSquare, hjet, mul_pow, sqrtM_sq, mul_comm]
  have hreg : Energy.RegularSlice F := by
    refine ⟨fun v => (contDiff_const (c := sqrtM v)).mul hf, ?_, ?_, ?_⟩
    · intro l _
      simp_rw [hjet]
      exact (continuous_sqrtM.comp continuous_snd).mul
        ((smooth_xDeriv hf l).continuous.comp continuous_fst)
    · intro l _ y
      simp_rw [hjet, mul_pow, sqrtM_sq]
      exact integrable_M.mul_const _
    · intro l _
      simp_rw [show Energy.jetSquare l F = _ from funext (hs l)]
      exact (hm l).integrable_sq.mul_prod integrable_M
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  have he := hreg.value x
  simp only [F, mul_pow, sqrtM_sq, integral_mul_const, integral_M, one_mul] at he
  refine he.trans_eq (congrArg (Energy.embedding * ·) ?_)
  apply Finset.sum_congr rfl
  intro l _
  change (∫ z, Energy.jetSquare l F z) = _
  rw [funext (hs l), sq_size (hm l)]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun y => xDeriv l f y ^ 2) M, integral_M, mul_one]

end BoltzmannBlowup.Fluid.Pressure

namespace BoltzmannBlowup.Fluid.SobolevSlab

open Pressure BoltzmannBlowup.Fluid.Regular

variable {S : ℝ} {f : Scalar}

/-- The Sobolev bound is continuous in time. -/
theorem continuous_supBound (hf : SobolevSlab S f) :
    ContinuousOn (fun t => supBound (f t)) (Icc 0 S) :=
  (continuousOn_const.mul (continuousOn_finsetSum _ fun l _ =>
    (hf.path l).continuous_size.pow 2)).sqrt

/-- Every value of a slice is bounded by its Sobolev bound. -/
theorem value (hf : SobolevSlab S f) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Vel) :
    |f t x| ≤ supBound (f t) :=
  scalar_embed (hf.smooth t ht) (fun l => hf.mem l t ht) x

/-- Uniform supremum bound on the time slab. -/
theorem bounded (hf : SobolevSlab S f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 S, ∀ x, |f t x| ≤ B := by
  obtain ⟨B, h⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuous_supBound
  exact ⟨|B|, abs_nonneg _, fun t ht x => (hf.value ht x).trans
    ((Real.le_norm_self _).trans ((h t ht).trans (le_abs_self _)))⟩

/-- Hold the path fixed at one of its values. -/
theorem fixed (hf : SobolevSlab S f) {t : ℝ} (ht : t ∈ Icc 0 S) :
    SobolevSlab S (fun _ => f t) where
  smooth _ _ := hf.smooth t ht
  mem l _ _ := hf.mem l t ht
  limit l _ _ := by simp; exact tendsto_const_nhds

/-- Joint continuity follows by estimating the change in time uniformly
in space and using spatial continuity at one fixed time. -/
theorem joint (hf : SobolevSlab S f) :
    ContinuousOn (Function.uncurry f) (Icc 0 S ×ˢ univ) := by
  rintro ⟨t, x⟩ ⟨ht, _⟩
  let g : Scalar := f - fun _ => f t
  have hg : SobolevSlab S g := hf.sub (hf.fixed ht)
  have hzero : supBound (g t) = 0 := by
    have hd (l : List Idx) : xDeriv l (g t) = 0 := by
      induction l with
      | nil => exact sub_self _
      | cons i l ih => simp [xDeriv, ih]; rfl
    simp [supBound, hd, size]
  have htend : Tendsto (fun z : ℝ × Vel => supBound (g z.1))
      (𝓝[Icc 0 S ×ˢ univ] (t, x)) (𝓝 0) := by
    have h : Tendsto (fun z : ℝ × Vel => supBound (g z.1))
        (𝓝[Icc 0 S ×ˢ univ] (t, x)) (𝓝 (supBound (g t))) :=
      (hg.continuous_supBound t ht).tendsto.comp (show
        Tendsto Prod.fst (𝓝[Icc 0 S ×ˢ univ] (t,x)) (𝓝[Icc 0 S] t) from
          continuousWithinAt_fst.tendsto_nhdsWithin (fun _ hz => hz.1))
    rwa [hzero] at h
  have hs : Tendsto (fun z : ℝ × Vel => g z.1 z.2)
      (𝓝[Icc 0 S ×ˢ univ] (t, x)) (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [sub_zero, Real.norm_eq_abs]
    exact hg.value hz.1 z.2
  have hc : Tendsto (fun z : ℝ × Vel => f t z.2)
      (𝓝[Icc 0 S ×ˢ univ] (t, x)) (𝓝 (f t x)) :=
    ((hf.smooth t ht).continuous.comp continuous_snd).continuousWithinAt
  change Tendsto (fun z : ℝ × Vel => f z.1 z.2) _ (𝓝 (f t x))
  simpa only [g, Pi.sub_apply, sub_add_cancel, zero_add] using hs.add hc

/-- Spatial Sobolev continuity implies all the spatial regularity estimates
used for fluid coefficients in §2. -/
theorem regular (hf : SobolevSlab S f) : HydroRegular S f where
  smooth := hf.smooth
  continuous l := (hf.spatial l).joint
  bounds l := by
    obtain ⟨B, hB, hb⟩ := (hf.spatial l).bounded
    obtain ⟨C, hc⟩ := (hf.path l).bound
    refine ⟨max B C, hB.trans (le_max_left _ _), fun t ht =>
      ⟨fun x => (hb t ht x).trans (le_max_left _ _), (hf.mem l t ht).integrable_sq, ?_⟩⟩
    rw [← sq_size (hf.mem l t ht)]
    exact (hc t ht).trans (le_max_right _ _)

end BoltzmannBlowup.Fluid.SobolevSlab
