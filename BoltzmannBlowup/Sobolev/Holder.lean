module

public import BoltzmannBlowup.Spatial.LogDifference
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# The constant-kernel Hölder conclusion of Remark 2

For γ = 0 the stencil in `eq:difference` (2.10) has order three. We apply
the second-difference mean value theorem to a single increment and retain
the difference of two second derivatives. The choice b = 4/11 is admissible
because the logarithmic growth in (2.10) is retained.

Main declarations `third_difference_holder`, `constant_holder_breakdown_positive`
and `constant_holder_breakdown`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup

/-- Unbounded local Hölder seminorm of the second spatial derivative on
the first axis at velocity zero. The two sample positions and time all
approach the focus. -/
def HolderBreakdown (f : Gas) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧
    ∃ r r' : ℝ, |r| < δ ∧ |r'| < δ ∧ r < r' ∧
      M < |iteratedDeriv 2 (firstAxisTrace f t) r' - iteratedDeriv 2 (firstAxisTrace f t) r| /
        |r' - r| ^ (3 / 4 : ℝ)

private theorem trace_contDiff {f : Gas} {t : ℝ}
    (h : ContDiff ℝ ∞ (fun p : Vel × Vel => f t p.1 p.2)) :
    ContDiff ℝ ∞ (firstAxisTrace f t) := by
  have he : ContDiff ℝ ∞ (fun r : ℝ => EuclideanSpace.single (0 : Fin 3) r) := by
    refine (contDiff_piLp 2).mpr (fun i => ?_)
    simp only [EuclideanSpace.single, PiLp.single_apply]
    by_cases hi : i = 0
    · simp [hi]
      exact contDiff_id
    · simp [hi, contDiff_const]
  exact h.comp (he.prodMk contDiff_const)

/-- Apply two increments by the mean value theorem, leaving the third
as an actual increment of the second derivative. -/
theorem third_difference_holder {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    {h : ℝ} (hh : 0 < h) :
    ∃ r ∈ Icc (0 : ℝ) (2 * h), axisDelta h u 3 0 =
      h ^ 2 * (iteratedDeriv 2 u (r + h) - iteratedDeriv 2 u r) := by
  have hincr : ContDiff ℝ ∞ (axisDelta h u 1) :=
    (hu.comp (contDiff_id.add (contDiff_const (c := h)))).sub hu
  obtain ⟨r, hr, he⟩ := axisDelta_mvt hh 2 hincr 0
  have hd (g : ℝ → ℝ) (hg : Differentiable ℝ g) :
      deriv (axisDelta h g 1) = axisDelta h (deriv g) 1 :=
    funext fun x => (axisDelta_deriv h hg 1 x).deriv
  obtain ⟨hu₁, hu₂⟩ := contDiff_infty_iff_deriv.mp hu
  have he' : iteratedDeriv 2 (axisDelta h u 1) = axisDelta h (iteratedDeriv 2 u) 1 := by
    rw [iteratedDeriv_succ', hd u hu₁, iteratedDeriv_one,
      hd (deriv u) (contDiff_infty_iff_deriv.mp hu₂).1,
      iteratedDeriv_succ', iteratedDeriv_one]
  rw [he'] at he
  exact ⟨r, by simpa using hr, he⟩

private theorem holder_pair {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    {τ δ M : ℝ} (hτ : 0 < τ) (hr : 3 * τ ^ (4 / 11 : ℝ) < δ)
    (hd : τ * M < |axisDelta (τ ^ (4 / 11 : ℝ)) u 3 0|) :
    ∃ x y : ℝ, 0 ≤ x ∧ x < y ∧ y < δ ∧
      M * (y - x) ^ (3 / 4 : ℝ) < |iteratedDeriv 2 u y - iteratedDeriv 2 u x| := by
  let h := τ ^ (4 / 11 : ℝ)
  have hh : 0 < h := Real.rpow_pos_of_pos hτ _
  obtain ⟨r, hrr, he⟩ := third_difference_holder hu hh
  change 3 * h < δ at hr
  refine ⟨r, r + h, hrr.1, lt_add_of_pos_right _ hh, ?_, ?_⟩
  · linarith only [hrr.2, hr]
  rw [add_sub_cancel_left]
  have hscale : h ^ 2 * h ^ (3 / 4 : ℝ) = τ := by
    unfold h
    rw [← Real.rpow_mul_natCast hτ.le, ← Real.rpow_mul hτ.le, ← Real.rpow_add hτ]
    norm_num
  rw [he, abs_mul, abs_of_nonneg (sq_nonneg _)] at hd
  apply lt_of_mul_lt_mul_left _ (sq_nonneg h)
  rw [mul_left_comm, hscale, mul_comm M]
  exact hd

/-- Both witnesses for the constant-kernel Hölder obstruction can be chosen
on the nonnegative half of the first axis. The inequality is written
without division by the distance between the two points. -/
theorem constant_holder_breakdown_positive {k : Kernel} (hk : k.γ = 0) {f : Gas}
    (hd : LogDifference k f)
    (hsm : ∀ t ∈ Ico (0 : ℝ) 1, ContDiff ℝ ∞ (fun p : Vel × Vel => f t p.1 p.2)) :
    ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧
      ∃ x y : ℝ, 0 ≤ x ∧ x < y ∧ y < δ ∧
        M * (y - x) ^ (3 / 4 : ℝ) <
          |iteratedDeriv 2 (firstAxisTrace f t) y - iteratedDeriv 2 (firstAxisTrace f t) x| := by
  have hk' : spatialIndex k = 5 / 2 := by norm_num [spatialIndex, widthExponent, hk]
  have hm : differenceOrder k = 3 := by
    unfold differenceOrder
    rw [hk']
    norm_num
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  obtain ⟨A, hA, hl⟩ := hd (4 / 11) (by norm_num) (by rw [hk']; norm_num)
  intro δ hδ M
  have hs : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < min 1 δ :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min zero_lt_one hδ))
  have hu : Tendsto (fun τ : ℝ => 3 * τ ^ (4 / 11 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun τ : ℝ => 3 * τ ^ (4 / 11 : ℝ)) :=
      continuous_const.mul (Real.continuous_rpow_const (by norm_num))
    simpa only [Real.zero_rpow (by norm_num : (4 / 11 : ℝ) ≠ 0), mul_zero] using
      (hc.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)).tendsto
  obtain ⟨τ, hτ, ht, hscale, hr, hL⟩ := (eventually_mem_nhdsWithin.and (hs.and
    (((profileScale_atTop hA).eventually (eventually_gt_atTop M)).and
      ((hu.eventually (gt_mem_nhds hδ)).and hl)))).exists
  change 0 < τ at hτ
  obtain ⟨ht₁, htδ⟩ := lt_min_iff.mp ht
  have hstep := hL 0 (by simp)
  have he (t : ℝ) :
      spatialDifference k (fun j => f t (parallelPoint (4 / 11) j τ t 0) 0) =
        axisDelta (τ ^ (4 / 11 : ℝ)) (firstAxisTrace f t) 3 0 := by
    simp only [parallelPoint, smul_zero, add_zero]
    simpa only [hm, firstAxisTrace] using
      spatial_difference_eq_axisDelta k (τ ^ (4 / 11 : ℝ)) (firstAxisTrace f t)
  rw [he, he] at hstep
  rcases lt_max_iff.mp ((mul_lt_mul_of_pos_left hscale hτ).trans_le hstep) with h | h
  · have ho : 0 < 1 - τ := by linarith only [ht₁]
    exact ⟨1 - τ, ⟨by linarith only [htδ], by linarith only [hτ]⟩, ho,
      holder_pair (trace_contDiff (hsm _ ⟨ho.le, by linarith only [hτ]⟩)) hτ hr h⟩
  · have ho : 0 < 1 - τ / 2 := by linarith only [ht₁]
    exact ⟨1 - τ / 2, ⟨by linarith only [htδ, hδ], by linarith only [hτ]⟩, ho,
      holder_pair (trace_contDiff (hsm _ ⟨ho.le, by linarith only [hτ]⟩)) hτ hr h⟩

/-- For the constant kernel the logarithmic estimate (2.10) implies
unboundedness even in the local C^(2,3/4) spatial norm at v = 0. -/
theorem constant_holder_breakdown {k : Kernel} (hk : k.γ = 0) {f : Gas}
    (hd : LogDifference k f)
    (hsm : ∀ t ∈ Ico (0 : ℝ) 1, ContDiff ℝ ∞ (fun p : Vel × Vel => f t p.1 p.2)) :
    HolderBreakdown f := by
  intro δ hδ M
  obtain ⟨t, ht, hp, x, y, hx, hxy, hy, h⟩ :=
    constant_holder_breakdown_positive hk hd hsm δ hδ M
  refine ⟨t, ht, hp, x, y, ?_, ?_, hxy, ?_⟩
  · rw [abs_of_nonneg hx]
    exact hxy.trans hy
  · rw [abs_of_nonneg (hx.trans hxy.le)]
    exact hy
  · have hpos := sub_pos.mpr hxy
    rw [abs_of_pos hpos]
    exact (lt_div_iff₀ (Real.rpow_pos_of_pos hpos _)).mpr h

end BoltzmannBlowup
