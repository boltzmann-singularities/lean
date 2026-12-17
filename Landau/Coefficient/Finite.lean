module

public import Landau.Coefficient.Convolution
public import Landau.Diffusion.Smooth

/-!
# Differentiation using only the norm of order k

For `eq:coeff` we need the bound of order k, with no dependence on
whether any higher weighted norm is finite. We integrate the Taylor
data of the convolution only up to k. Then `mixed_diffusion_finite`
and the integral estimate of §2 give the result for the uncut matrix.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace Landau

variable {s N : ℝ} {h : Phase → ℝ} {n k : ℕ}

/-- A local Taylor family under one finite-order bound. -/
theorem diffusion_series_finite (hs : s ∈ Ioc (0 : ℝ) 1) (hh : ContDiff ℝ ∞ h)
    (hN : NormBound k s N h) (i j : Fin 3) (R : ℝ) :
    HasFTaylorSeriesUpToOn k (fun p => diffusion s h p i j)
      (fun p n => ∫ u, matrixSeries s h i j p u n) (Metric.ball 0 R) := by
  refine hasFTaylorSeriesUpToOn_integral_of_le_bound
    (F := fun p u => K u i j * h (shift s p u))
    (p := matrixSeries s h i j)
    (bound := fun n u => (6 ^ n * (s⁻¹ ^ n * localFactor s R N n)) * coulombTail s u)
    Metric.isOpen_ball (fun p _ l _ => aestronglyMeasurable_matrixSeries hh s i j p l)
    (.of_forall fun u p hp l hl => ?_)
    (fun _ _ => (integrable_coulombTail hs.1).const_mul _) (.of_forall fun u => ?_)
  · have hl' : l ≤ k := by exact_mod_cast hl
    have h' : NormBound l s N h := fun _ hm => hN (hm.trans hl')
    exact norm_matrixSeries_le hs hs.1 le_rfl h' i j
      (by simpa only [dist_zero_right] using (Metric.mem_ball.mp hp).le) u
  · rw [matrixSeries_eq hh]
    have hf : ContDiff ℝ k (fun p => K u i j * h (shift s p u)) :=
      contDiff_const.mul ((hh.of_le (by simp)).comp
        (show ContDiff ℝ k (fun p => shift s p u) by unfold shift; fun_prop))
    exact hf.ftaylorSeries.hasFTaylorSeriesUpToOn _

/-- Regularity of the diffusion through the last controlled order. -/
theorem diffusion_finite (hs : s ∈ Ioc (0 : ℝ) 1) (hh : ContDiff ℝ ∞ h)
    (hN : NormBound k s N h) (i j : Fin 3) :
    ContDiff ℝ k (fun p => diffusion s h p i j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  exact (diffusion_series_finite hs hh hN i j (‖q‖ + 1)).contDiffOn.contDiffAt
    (Metric.isOpen_ball.mem_nhds (by simp))

/-- The mixed derivative of a coefficient requires only the norm through that order. -/
theorem mixed_diffusion_finite (hs : s ∈ Ioc (0 : ℝ) 1) (hh : ContDiff ℝ ∞ h)
    (hN : NormBound k s N h) (hn : n ≤ k) (I : Word n) (q : Phase) (i j : Fin 3) :
    mixed I s (fun p => diffusion s h p i j) q =
      ∫ u, K u i j * mixed I s h (shift s q u) := by
  have hq : q ∈ Metric.ball (0 : Phase) (‖q‖ + 1) := by simp
  have he := (diffusion_series_finite hs hh hN i j (‖q‖ + 1)).eq_iteratedFDerivWithin_of_uniqueDiffOn
    (m := n) (by exact_mod_cast hn) Metric.isOpen_ball.uniqueDiffOn hq
  rw [iteratedFDerivWithin_of_isOpen n Metric.isOpen_ball hq] at he
  have h' : NormBound n s N h := fun _ hm => hN (hm.trans hn)
  rw [mixed, ← he,
    ContinuousMultilinearMap.integral_apply (integrable_matrixSeries hs hh h' i j q)]
  rfl

/-- Estimate `eq:coeff` for χ = 1 with only Nₖ(h) finite. -/
theorem coefficient_estimate (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (s : ℝ), s ∈ Ioc 0 1 → ∀ h, ContDiff ℝ ∞ h →
      ∀ N : ℝ, NormBound k s N h → ∀ {n : ℕ}, n ≤ k → ∀ (I : Word n) (q : Phase) (i j : Fin 3),
      |mixed I s (fun p => diffusion s h p i j) q| ≤
        C * N * lam s q.1 q.2 ^ wCount I * potential s q.1 q.2 := by
  obtain ⟨C, hC, hb⟩ := coefficient_integral_estimate k
  refine ⟨C, hC, ?_⟩
  intro s hs h hh N hN n hn I q i j
  rw [mixed_diffusion_finite hs hh hN hn]
  exact hb s hs h hh N hN hn I q i j

/-- Every cutoff diffusion entry of a controlled smooth input is smooth. -/
theorem cut_coefficient_smooth (m : ℕ) (hs : s ∈ Ioc (0 : ℝ) 1) (hh : ContDiff ℝ ∞ h)
    (hb : ∀ b : ℕ, ∃ A, NormBound b s A h) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun p => cutMatrix (cutoff m) s h p i j) :=
  ((cutoff_smooth m).pow 2).mul (diffusion_smooth hs hh hb i j)

end Landau
