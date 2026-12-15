module

public import BoltzmannBlowup.Fluid.Global.Strong

/-!
# Summability after taking slices

Remark 4 (`sec:conclude`). Twice applying the integral comparison for a
nonnegative series gives summable velocity errors for almost every
space-time point. A third use will handle the collision integral.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

namespace Global

/-- Summable integrals of nonnegative functions give summability
almost everywhere, without a pointwise majorant assumed in advance. -/
theorem ae_summable {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : ℕ → X → ℝ}
    (hi : ∀ n, Integrable (g n) μ) (hn : ∀ n x, 0 ≤ g n x)
    (hs : Summable (fun n => ∫ x, g n x ∂μ)) :
    ∀ᵐ x ∂μ, Summable (fun n => g n x) := by
  have hm (n) := (hi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have he : (∫⁻ x, (∑' n, ENNReal.ofReal (g n x)) ∂μ) =
      ENNReal.ofReal (∑' n, ∫ x, g n x ∂μ) := by
    rw [lintegral_tsum hm,ENNReal.ofReal_tsum_of_nonneg
      (fun n => integral_nonneg (hn n)) hs]
    exact tsum_congr fun n => (ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall (hn n))).symm
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm)
    (he.trans_lt ENNReal.ofReal_lt_top).ne] with x hx
  have hb : ∑' n, ‖g n x‖ₑ ≠ ⊤ := by
    simp_rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (hn _ _)]
    exact hx.ne
  exact (tsum_eNorm_ne_top_iff_summable_norm.mp hb).of_norm


variable {ε U R : ℝ} {f : Vel → Vel → ℝ} {a : ℕ → ℝ} {F : ℕ → Gas} {G : Gas}

/-- Summability of the velocity errors after integrating in space and time. -/
theorem Approximation.sum_on_ball (h : Approximation ε f a F) (hl : Limit f F G)
    (hU : 0 ≤ U) (hs : Summable (fun n => ∫ p, diff (F n) G p ∂cylinder U R)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 U), ∀ᵐ x ∂volume.restrict (Metric.closedBall (0:Vel) R),
      Summable (fun n => ∫ v, |F n t x v - G t x v|) := by
  have hi (n) : Integrable (diff (F n) G) (cylinder U R) := by
    have hx := h.strong hl hU R
    exact ((hx.terms n).sub hx.limit).abs
  have ht : ∀ᵐ t ∂volume.restrict (Icc 0 U),
      Summable (fun n => ∫ z, diff (F n) G (t,z) ∂Renormalized.localVolume R) := by
    refine ae_summable (fun n => (hi n).integral_prod_left)
      (fun _ _ => integral_nonneg fun _ => abs_nonneg _) (hs.congr fun n => ?_)
    exact integral_prod _ (hi n)
  filter_upwards [ht,ae_all_iff.mpr fun n => (hi n).prod_right_ae] with t ht hx
  refine ae_summable (fun n => (hx n).integral_prod_left)
    (fun _ _ => integral_nonneg fun _ => abs_nonneg _) (ht.congr fun n => ?_)
  exact integral_prod _ (hx n)

/-- Extract a single strictly increasing sequence, valid on all time intervals. -/
theorem Approximation.summable_velocity (h : Approximation ε f a F) (hl : Limit f F G) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ U ≥ (0:ℝ), ∀ᵐ t ∂volume.restrict (Icc 0 U),
      ∀ᵐ x, Summable (fun n => ∫ v, |F (σ n) t x v - G t x v|) := by
  obtain ⟨σ,hσ,hs⟩ := h.summable_subseq hl
  refine ⟨σ,hσ,fun U hU => ?_⟩
  have ht (N : ℕ) := (h.subseq hσ).sum_on_ball (hl.subseq hσ) hU (hs U hU N)
  filter_upwards [ae_all_iff.mpr ht] with t ht
  filter_upwards [ae_all_iff.mpr fun N =>
    (ae_restrict_iff' measurableSet_closedBall).mp (ht N)] with x hx
  obtain ⟨N,hN⟩ := exists_nat_ge ‖x‖
  exact hx N (by simpa only [Metric.mem_closedBall,dist_zero_right] using hN)

end Global

end BoltzmannBlowup.Fluid
