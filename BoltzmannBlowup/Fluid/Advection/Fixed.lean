module

public import BoltzmannBlowup.Fluid.Advection.Series

/-!
# Summing the temperature equation

For §2 (`sec:regular`), the exact fixed-point identity `fixed` follows
by interchanging the geometric series first with Gaussian integration
and then with the time integral. The integrability bounds are uniform
on the closed slab.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Thermal.Advection

open scoped ContDiff
open BoltzmannBlowup.Fluid.Regular
open Pressure (D lap Idx Scalar jet)
open Expansion (xDeriv_append)

variable {S t s : ℝ} {U : Field} {p : Scalar} {F : ℕ → Scalar} {ψ : Vel → ℝ}

private theorem exchange {α : Type} [MeasurableSpace α] {μ : Measure α}
    {G : ℕ → α → ℝ} {b : ℕ → ℝ} {w : α → ℝ} (hi : ∀ m, Integrable (G m) μ)
    (hb : Summable b) (hw : Integrable w μ)
    (h : ∀ m, ∀ᵐ a ∂μ, ‖G m a‖ ≤ b m * w a) :
    (∑' m, ∫ a, G m a ∂μ) = ∫ a, ∑' m, G m a ∂μ := by
  apply integral_tsum_of_summable_integral_norm hi
  refine (hb.mul_right (∫ a, w a ∂μ)).of_norm_bounded fun m => ?_
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),← integral_const_mul]
  exact integral_mono_ae (hi m).norm (hw.const_mul _) (h m)

/-- The propagated drift terms sum to the propagated drift of the sum. -/
theorem Series.heat_source (h : Series S F) (hu : HydroSolution S U p)
    (hs : s ∈ Icc 0 S) (t : ℝ) (x : Vel) :
    (∑' m, heat t (source U (F m) s) x) = heat t (source U (total F) s) x := by
  obtain ⟨B,_,hb⟩ := h.source_majorant hu
  have hi (m : ℕ) := heat_integrable (regular_slice
    (source_regular hu (bounded_of_regular (h.regular m))) hs) t x
  have he := exchange hi (geometric B) integrable_M (fun m => ae_of_all _ fun y => by
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (M_pos y)]
    exact mul_le_mul_of_nonneg_right (hb m s hs _) (M_pos y).le)
  refine he.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
  dsimp only
  rw [h.source_sum hu hs,tsum_mul_right]

/-- The time integral can be evaluated term by term. -/
theorem Series.response_source (h : Series S F) (hu : HydroSolution S U p)
    (ht : t ∈ Icc 0 S) (x : Vel) :
    (∑' m, response (source U (F m)) t x) = response (source U (total F)) t x := by
  obtain ⟨B,_,hb⟩ := h.source_majorant hu
  have hi (m : ℕ) := kernel_integrable (bounded_of_regular
    (source_regular hu (bounded_of_regular (h.regular m)))) ht x
  have he := exchange (fun m => (hi m).integrable) (geometric B)
    (integrableOn_const (C := (1:ℝ)) measure_Icc_lt_top.ne).integrable (fun m => by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs,mul_one]
      exact heat_bound (hb m s (Icc_subset_Icc le_rfl ht.2 hs)) _ _)
  refine he.trans (setIntegral_congr_fun measurableSet_Icc fun s hs => ?_)
  exact h.heat_source hu (Icc_subset_Icc le_rfl ht.2 hs) (t - s) x

/-- The sum of successive approximations is a fixed point of the
inhomogeneous heat equation with its own drift source. -/
theorem fixed (hS : 0 < S) (hu : HydroSolution S U p) (hp : Seed ψ)
    (ht : t ∈ Icc 0 S) :
    total (term U ψ) t = driven ψ (source U (total (term U ψ))) t := by
  have h := term_series hS hu hp
  funext x
  have hs : Summable (fun m => term U ψ m t x) := h.summable ht [] x
  rw [total,hs.tsum_eq_zero_add]
  change heat t ψ x + (∑' m, response (source U (term U ψ m)) t x) = _
  rw [h.response_source hu ht]
  rfl

end BoltzmannBlowup.Fluid.Thermal.Advection
