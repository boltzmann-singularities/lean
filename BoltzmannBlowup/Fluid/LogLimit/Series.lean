module

public import BoltzmannBlowup.Fluid.LogLimit.Diagonal
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Summability along almost all free trajectories

In Remark 4 (`sec:conclude`), each cost is global in phase space but
controls a logarithmic difference only on an expanding box. Integrating
the sum of costs over initial points gives both almost everywhere
convergence of the series and an integral estimate for its tails.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace BoltzmannBlowup.Fluid.Global

namespace LogLimit

/-- Sum of all costs from index `i` onwards. -/
def remainder (E : ℕ → Phase → ℝ) (i : ℕ) (z : Phase) : ℝ :=
  ∑' k, E (k+i) z

/-- Geometric upper bound for each integrated tail. -/
def geometric (i : ℕ) : ℝ := ∑' k, (1/2:ℝ)^(k+i)

/-- The integrated upper bounds tend to zero. -/
theorem geometric_zero : Tendsto geometric atTop (𝓝 0) :=
  tendsto_sum_nat_add (fun n => (1/2:ℝ)^n)

variable {ε : ℝ} {F : ℕ → Gas} {E : ℕ → Phase → ℝ}

/-- Integral estimate in the nonnegative extended reals, without yet
assuming convergence of the series. -/
theorem Budget.total (h : Budget ε F E) (i : ℕ) :
    (∫⁻ z, ∑' k, ENNReal.ofReal (E (k+i) z) ∂volume.prod volume) ≤
      ENNReal.ofReal (geometric i) := by
  have hs : Summable (fun k : ℕ => (1/2:ℝ)^(k+i)) :=
    (summable_nat_add_iff i).mpr summable_geometric_two
  rw [lintegral_tsum (fun k =>
    (h.integrable (k+i)).aestronglyMeasurable.aemeasurable.ennreal_ofReal),
    geometric, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
  refine tsum_le_tsum fun k => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (h.integrable (k+i))
    (ae_of_all _ (h.nonneg (k+i)))]
  exact ENNReal.ofReal_le_ofReal (h.le _)

/-- The trajectory costs are summable at almost every initial point. -/
theorem Budget.summable (h : Budget ε F E) :
    ∀ᵐ z ∂volume.prod volume, Summable (fun k => E k z) := by
  have hs := ae_lt_top' (AEMeasurable.tsum (fun k =>
    (h.integrable (k+0)).aestronglyMeasurable.aemeasurable.ennreal_ofReal))
    ((h.total 0).trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [hs] with z hz
  have he : ∑' k, ‖E k z‖ₑ ≠ ∞ := by
    simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (h.nonneg _ _)]
    exact hz.ne
  exact (tsum_eNorm_ne_top_iff_summable_norm.mp he).of_norm

/-- Nonnegativity of the cost remainder. -/
theorem Budget.remainder_nonneg (h : Budget ε F E) (i : ℕ) (z : Phase) :
    0 ≤ remainder E i z := tsum_nonneg fun _ => h.nonneg _ _

/-- The integrated cost from a given step onwards is at most the
corresponding geometric tail. -/
theorem Budget.remainder_integral (h : Budget ε F E) (i : ℕ) :
    Integrable (remainder E i) (volume.prod volume) ∧
    (∫ z, remainder E i z ∂volume.prod volume) ≤ geometric i := by
  let R (z : Phase) := ∑' k, ENNReal.ofReal (E (k+i) z)
  have hm : AEMeasurable R (volume.prod volume) :=
    AEMeasurable.tsum fun k =>
      (h.integrable (k+i)).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hf : ∫⁻ z, R z ∂volume.prod volume ≠ ∞ :=
    ((h.total i).trans_lt ENNReal.ofReal_lt_top).ne
  have he : (fun z => (R z).toReal) =ᵐ[volume.prod volume] remainder E i := by
    filter_upwards [h.summable] with z hz
    have hs := (summable_nat_add_iff i).mpr hz
    rw [show R z = ENNReal.ofReal (remainder E i z) from
      (ENNReal.ofReal_tsum_of_nonneg (fun k => h.nonneg (k+i) z) hs).symm]
    exact ENNReal.toReal_ofReal (h.remainder_nonneg i z)
  refine ⟨(integrable_toReal_of_lintegral_ne_top hm hf).congr he,?_⟩
  rw [← integral_congr_ae he, integral_toReal hm (ae_lt_top' hm hf)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.total i)).trans_eq
    (ENNReal.toReal_ofReal (tsum_nonneg fun _ => by positivity))

end LogLimit
end BoltzmannBlowup.Fluid.Global
