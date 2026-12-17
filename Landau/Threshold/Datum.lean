module

public import Landau.Threshold.Main
public import Landau.Data.Moments
public import Landau.Data.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# The threshold applied to the focusing datum

For the analytic family (1.2), the supremum on each velocity section
is attained on the focusing ray. The divergence proved for the free
profile persists on the exterior of the unit ball. Thus the actual
datum cannot lie in the mixed homogeneous Sobolev class of any order
strictly above two.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Landau.Threshold

/-- Initial data in the uncurried convention used for the energy and
mixed Sobolev seminorms. -/
def input (ε : ℝ) (q : Phase) : ℝ := datum ε q.1 q.2

variable {ε σ : ℝ}

/-- For a continuous section the essential supremum bounds every value,
since each nonempty open set has positive volume. -/
theorem le_sectionSup {F : Phase → ℝ} {v : Vel} (hf : Continuous (fun x => F (x, v))) (x : Vel) :
    ‖F (x, v)‖ₑ ≤ sectionSup F v := by
  have h : (fun z => min ‖F (z, v)‖ₑ (sectionSup F v)) = fun z => ‖F (z, v)‖ₑ := by
    apply (Continuous.ae_eq_iff_eq volume (hf.eNorm.min continuous_const) hf.eNorm).mp
    filter_upwards [ENNReal.ae_le_essSup (fun z => ‖F (z, v)‖ₑ)] with z hz
    exact min_eq_left hz
  exact min_eq_left_iff.mp (congrFun h x)

/-- The essential supremum of the focusing datum is attained at x = −v. -/
theorem sectionSup_input (hε : 0 < ε) (v : Vel) :
    sectionSup (input ε) v = ENNReal.ofReal (datum ε (-v) v) := by
  have hc : Continuous (fun x => input ε (x, v)) :=
    (datum_analytic ε).continuous.comp (continuous_id'.prodMk continuous_const)
  have he : datum ε (-v) v = ε * B (bracket v) := by rw [datum, neg_add_cancel, P_zero_left]
  apply le_antisymm
  · rw [he]
    refine essSup_le_of_ae_le _ (ae_of_all _ fun x => ?_)
    change ‖datum ε x v‖ₑ ≤ ENNReal.ofReal (ε * B (bracket v))
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (datum_pos hε _ _)]
    exact ENNReal.ofReal_le_ofReal ((datum_spatial_max hε.le v).2 ⟨x, rfl⟩)
  · have h := le_sectionSup hc (-v)
    rwa [input, Real.eNorm_eq_ofReal_abs, abs_of_pos (datum_pos hε _ _)] at h

/-- Initial energy is finite for every positive amplitude. -/
theorem energy_input (hε : 0 < ε) : Integrable (energyDensity (input ε)) := by
  have hm : Measurable (energyDensity (input ε)) :=
    (measurable_snd.norm.pow_const (2 : ℕ)).mul (datum_analytic ε).continuous.measurable
  refine (initial_moments_integrable ε).mono' hm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
  have hp := datum_pos hε q.1 q.2
  unfold energyDensity input
  rw [Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_right _ hp.le
  rw [bracket_sq]
  linarith only [sq_nonneg ‖q.1‖]

private theorem focus_measurable (ε : ℝ) :
    Measurable (fun v : Vel => ‖v‖⁻¹ * datum ε (-v) v) :=
  measurable_norm.inv.mul ((datum_analytic ε).continuous.comp
    (continuous_neg.prodMk continuous_id')).measurable

/-- The divergence is entirely due to high velocities. -/
theorem locally_integrable_focus (hε : 0 < ε) :
    IntegrableOn (fun v : Vel => ‖v‖⁻¹ * datum ε (-v) v) (exterior 1)ᶜ := by
  rw [compl_exterior]
  refine IntegrableOn.mono_set (s := Metric.closedBall (0 : Vel) 1)
    (integrableOn_ball_of_norm_le_rpow (by simp [Vel]) (C := ε) (α := 1)
      (by simp [Vel]) ?_ (focus_measurable ε).aestronglyMeasurable)
    (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))
  refine ae_of_all _ fun v => ?_
  have hp := datum_pos hε (-v) v
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg_one, mul_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hε.le
    ((P_le_B _ _).trans (B_le_one (one_le_bracket _)))) (inv_nonneg.mpr (norm_nonneg _))

/-- The focusing data violate the conclusion of the supercritical estimate. -/
theorem freeTail_input (hε : 0 < ε) : freeTail (input ε) = ⊤ := by
  by_contra h
  have he : freeTail (input ε) = ∫⁻ v in exterior 1,
      ENNReal.ofReal (‖v‖⁻¹ * datum ε (-v) v) := by
    refine lintegral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [sectionSup_input hε, ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg _))]
  have hi : IntegrableOn (fun v : Vel => ‖v‖⁻¹ * datum ε (-v) v) (exterior 1) := by
    refine ⟨(focus_measurable ε).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun v => mul_nonneg (inv_nonneg.mpr (norm_nonneg v))
        (datum_pos hε (-v) v).le)).mpr ?_⟩
    rw [← he]
    exact lt_top_iff_ne_top.mpr h
  have hall := hi.union (locally_integrable_focus hε)
  rw [union_compl_self, integrableOn_univ] at hall
  exact not_integrable_coulomb_datum hε hall

/-- No positive amplitude in (1.2) can have strictly more than two
spatial homogeneous Sobolev derivatives in L² of velocity. -/
theorem input_not_higher (hε : 0 < ε) (hσ : 2 < σ) :
    ¬ Integrable (sobolevDensity σ (input ε)) := by
  intro hs
  exact (freeTail_lt_top hσ (energy_input hε) hs).ne (freeTail_input hε)

end Landau.Threshold
