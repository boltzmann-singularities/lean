module

public import BoltzmannBlowup.Fluid.LerayFlight.Columns

/-!
# The entropy-production budget on sliding time intervals

For the time integration in Remark 4 (`sec:conclude`), the observation
window can be enlarged by a fixed amount covering the length of every
short flight. The measure of the set of starting times whose flight
visits a given time is bounded by the flight duration.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

open LerayEntropy Energy

variable {U W C ε l : ℝ} {e : ℕ → ℝ} {F : ℕ → Gas}

/-- Time density controlling both column integrals from the source estimate. -/
def budget (ε : ℝ) (G : Gas) (C R r : ℝ) :=
  rateEnergy ε G r + ballSize R * C

/-- Nonnegativity of the controlling density, at all times. -/
theorem budget_nonneg (ε : ℝ) (G : Gas) (hC : 0 ≤ C) (R r : ℝ) :
    0 ≤ budget ε G C R r :=
  add_nonneg (integral_nonneg fun _ => sq_nonneg _) (mul_nonneg measureReal_nonneg hC)

/-- The full rate is integrable in square at almost every time. -/
theorem rate_ae {G : Gas} (h : Renormalized ε 0 W G) :
    ∀ᵐ t ∂volume.restrict (Icc 0 W), RateInt ε G t :=
  (rate_slice h).mono fun _ ht => ht.int

/-- Uniform bound on every finite observation window from the entropy inequality. -/
theorem budget_window (h : Family e F C) (n : ℕ) (hW : 0 ≤ W) (R : ℝ) :
    Integrable (budget (e n) (F n) C R) (volume.restrict (Icc 0 W)) ∧
      (∫ r in Icc 0 W, budget (e n) (F n) C R r) ≤ C + W * (ballSize R * C) := by
  obtain ⟨hm,hl⟩ := h.rate_window n hW
  have hi := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  have hr : Integrable (rateEnergy (e n) (F n)) (volume.restrict (Icc 0 W)) :=
    hi.integral_prod_left
  have hc : Integrable (fun _ : ℝ => ballSize R * C) (volume.restrict (Icc 0 W)) :=
    integrable_const _
  refine ⟨hr.add hc,?_⟩
  unfold budget
  rw [integral_add hr hc,setIntegral_const,Real.volume_real_Icc_of_le hW,sub_zero,smul_eq_mul]
  exact add_le_add ((integral_prod _ hi).symm.trans_le hl) le_rfl

/-- Integration over all starting times of an interval of length l costs
at most l times the integral over the enlarged time window. -/
theorem sliding {g : ℝ → ℝ} (hg : Integrable g (volume.restrict (Icc 0 W)))
    (hn : ∀ r, 0 ≤ g r) (hl : 0 ≤ l) (hw : U + l ≤ W) :
    Integrable (fun t => ∫ r in Icc t (t+l), g r) (volume.restrict (Icc 0 U)) ∧
      (∫ t in Icc 0 U, ∫ r in Icc t (t+l), g r) ≤ l * ∫ r in Icc 0 W, g r := by
  let S := {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ p.1+l}
  let f := S.indicator (fun p : ℝ × ℝ => g p.2)
  let μ := volume.restrict (Icc 0 U)
  let ν := volume.restrict (Icc 0 W)
  have hS : MeasurableSet S := (measurableSet_le measurable_fst measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_fst.add_const _))
  have hi : Integrable f (μ.prod ν) := (hg.comp_snd μ).indicator hS
  have he : (fun t => ∫ r, f (t,r) ∂ν) =ᵐ[μ] (fun t => ∫ r in Icc t (t+l), g r) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hs : Icc t (t+l) ⊆ Icc 0 W :=
      Icc_subset_Icc ht.1 ((add_le_add_left ht.2 l).trans hw)
    have heq : (fun r => f (t,r)) = (Icc t (t+l)).indicator g := by
      ext r
      simp only [f,S,indicator,mem_Icc,mem_ofPred_eq]
    rw [heq,integral_indicator measurableSet_Icc]
    unfold ν
    rw [Measure.restrict_restrict_of_subset hs]
  refine ⟨hi.integral_prod_left.congr he,?_⟩
  rw [← integral_congr_ae he,← integral_prod _ hi,integral_prod_symm _ hi,← integral_const_mul]
  refine integral_mono hi.integral_prod_right (hg.const_mul _) (fun r => ?_)
  have heq : (fun t => f (t,r)) = (Icc (r-l) r).indicator (fun _ => g r) := by
    ext t
    simp only [f,S,indicator,mem_Icc,mem_ofPred_eq,sub_le_iff_le_add,and_comm]
  rw [heq,integral_indicator_const _ measurableSet_Icc,smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hn _)
  unfold μ
  rw [measureReal_restrict_apply measurableSet_Icc]
  refine (measureReal_mono inter_subset_left isCompact_Icc.measure_lt_top.ne).trans ?_
  rw [Real.volume_real_Icc_of_le (sub_le_self _ hl),sub_sub_cancel]


end BoltzmannBlowup.Fluid.LerayFlight
