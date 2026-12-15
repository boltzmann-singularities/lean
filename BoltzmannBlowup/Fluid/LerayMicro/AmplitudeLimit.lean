module

public import BoltzmannBlowup.Fluid.LerayMicro.Amplitude
public import BoltzmannBlowup.Fluid.LerayMicro.Main

/-!
# Amplitude-weighted fluctuations vanish locally

In Remark 4 (`sec:conclude`), a fixed positive threshold controls
the region of large local energy. The microscopic part goes to zero
without this threshold. Here we combine both conclusions and then
let the auxiliary parameter in Young's inequality tend to zero.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro

open Averaging LerayAveraging LerayEntropy Energy

variable {K C U R ε a : ℝ} {H : Gas} {G : ℕ → Gas} {e : ℕ → ℝ}

/-- Deviation estimate after integration in space and time. -/
theorem Control.deviation_estimate (h : Control C H) (hU : 0 ≤ U)
    (ha : 0 < a) (ε R : ℝ) :
    (∫ p, deviationCost ε H p ∂cylinder U R) ≤
      2 * (∫ p, field (residual H) p ^ 2 ∂cylinder U R) +
      (a * shapeCost) * (U*C) + a⁻¹ * (∫ p, high ε 1 H p ∂cylinder U R) := by
  have hl : box U R ≤ slab U := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hi := h.deviationCost_int hU ε R
  have hj := (h.residual_int hU).mono_measure (cylinder_le U R)
  have ht := (h.high_int zero_lt_one ε hU).mono_measure (cylinder_le U R)
  have hd := h.density_slab hU
  have hs := hj.integral_prod_left.const_mul 2
  have hx := (hd.1.mono_measure hl).const_mul (a * shapeCost)
  have hy := ht.integral_prod_left.const_mul a⁻¹
  rw [integral_prod _ hi,integral_prod _ hj,integral_prod _ ht]
  refine (integral_mono_ae hi.integral_prod_left ((hs.add hx).add hy) ?_).trans ?_
  · filter_upwards [ae_mono hl (h.fibres hU),hi.prod_right_ae] with z hh hc
    have he : (∫ v, high ε 1 H (z,v)) = fraction ε 1 H z * density H z := by
      simp only [high,integral_const_mul]
      rfl
    simp only [Pi.add_apply,he]
    exact h.deviation_fibre ha ε hh.memLp hc
  · rw [integral_add' (hs.add hx) hy,integral_add' hs hx,
      integral_const_mul,integral_const_mul,integral_const_mul]
    have he := (integral_mono_measure hl (ae_of_all _ (density_nonneg _)) hd.1).trans hd.2
    exact add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left he (mul_nonneg ha.le shapeCost_nonneg))) le_rfl

/-- Agreement of the square-root fluctuation before and after the time extension. -/
theorem field_extend (F : Gas) (ε U R : ℝ) :
    field (fluct ε (extend (U+1) F)) =ᵐ[cylinder U R] field (fluct ε F) := by
  have ht : ∀ᵐ p ∂cylinder U R, p.1.1 ∈ Icc 0 U :=
    Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc))
  filter_upwards [ht] with p hp
  have h₁ : p.1.1 ∈ Icc 0 (U+1) :=
    Icc_subset_Icc_right (le_add_of_nonneg_right zero_le_one) hp
  rw [field,field,fluct,fluct,extend_eq F h₁]

/-- Agreement of the weighted energy on the original time slab. -/
theorem deviation_extend (F : Gas) (ε U R : ℝ) :
    deviationCost ε (fluct ε (extend (U+1) F)) =ᵐ[cylinder U R] deviationCost ε (fluct ε F) := by
  filter_upwards [field_extend F ε U R] with p hp
  rw [deviationCost,deviationCost,amplitude,amplitude,hp]

/-- Integrability for the unextended family. -/
theorem deviation_int (h : LerayEntropy.Family e G C) (n : ℕ) (hU : 0 ≤ U) (R : ℝ) :
    Integrable (deviationCost (e n) (fluct (e n) (G n))) (cylinder U R) :=
  ((control_extend h n (add_nonneg hU zero_le_one)).deviationCost_int hU _ _).congr
    (deviation_extend ..)

/-- Choose a strictly positive coefficient to make a fixed cost small. -/
theorem small_multiple (D : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ a > (0:ℝ), a*D < δ := by
  have hi : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hd : Tendsto (fun a : ℝ => a*D) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using hi.mul_const D
  exact ((show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and
    (hd.eventually (gt_mem_nhds hδ))).exists

/-- Large relative changes carry asymptotically no fluctuation energy. -/
theorem deviation_zero (h : LerayEntropy.Family e G C)
    (hs : Short e (fun n => fluct (e n) (G n))) (hU : 0 < U) (hR : 0 < R) :
    Tendsto (fun n => ∫ p, deviationCost (e n) (fluct (e n) (G n)) p ∂cylinder U R)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hη : 0 < δ/3 := by positivity
  obtain ⟨b,hb,hd⟩ := small_multiple (shapeCost*(U*C)) hη
  have hq := (h.high_density hs hU hR zero_lt_one).const_mul b⁻¹
  rw [mul_zero] at hq
  have hm : ∀ᶠ n in atTop,
      (∫ p, field (residual (fluct (e n) (G n))) p ^ 2 ∂cylinder U R) ≤ δ/6 :=
    h.micro hs U R _ hU hR (by positivity)
  filter_upwards [hm,hq.eventually (gt_mem_nhds hη)] with n hn he
  have hl := (control_extend h n (add_nonneg hU.le zero_le_one)).deviation_estimate
    hU.le hb (e n) R
  rw [integral_congr_ae (deviation_extend _ _ _ _),residual_extend,
    ← (high_density h n hU.le zero_lt_one R).2] at hl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg
    (integral_nonneg (deviationCost_nonneg _ _))]
  exact hl.trans_lt (by linarith only [hd,he,hn])

end BoltzmannBlowup.Fluid.LerayMicro
