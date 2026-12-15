module

public import BoltzmannBlowup.Fluid.LerayMicro.AmplitudeLimit

/-!
# Weighted truncation and large relative deviations

For Remark 4 (`sec:conclude`), the uniform bound for clipped energies
requires only square integrability of the velocity factor in the
Maxwellian measure. Applying it to the squared weight gives strong
decay for large relative changes, including all polynomial weights.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro

open Averaging LerayAveraging LerayEntropy Energy

variable {C U R a : ℝ} {G : ℕ → Gas} {e : ℕ → ℝ} {W : Vel → ℝ}

/-- Uniform weighted integrability of the capped square, with the
physical representatives on the original cylinder. -/
theorem clipped_integral (h : LerayEntropy.Family e G C)
    (hw : Weight W) (hU : 0 ≤ U) (R : ℝ) :
    ∃ B > (0:ℝ), ∀ n, let H := fluct (e n) (G n)
      Integrable (fun p => W p.2 * clipped (e n) H p) (cylinder U R) ∧
      (∫ p, W p.2 * clipped (e n) H p ∂cylinder U R) ≤ B := by
  obtain ⟨K,hK,hk⟩ := Spectral.gap
  refine ⟨|clipCost K U R C W|+1,by positivity,fun n => ?_⟩
  have ha := (data h n hU).clipped_estimate hk hK hw R
  have he : (fun p => W p.2 * clipped (e n) (fluct (e n) (extend U (G n))) p)
      =ᵐ[cylinder U R] fun p => W p.2 * clipped (e n) (fluct (e n) (G n)) p := by
    have ht : ∀ᵐ p ∂cylinder U R, p.1.1 ∈ Icc 0 U :=
      Measure.quasiMeasurePreserving_fst.ae
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc))
    filter_upwards [ht] with p hp
    simp only [clipped,field,fluct,extend_eq _ hp]
  exact ⟨ha.1.congr he,(integral_congr_ae he).symm.trans_le
    (ha.2.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))⟩

/-- A velocity-weighted cost confined to large relative amplitudes. -/
def weighted (W : Vel → ℝ) (ε : ℝ) (H : Gas) (p : ST × Vel) :=
  W p.2 * clipped ε H p * amplitude ε H p

/-- Nonnegativity of the weighted amplitude cost. -/
theorem weighted_nonneg (hw : ∀ v, 0 ≤ W v) (ε : ℝ) (H : Gas) (p : ST × Vel) :
    0 ≤ weighted W ε H p :=
  mul_nonneg (mul_nonneg (hw _) (clipped_nonneg ..)) (amplitude_mem ..).1

/-- Pointwise interpolation of two previously controlled costs. -/
theorem weighted_le (hw : ∀ v, 0 ≤ W v) (ha : 0 < a)
    (ε : ℝ) (H : Gas) (p : ST × Vel) :
    weighted W ε H p ≤ a * (W p.2 ^ 2 * clipped ε H p) + a⁻¹ * deviationCost ε H p := by
  have hh := mul_le_mul_of_nonneg_right (amplitude_young ha (W p.2) (amplitude_mem ε H p))
    (clipped_nonneg ε H p)
  have ht := mul_le_mul_of_nonneg_right (clipped_le ε H p)
    (mul_nonneg (inv_nonneg.mpr ha.le) (amplitude_mem ε H p).1)
  have hn := weighted_nonneg hw ε H p
  unfold weighted at hn
  unfold weighted deviationCost
  linarith only [hh,ht,hn]

/-- Joint measurable extension for the weighted amplitude cost. -/
theorem weighted_meas (h : LerayEntropy.Family e G C) (hm : Measurable W)
    (n : ℕ) (hU : 0 ≤ U) (R : ℝ) :
    AEStronglyMeasurable (weighted W (e n) (fluct (e n) (G n))) (cylinder U R) := by
  have ha := control_extend h n (add_nonneg hU zero_le_one)
  have hb : Measurable (weighted W (e n) (fluct (e n) (extend (U+1) (G n)))) :=
    ((hm.comp measurable_snd).mul ((ha.meas.pow_const _).min
      ((continuous_M.measurable.comp measurable_snd).div_const _))).mul (ha.amplitude_meas _)
  refine hb.aestronglyMeasurable.congr ?_
  filter_upwards [field_extend (G n) (e n) U R] with p hp
  rw [weighted,weighted,amplitude,amplitude,clipped,clipped,hp]

/-- Vanishing of the weighted large-amplitude cost for any measurable
nonnegative factor whose fourth power is Maxwell integrable. -/
theorem weighted_zero (h : LerayEntropy.Family e G C)
    (hs : Short e (fun n => fluct (e n) (G n))) (hU : 0 < U) (hR : 0 < R)
    (hm : Measurable W) (hn : ∀ v, 0 ≤ W v) (hw : Integrable (fun v => W v ^ 4 * M v)) :
    (∀ n, Integrable (weighted W (e n) (fluct (e n) (G n))) (cylinder U R)) ∧
    Tendsto (fun n => ∫ p, weighted W (e n) (fluct (e n) (G n)) p ∂cylinder U R)
      atTop (𝓝 0) := by
  have hw' : Weight (fun v => W v ^ 2) :=
    ⟨hm.pow_const 2,fun _ => sq_nonneg _,by simpa only [← pow_mul] using! hw⟩
  obtain ⟨B,_,hB⟩ := clipped_integral h hw' hU.le R
  have he (n : ℕ) (a : ℝ) (ha : 0 < a) :
      let H := fluct (e n) (G n)
      Integrable (weighted W (e n) H) (cylinder U R) ∧
      (∫ p, weighted W (e n) H p ∂cylinder U R) ≤
        a*B + a⁻¹ * (∫ p, deviationCost (e n) H p ∂cylinder U R) := by
    intro H
    have hi := (hB n).1.const_mul a
    have hj := (deviation_int h n hU.le R).const_mul a⁻¹
    have hb := weighted_le hn ha (e n) H
    have hf : Integrable (weighted W (e n) H) (cylinder U R) := by
      refine (hi.add hj).mono' (weighted_meas h hm n hU.le R) (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs,abs_of_nonneg (weighted_nonneg hn ..)]
      exact hb p
    refine ⟨hf,(integral_mono hf (hi.add hj) hb).trans ?_⟩
    rw [integral_add' hi hj,integral_const_mul,integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hB n).2 ha.le) le_rfl
  refine ⟨fun n => (he n 1 zero_lt_one).1,Metric.tendsto_nhds.mpr ?_⟩
  intro δ hδ
  obtain ⟨a,ha,hb⟩ := small_multiple B (half_pos hδ)
  have hd := (deviation_zero h hs hU hR).const_mul a⁻¹
  rw [mul_zero] at hd
  filter_upwards [hd.eventually (gt_mem_nhds (half_pos hδ))] with n hq
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (weighted_nonneg hn _ _))]
  exact (he n a ha).2.trans_lt (by linarith only [hb,hq])

end BoltzmannBlowup.Fluid.LerayMicro
