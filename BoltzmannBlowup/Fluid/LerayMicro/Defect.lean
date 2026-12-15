module

public import BoltzmannBlowup.Fluid.LerayMicro.Weighted

/-!
# Maxwellian-weighted cutoff errors

In the momentum balance for Remark 4 (`sec:conclude`), a bounded
cutoff which vanishes near the equilibrium ratio gives a negligible
L² error after division by ε. The argument also covers functions
vanishing to second order at the equilibrium ratio.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro

open Averaging LerayAveraging LerayEntropy Energy

/-- A bounded multiplier which vanishes to second order at ratio one. -/
structure Quadratic (q : ℝ → ℝ) : Prop where
  /-- Borel measurability of the multiplier. -/
  meas : Measurable q
  /-- The bound need only hold for the physical range. -/
  bound : ∃ B > (0:ℝ), ∀ z ≥ 0, |q z| ≤ B * min 1 ((Real.sqrt z - 1)^2)

/-- A cutoff vanishing up to a threshold strictly above one satisfies
the quadratic criterion. -/
theorem Quadratic.of_cutoff {q : ℝ → ℝ} {b D : ℝ}
    (hm : Measurable q) (hb : 1 < b) (hD : 0 < D)
    (hz : ∀ z ∈ Icc (0:ℝ) b, q z = 0) (hd : ∀ z ≥ 0, |q z| ≤ D) : Quadratic q := by
  have hs : 1 < Real.sqrt b := by simpa using Real.sqrt_lt_sqrt zero_le_one hb
  let a := min 1 ((Real.sqrt b - 1)^2)
  have ha : 0 < a := lt_min zero_lt_one (pow_pos (sub_pos.mpr hs) 2)
  refine ⟨hm,D/a,by positivity,fun z h => ?_⟩
  rcases le_total z b with h₁ | h₁
  · rw [hz z ⟨h,h₁⟩,abs_zero]
    exact mul_nonneg (by positivity) (le_min zero_le_one (sq_nonneg _))
  · have he : a ≤ min 1 ((Real.sqrt z - 1)^2) := min_le_min le_rfl
      (pow_le_pow_left₀ (sub_nonneg.mpr hs.le)
        (sub_le_sub (Real.sqrt_le_sqrt h₁) le_rfl) 2)
    refine (hd z h).trans ?_
    exact (div_mul_cancel₀ D ha.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left he (div_nonneg hD.le ha.le))

/-- Error in a velocity moment caused by the multiplier. -/
def defect (W : Vel → ℝ) (q : ℝ → ℝ) (ε : ℝ) (F : Gas) : Gas := fun t x v =>
  W v * sqrtM v * q (F t x v / M v) / ε

variable {C ε U R : ℝ} {F : Gas} {W : Vel → ℝ} {q : ℝ → ℝ}
  {e : ℕ → ℝ} {G : ℕ → Gas}

/-- Express the amplitude in terms of the physical density ratio. -/
theorem amplitude_ratio (hε : 0 < ε) (F : Gas) (p : ST × Vel) :
    amplitude ε (fluct ε F) p =
      min 1 ((Real.sqrt (field F p / M p.2) - 1)^2) := by
  rw [amplitude,Real.sqrt_div' _ (M_pos _).le]
  congr 1
  change ε^2 * ((Real.sqrt (field F p) - sqrtM p.2)/ε)^2 / M p.2 =
    (Real.sqrt (field F p) / sqrtM p.2 - 1)^2
  rw [← sqrtM_sq p.2]
  have hp := sqrtM_pos p.2
  field_simp

/-- The square of the defect is bounded by a weighted amplitude cost. -/
theorem defect_sq (hε : 0 < ε) {p : ST × Vel} (hf : 0 ≤ field F p)
    {B : ℝ} (hb : ∀ z ≥ 0, |q z| ≤ B * min 1 ((Real.sqrt z - 1)^2)) (W : Vel → ℝ) :
    field (defect W q ε F) p ^ 2 ≤
      B^2 * weighted (fun v => W v ^ 2) ε (fluct ε F) p := by
  have hq := pow_le_pow_left₀ (abs_nonneg _)
    (hb _ (div_nonneg hf (M_pos p.2).le)) 2
  rw [sq_abs,← amplitude_ratio hε F p] at hq
  have he := mul_le_mul_of_nonneg_left hq
    (show 0 ≤ W p.2 ^ 2 * M p.2 / ε^2 from
      div_nonneg (mul_nonneg (sq_nonneg _) (M_pos _).le) (sq_nonneg _))
  rw [weighted,clipped_eq hε]
  change (W p.2 * sqrtM p.2 * q (field F p / M p.2) / ε)^2 ≤ _
  rw [div_pow,mul_pow,mul_pow,sqrtM_sq]
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

/-- The defect on a slab is measurable in the completed measure. -/
theorem defect_meas (h : Renormalized ε 0 U F) (hw : Measurable W)
    (hq : Measurable q) (R : ℝ) :
    AEStronglyMeasurable (field (defect W q ε F)) (cylinder U R) := by
  have hm : Measurable (field (defect W q ε (extend U F))) :=
    (((hw.comp measurable_snd).mul (continuous_sqrtM.measurable.comp measurable_snd)).mul
      (hq.comp ((extend_meas h).div (continuous_M.measurable.comp measurable_snd)))).div_const _
  refine hm.aestronglyMeasurable.congr ?_
  have ht : ∀ᵐ p ∂cylinder U R, p.1.1 ∈ Icc 0 U :=
    Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc))
  filter_upwards [ht] with p hp
  simp only [field,defect,extend_eq F hp]

/-- The unextended physical density is nonnegative on every cylinder. -/
theorem field_nonnegative (h : Renormalized ε 0 U F) (R : ℝ) :
    ∀ᵐ p ∂cylinder U R, 0 ≤ field F p := by
  have ht : ∀ᵐ p ∂cylinder U R, p.1.1 ∈ Icc 0 U :=
    Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc))
  filter_upwards [ht,ae_mono (cylinder_le U R) (extend_nonneg h)] with p hp hn
  simpa only [field,extend_eq F hp] using hn

/-- Strong decay of the defect, with the L² membership for each index. -/
theorem defect_limit (h : LerayEntropy.Family e G C)
    (hs : Short e (fun n => fluct (e n) (G n))) (hU : 0 < U) (hR : 0 < R)
    (hw : Function.HasTemperateGrowth W) (hq : Quadratic q) :
    (∀ n, MemLp (field (defect W q (e n) (G n))) 2 (cylinder U R)) ∧
    Tendsto (fun n => ∫ p, field (defect W q (e n) (G n)) p ^ 2 ∂cylinder U R)
      atTop (𝓝 0) := by
  obtain ⟨B,_,hb⟩ := hq.bound
  let Z := fun v => W v ^ 2
  have hz : Function.HasTemperateGrowth Z := hw.pow 2
  obtain ⟨hi,he⟩ := weighted_zero h hs hU hR hz.1.continuous.measurable
    (fun _ => sq_nonneg _) (integrable_mul_M (hz.pow 4))
  have hm (n) := defect_meas (h.solution n U hU.le) hw.1.continuous.measurable hq.meas R
  have hh (n : ℕ) : ∀ᵐ p ∂cylinder U R, field (defect W q (e n) (G n)) p ^ 2 ≤
      B^2 * weighted Z (e n) (fluct (e n) (G n)) p :=
    (field_nonnegative (h.solution n U hU.le) R).mono fun _ hp => defect_sq (h.positive n) hp hb W
  have hf (n : ℕ) : Integrable (fun p => field (defect W q (e n) (G n)) p ^ 2) (cylinder U R) := by
    refine ((hi n).const_mul (B^2)).mono' ((hm n).pow 2) ?_
    filter_upwards [hh n] with p hp
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine ⟨fun n => (memLp_two_iff_integrable_sq (hm n)).mpr (hf n),?_⟩
  have ht := he.const_mul (B^2)
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) ht
  exact (integral_mono_ae (hf n) ((hi n).const_mul (B^2)) (hh n)).trans_eq
    (integral_const_mul ..)

end BoltzmannBlowup.Fluid.LerayMicro
