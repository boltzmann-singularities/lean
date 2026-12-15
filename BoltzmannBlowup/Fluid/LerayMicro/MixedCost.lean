module

public import BoltzmannBlowup.Fluid.LerayMicro.Multiplier

/-!
# The quadratic remainder in the renormalised source

Local energy may concentrate in space in Remark 4 (`sec:conclude`).
The first square-root factor is bounded at the equilibrium scale,
so its product with the second factor costs at most a Gaussian
average of the amplitude times the local energy.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro.Source

open Averaging LerayAveraging LerayEntropy LerayEntropy.Dynamic Energy

/-- Polynomial observation of the Maxwellian. -/
def weight (W : Vel → ℝ) (v : Vel) := W v ^ 2 * M v

/-- The amplitude of the density ratio tested against a weighted
Maxwellian on one velocity fibre. -/
def mix (W : Vel → ℝ) (ε : ℝ) (H : Gas) (z : ST) (v : Vel) :=
  weight W v * amplitude ε H (z,v)

/-- Cost of the product of the two non-equilibrium factors. -/
def mixed (W : Vel → ℝ) (ε : ℝ) (H : Gas) (z : ST) :=
  (∫ v, mix W ε H z v) * density H z

variable {C U R ε a : ℝ} {W : Vel → ℝ} {G : ℕ → Gas} {e : ℕ → ℝ} {H : Gas} {z : ST}

/-- Integrability of any polynomially weighted Maxwellian. -/
theorem weight_int (hw : Function.HasTemperateGrowth W) : Integrable (weight W) :=
  integrable_mul_M (hw.pow 2)

/-- The amplitude weight is nonnegative. -/
theorem mix_nonneg (W : Vel → ℝ) (ε : ℝ) (H : Gas) (z : ST) (v : Vel) :
    0 ≤ mix W ε H z v :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (M_pos v).le) (amplitude_mem ..).1

/-- The mixed cost is nonnegative on every fibre. -/
theorem mixed_nonneg (W : Vel → ℝ) (ε : ℝ) (H : Gas) (z : ST) :
    0 ≤ mixed W ε H z :=
  mul_nonneg (integral_nonneg (mix_nonneg W ε H z)) (density_nonneg ..)

/-- The mixed cost has an integrable velocity factor on every measurable fibre. -/
theorem mix_int (hw : Function.HasTemperateGrowth W) (hm : Measurable (H z.1 z.2)) (ε : ℝ) :
    Integrable (mix W ε H z) := by
  have hh : Measurable (fun v => amplitude ε H (z,v)) :=
    measurable_const.min (((hm.pow_const 2).const_mul _).div continuous_M.measurable)
  have he : Measurable (mix W ε H z) :=
    ((hw.1.continuous.measurable.pow_const 2).mul continuous_M.measurable).mul hh
  refine (weight_int hw).mono' he.aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mix_nonneg ..)]
  exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (M_pos v).le) (amplitude_mem ..).2

/-- Measurability in time and space before restriction. -/
theorem mixed_meas (h : Control C H) (hw : Function.HasTemperateGrowth W) (ε : ℝ) :
    Measurable (mixed W ε H) := by
  have hh : Measurable (fun p : ST × Vel => mix W ε H p.1 p.2) :=
    (((hw.1.continuous.measurable.pow_const 2).mul continuous_M.measurable).comp
      measurable_snd).mul (h.amplitude_meas ε)
  exact hh.stronglyMeasurable.integral_prod_right'.measurable.mul h.density_meas

/-- A Young inequality separates a small multiple of the energy
and the high-concentration fraction. -/
theorem mixed_le (h : Control C H) (hw : Function.HasTemperateGrowth W)
    (hh : MemLp (H z.1 z.2) 2 volume) (ha : 0 < a) (ε : ℝ) :
    mixed W ε H z ≤ (a * (∫ v, W v ^ 4 * M v)) * density H z +
      a⁻¹ * (fraction ε 1 H z * density H z) := by
  have h₁ := (integrable_mul_M (hw.pow 4)).const_mul a
  have hc := h.amplitude_fibre ε hh
  have h₂ := hc.1.const_mul a⁻¹
  have hm : Measurable (H z.1 z.2) := h.meas.comp (f := fun v => (z,v)) (by fun_prop)
  have he : (∫ v, mix W ε H z v) ≤ a * (∫ v, W v ^ 4 * M v) + a⁻¹ * fraction ε 1 H z := by
    refine (integral_mono (mix_int (z := z) (H := H) hw hm ε) (h₁.add h₂) ?_).trans ?_
    · intro v
      have hb := mul_le_mul_of_nonneg_right (amplitude_young ha (W v ^ 2)
        (amplitude_mem ε H (z,v))) (M_pos v).le
      have hn := mix_nonneg W ε H z v
      simp only [Pi.add_apply,Pi.pow_apply,mix,weight] at hn ⊢
      linarith only [hb,hn]
    · rw [integral_add' h₁ h₂,integral_const_mul,integral_const_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hc.2 (by positivity))
  unfold mixed
  exact (mul_le_mul_of_nonneg_right he (density_nonneg ..)).trans_eq (by ring)

/-- The time extension does not change the mixed cost on the slab. -/
theorem mixed_extend (W : Vel → ℝ) (ε : ℝ) (F : Gas) (U R : ℝ) :
    mixed W ε (fluct ε (extend (U+1) F)) =ᵐ[box U R] mixed W ε (fluct ε F) := by
  have ht : ∀ᵐ z ∂box U R, z.1 ∈ Icc 0 U :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [ht] with z hz
  have he := Icc_subset_Icc_right (le_add_of_nonneg_right zero_le_one) hz
  simp only [mixed,density,mix,amplitude,field,fluct,extend_eq _ he]

/-- Integrating the two Young terms uses the energy and the local
high-density cost. -/
theorem mixed_bound (h : LerayEntropy.Family e G C) (hU : 0 ≤ U)
    (hw : Function.HasTemperateGrowth W) (ha : 0 < a) (R : ℝ) (n : ℕ) :
    let H := fluct (e n) (G n)
    Integrable (mixed W (e n) H) (box U R) ∧
    (∫ z, mixed W (e n) H z ∂box U R) ≤ (a * (∫ v, W v ^ 4 * M v)) * (U*C) +
      a⁻¹ * (∫ z, fraction (e n) 1 H z * density H z ∂box U R) := by
  intro H
  have ht := control_extend h n (add_nonneg hU zero_le_one)
  have hx := mixed_extend W (e n) (G n) U R
  have hl : box U R ≤ slab U := Measure.prod_mono le_rfl Measure.restrict_le_self
  have he := density_bounds h n hU
  have hd := (he.1.mono_measure hl).const_mul (a * ∫ v, W v ^ 4 * M v)
  have hr := (high_density h n hU zero_lt_one R).1.const_mul a⁻¹
  have hb : ∀ᵐ z ∂box U R, mixed W (e n) H z ≤
      (a * (∫ v, W v ^ 4 * M v)) * density H z +
      a⁻¹ * (fraction (e n) 1 H z * density H z) := by
    have hi : ∀ᵐ z ∂box U R, z.1 ∈ Icc 0 U :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hx,hi,ae_mono hl (ht.fibres hU)] with z hz hi' hh
    have hq := mixed_le ht hw hh.memLp ha (e n)
    rw [hz,fraction,density_extend hi'] at hq
    exact hq
  have hm : Integrable (mixed W (e n) H) (box U R) := by
    refine (hd.add hr).mono' ((mixed_meas ht hw _).aestronglyMeasurable.congr hx) ?_
    filter_upwards [hb] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (mixed_nonneg ..)]
    exact hz
  refine ⟨hm,(integral_mono_ae hm (hd.add hr) hb).trans ?_⟩
  rw [integral_add' hd hr,integral_const_mul,integral_const_mul]
  have hp : 0 ≤ a * (∫ v, W v ^ 4 * M v) :=
    mul_nonneg ha.le (integral_nonneg fun v => mul_nonneg (by positivity) (M_pos v).le)
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((integral_mono_measure hl (ae_of_all _ (density_nonneg _)) he.1).trans he.2) hp) le_rfl

/-- The quadratic product contributes a vanishing error on every box. -/
theorem mixed_zero (h : LerayEntropy.Family e G C) (hU : 0 < U) (hR : 0 < R)
    (hw : Function.HasTemperateGrowth W) :
    Tendsto (fun n => ∫ z, mixed W (e n) (fluct (e n) (G n)) z ∂box U R)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨a,ha,hb⟩ := small_multiple ((∫ v, W v ^ 4 * M v) * (U*C)) (half_pos hδ)
  have he := (h.high_density h.short hU hR zero_lt_one).const_mul a⁻¹
  rw [mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds (half_pos hδ))] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (mixed_nonneg W _ _))]
  exact (mixed_bound h hU.le hw ha R n).2.trans_lt (by linarith only [hb,hn])

end BoltzmannBlowup.Fluid.LerayMicro.Source
