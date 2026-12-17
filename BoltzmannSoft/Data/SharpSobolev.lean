module

public import BoltzmannSoft.Data.SpatialScaling
public import BoltzmannSoft.Data.Sobolev
public import BoltzmannSoft.Data.Focus

/-!
# Sharpness of the initial Sobolev exponent

Section 1.2, the paragraph following `eq:sob` (1.4). Above s* the extra
positive power of the width absorbs the entire critical logarithm. This
leaves an inverse cubic lower bound on the spatial Fourier
integral, which is insufficient in dimension three. The main results are
`datum_spatial_sobolev_iff` and `datum_phase_sobolev_iff`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace BoltzmannSoft

/-- Every positive power of D(V) dominates any positive power of the
profile logarithm. The comparison is uniform even at low velocities. -/
theorem log_power_le_width_power (k : Kernel) {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, Real.log (Real.exp 1 + bracket v) ^ p ≤ C * width k v ^ r := by
  let b := widthExponent k * r / p
  have hb : 0 < b := div_pos (mul_pos (widthExponent_pos k) hr) hp
  let c := (Real.exp 1 + 1) ^ b / b
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c ^ p, by positivity, fun v => ?_⟩
  have hV := bracket_pos v
  have hL := profile_log_pos v
  have hw : bracket v ^ widthExponent k ≤ width k v :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (one_le_profile_log v) (by norm_num))
  have h : Real.log (Real.exp 1 + bracket v) ≤ c * bracket v ^ b := by
    unfold c
    rw [div_mul_eq_mul_div, le_div_iff₀ hb, ← Real.mul_rpow (by positivity) hV.le]
    apply le_trans _ (Real.rpow_le_rpow (show 0 ≤ Real.exp 1 + bracket v by positivity)
      (show Real.exp 1 + bracket v ≤ (Real.exp 1 + 1) * bracket v by
        nlinarith only [mul_le_mul_of_nonneg_left (one_le_bracket v) (Real.exp_pos 1).le]) hb.le)
    rw [Real.rpow_def_of_pos (by positivity)]
    linarith only [Real.add_one_le_exp (Real.log (Real.exp 1 + bracket v) * b)]
  apply (Real.rpow_le_rpow hL.le h hp.le).trans
  rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul hV.le,
    show b * p = widthExponent k * r from div_mul_cancel₀ _ hp.ne', Real.rpow_mul hV.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hw hr.le) (by positivity)

/-- The supercritical velocity factor dominates a positive multiple of
V⁻³ uniformly in v. This argument allows 2s-3 to be negative. -/
theorem sobolev_weight_supercritical (k : Kernel) {s : ℝ} (hs : sobolevIndex k < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, c / bracket v ^ 3 ≤
      profile k v ^ 2 * width k v ^ (2 * s - 3) := by
  let r := 2 * (s - sobolevIndex k)
  have hr : 0 < r := mul_pos two_pos (sub_pos.mpr hs)
  have hp : 0 < sobolevLogPower k := by linarith only [sobolev_log_power k]
  obtain ⟨C,hC,h⟩ := log_power_le_width_power k hp hr
  refine ⟨C⁻¹, by positivity, fun v => ?_⟩
  have hD := width_pos k v
  have hV := bracket_pos v
  have hL := profile_log_pos v
  rw [show 2 * s - 3 = (2 * sobolevIndex k - 3) + r by unfold r; ring,
    Real.rpow_add hD, ← mul_assoc, sobolev_weight_eq]
  have ht := h v
  field_simp
  linarith only [ht]

/-- The spatial H^s norm squared fails to be integrable in velocity
whenever s lies strictly above the threshold. -/
theorem datum_spatial_slice_not_integrable (k : Kernel) {d s : ℝ}
    (hd : 0 < d) (hs : sobolevIndex k < s) :
    ¬ Integrable (fun v => ∫ ξ, spatialEnergy s (fun z => datum k d z.1 z.2) (ξ,v)) := by
  have hs₀ : 0 ≤ s := by linarith only [hs, (sobolev_index_bounds k).1]
  obtain ⟨A,_,hA,_,ha⟩ := datum_spatial_slice_scaling hs₀
  obtain ⟨c,hc,hc'⟩ := sobolev_weight_supercritical k hs
  apply not_integrable_of_shell_lower (c := A * (d ^ 2 * c) / 64) (by positivity)
  intro n v _ hv
  obtain ⟨hV,hV'⟩ := shell_bracket hv
  have hb : ((n:ℝ)+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hu : c / (4 * (2:ℝ) ^ n) ^ 3 ≤ c / bracket v ^ 3 :=
    div_le_div_of_nonneg_left hc.le (by positivity) (pow_le_pow_left₀ hV.le hV' _)
  refine le_trans ?_ (ha k d v).2.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hu.trans (hc' v)) (sq_nonneg d)) hA.le)
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity))
  exact le_of_eq (by ring)

/-- The mixed spatial L²_v H^s_x norm of the initial datum is finite
exactly at and below s*. -/
theorem datum_spatial_sobolev_iff (k : Kernel) {d : ℝ} (hd : 0 < d) (s : ℝ) :
    Integrable (spatialEnergy s (fun z => datum k d z.1 z.2)) (volume.prod volume) ↔
      s ≤ sobolevIndex k := by
  have hm := (datum_smooth k d).continuous.measurable
  constructor
  · intro hi
    by_contra! hs
    exact datum_spatial_slice_not_integrable k hd hs hi.integral_prod_right
  · intro hs
    have h₀ : 0 ≤ sobolevIndex k := by linarith only [(sobolev_index_bounds k).1]
    have hi := spatialEnergy_integrable hm (datum_phase_sobolev k d) h₀ le_rfl
    have hf := spatialTransform_measurable hm.complex_ofReal
    refine hi.mono' (by apply Measurable.aestronglyMeasurable; unfold spatialEnergy; fun_prop)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (spatialEnergy_nonneg ..)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _)) hs) (sq_nonneg _)

/-- The same exact threshold holds for the full six-dimensional H^s space. -/
theorem datum_phase_sobolev_iff (k : Kernel) {d : ℝ} (hd : 0 < d) (s : ℝ) :
    IntegrablePhaseSobolev s (fun z => datum k d z.1 z.2) ↔ s ≤ sobolevIndex k := by
  have hm := (datum_smooth k d).continuous.measurable
  constructor
  · intro hi
    by_contra! hs
    have h₀ : 0 ≤ s := by linarith only [hs, (sobolev_index_bounds k).1]
    exact hs.not_ge ((datum_spatial_sobolev_iff k hd s).mp
      (spatialEnergy_integrable hm hi h₀ le_rfl))
  · intro hs
    obtain ⟨hi,h₂,hE⟩ := datum_phase_sobolev k d
    have hf := phase_fourier_measurable hm.complex_ofReal
    refine ⟨hi,h₂,hE.mono' ?_ (Eventually.of_forall fun z => ?_)⟩
    · apply Measurable.aestronglyMeasurable
      unfold phaseWeight
      fun_prop
    · unfold phaseWeight
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
        ((le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))) hs)
        (sq_nonneg _)

end BoltzmannSoft
