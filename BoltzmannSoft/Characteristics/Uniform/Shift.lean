module

public import BoltzmannSoft.Characteristics.Uniform.Profile

/-!
# Translated profiles in positive dimension at most three

For §2.1, `eq:shift` (2.3), we average with the radial weight of
`eq:line` (2.1) in a single integral over all radii. In `shift_integral`
the translation parameter c can be arbitrarily small. Either the
translated bracket is comparable to V, or the relative radius is at
least V/(2c). In the latter case the tail supplies exactly the factor
cⁿ needed for the change of variables. Local integrability in the
translated variable uses p < n. This covers Remark 4 (Dimension two).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace BoltzmannSoft.Uniform

open Parameters

variable {n : ℕ}

/-- Combined cost of the far and near regions of a translated profile. -/
def shiftCost (n : ℕ) (p δ : ℝ) : ℝ :=
  8 * radialCost n (p - δ) δ + 16 * radialCost n (n - p) δ

/-- Discard the logarithmic improvement when estimating the slow factor. -/
theorem profile_power (k : Parameters n) (y : Vel n) :
    profile k y ≤ bracket y ^ (-degree k) := by
  have h := Real.one_le_rpow (one_le_profile_log y) (by norm_num : (0 : ℝ) ≤ 9 / 10)
  rw [profile, Real.rpow_neg (bracket_pos y).le, ← one_div]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (bracket_pos y) _)
    (le_mul_of_one_le_right (Real.rpow_nonneg (bracket_pos y).le _) h)

/-- Away from the translated origin the slow factor costs at most 8 V⁻ᵖ. -/
theorem profile_far (k : Parameters n) {M : ℝ} (hM : 0 < M) {y : Vel n}
    (hy : M ≤ 2 * bracket y) : profile k y ≤ 8 * M ^ (-degree k) := by
  have hp := degree_pos k
  have h₃ := degree_le k
  have h₂ : (2 : ℝ) ^ degree k ≤ 8 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h₃).trans (by norm_num)
  refine (profile_power k y).trans ((Real.rpow_le_rpow_of_nonpos
    (show 0 < M / 2 by positivity) (by linarith only [hy] : M / 2 ≤ bracket y)
    (neg_nonpos.mpr hp.le)).trans ?_)
  rw [Real.div_rpow hM.le (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hM.le _)

/-- Translation changes the bracket by at most the length of the translation. -/
theorem bracket_triangle (v z : Vel n) :
    bracket v ≤ bracket (v - z) + ‖z‖ := by
  have hn : ‖v‖ ≤ ‖v - z‖ + ‖z‖ := by
    simpa only [sub_add_cancel] using norm_add_le (v - z) z
  apply le_of_sq_le_sq _ (add_nonneg (bracket_pos _).le (norm_nonneg _))
  rw [bracket_sq, add_sq (bracket (v - z)), bracket_sq (v - z)]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg v) hn 2,
    mul_le_mul_of_nonneg_right (norm_le_bracket (v - z)) (norm_nonneg z)]

private theorem radial_small_shift {p δ M c r : ℝ} (hn : (n : ℝ) ≤ 3)
    (hp : 0 < p) (hd : 0 < δ) (hd₁ : δ ≤ 1) (hM : 0 < M)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hr : 0 < r) (hr' : M ≤ 2 * c * r) :
    radial n (p - δ) δ M r ≤ 16 * M ^ (p - n - δ) * c ^ n := by
  have hi : r⁻¹ ≤ 2 * c / M := by
    rw [inv_le_iff_one_le_mul₀ hr, div_mul_eq_mul_div, le_div_iff₀ hM, one_mul]
    exact hr'
  have h₂ : (2 : ℝ) ^ (δ + n) ≤ 16 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith only [hd₁, hn] : δ + n ≤ 4)).trans (by norm_num)
  have h₃ : c ^ (δ + n) ≤ c ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hc hc₁ (by linarith)
  have h₄ : r ^ (-δ - n) ≤ 16 * c ^ n / M ^ (δ + n) := by
    rw [show -δ - n = -(δ + n) by ring, Real.rpow_neg hr.le, ← Real.inv_rpow hr.le]
    refine (Real.rpow_le_rpow (inv_nonneg.mpr hr.le) hi
      (by positivity : 0 ≤ δ + n)).trans ?_
    rw [Real.div_rpow (by positivity : 0 ≤ 2 * c) hM.le, Real.mul_rpow (by norm_num) hc.le]
    exact div_le_div_of_nonneg_right
      (mul_le_mul h₂ h₃ (by positivity) (by norm_num)) (by positivity)
  refine (radial_le_outer (by linarith only [hp] : 0 ≤ p - δ + δ) hM hr).trans ?_
  rw [sub_add_cancel]
  refine (mul_le_mul_of_nonneg_left h₄ (Real.rpow_nonneg hM.le p)).trans_eq ?_
  rw [show p - n - δ = p - (δ + n) by ring, Real.rpow_sub hM p (δ + n)]
  ring

private theorem shift_domination (k : Parameters n) {δ : ℝ} (hd : 0 < δ) (hd₁ : δ ≤ 1)
    (v u : Vel n) {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (hu : u ≠ 0) (hy : v - c • u ≠ 0) :
    radial n (degree k - δ) δ (bracket v) ‖u‖ * profile k (v - c • u) ≤
      8 * bracket v ^ (-degree k) * radial n (degree k - δ) δ (bracket v) ‖u‖ +
      16 * bracket v ^ (degree k - n - δ) * c ^ n *
        radial n (n - degree k) δ (bracket v) ‖v - c • u‖ := by
  have hv := bracket_pos v
  have hp := degree_pos k
  have hA := radial_nonneg n (degree k - δ) δ hv.le (norm_nonneg u)
  have hB := radial_nonneg n (n - degree k) δ hv.le (norm_nonneg (v - c • u))
  rcases le_or_gt (bracket v) (2 * bracket (v - c • u)) with h | h
  · rw [mul_comm _ (profile k _)]
    exact (mul_le_mul_of_nonneg_right (profile_far k hv h) hA).trans
      (le_add_of_nonneg_right (by positivity))
  have hr : bracket v ≤ 2 * c * ‖u‖ := by
    have ht := bracket_triangle v (c • u)
    rw [norm_smul, Real.norm_of_nonneg hc.le] at ht
    linarith only [h, ht]
  have hys : ‖v - c • u‖ ≤ bracket v :=
    (norm_le_bracket _).trans (by linarith only [h, hv])
  have hsmall : profile k (v - c • u) ≤
      radial n (n - degree k) δ (bracket v) ‖v - c • u‖ := by
    rw [radial_inner n _ _ hv hys, show n - degree k - n = -degree k by ring]
    exact (profile_power k _).trans (Real.rpow_le_rpow_of_nonpos
      (norm_pos_iff.mpr hy) (norm_le_bracket _) (neg_nonpos.mpr hp.le))
  exact (mul_le_mul (radial_small_shift k.dim_le hp hd hd₁ hv hc hc₁ (norm_pos_iff.mpr hu) hr)
    hsmall (profile_pos k _).le (by positivity)).trans (le_add_of_nonneg_left (by positivity))

variable [NeZero n]

private theorem shift_positive (k : Parameters n) {δ : ℝ} (hd : 0 < δ) (hd₁ : δ ≤ 1)
    (hpd : δ < degree k) (v : Vel n) {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) :
    Integrable (fun u : Vel n => radial n (degree k - δ) δ (bracket v) ‖u‖ *
      profile k (v - c • u)) ∧
    (∫ u : Vel n, radial n (degree k - δ) δ (bracket v) ‖u‖ * profile k (v - c • u)) ≤
      shiftCost n (degree k) δ * bracket v ^ (-δ) := by
  let V := bracket v
  let p := degree k
  have hV : 0 < V := bracket_pos v
  have hp : p < n := k.degree_lt
  let A := fun u : Vel n => radial n (p - δ) δ V ‖u‖
  let B := fun y : Vel n => radial n (n - p) δ V ‖y‖
  let F := fun u : Vel n => A u * profile k (v - c • u)
  let G := fun u : Vel n => 8 * V ^ (-p) * A u +
    16 * V ^ (p - n - δ) * c ^ n * B (v - c • u)
  obtain ⟨hA, eA⟩ := radial_integral n (sub_pos.mpr hpd) hd hV
  obtain ⟨hB, eB⟩ := radial_integral n (sub_pos.mpr hp) hd hV
  have ht : Integrable (fun u : Vel n => B (v - c • u)) :=
    (hB.comp_sub_left v).comp_smul hc.ne'
  have hG : Integrable G := (hA.const_mul _).add (ht.const_mul _)
  have hm : Measurable F := by
    unfold F A radial profile bracket
    fun_prop
  have hdom : F ≤ᵐ[volume] G := by
    filter_upwards [volume.ae_ne (0 : Vel n), volume.ae_ne (c⁻¹ • v)] with u hu hy
    refine shift_domination k hd hd₁ v u hc hc₁ hu ?_
    intro h
    apply hy
    rw [sub_eq_zero.mp h, inv_smul_smul₀ hc.ne']
  have hF : Integrable F := by
    refine hG.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hdom] with u hu
    have h : 0 ≤ F u :=
      mul_nonneg (radial_nonneg n _ _ hV.le (norm_nonneg _)) (profile_pos k _).le
    rwa [Real.norm_eq_abs, abs_of_nonneg h]
  refine ⟨hF, (integral_mono_ae hF hG hdom).trans_eq ?_⟩
  have eT : (∫ u : Vel n, B (v - c • u)) = (c ^ n)⁻¹ * (radialCost n (n - p) δ * V ^ (n - p)) := by
    rw [Measure.integral_comp_smul_of_nonneg volume (fun y => B (v - y)) c (hR := hc.le),
      integral_sub_left_eq_self B volume v, show Module.finrank ℝ (Vel n) = n by simp [Vel],
      smul_eq_mul, show (∫ y, B y) = _ from eB]
  have e₁ : V ^ (-p) * V ^ (p - δ) = V ^ (-δ) := by
    rw [← Real.rpow_add hV, show -p + (p - δ) = -δ by ring]
  have e₂ : V ^ (p - n - δ) * V ^ (n - p) = V ^ (-δ) := by
    rw [← Real.rpow_add hV, show p - n - δ + (n - p) = -δ by ring]
  change (∫ u, G u) = shiftCost n p δ * V ^ (-δ)
  unfold G shiftCost
  rw [integral_add (hA.const_mul _) (ht.const_mul _), integral_const_mul, integral_const_mul,
    show (∫ u, A u) = radialCost n (p - δ) δ * V ^ (p - δ) from eA, eT, add_mul]
  congr 1
  · rw [← e₁]
    ring
  · rw [← e₂]
    field_simp

/-- Uniform translation estimate used in place of summing the shell
averages of (2.3). The variable c is the fraction of the relative radius
of either outgoing velocity, or c = 1 for the partner velocity. -/
theorem shift_integral (k : Parameters n) {δ : ℝ} (hd : 0 < δ) (hd₁ : δ ≤ 1)
    (hpd : δ < degree k) (v : Vel n) {c : ℝ} (hc : 0 ≤ c) (hc₁ : c ≤ 1) :
    Integrable (fun u : Vel n => radial n (degree k - δ) δ (bracket v) ‖u‖ *
      profile k (v - c • u)) ∧
    (∫ u : Vel n, radial n (degree k - δ) δ (bracket v) ‖u‖ * profile k (v - c • u)) ≤
      shiftCost n (degree k) δ * bracket v ^ (-δ) := by
  rcases hc.eq_or_lt with e | h
  · subst c
    simp only [zero_smul, sub_zero]
    have hv := bracket_pos v
    obtain ⟨hi, he⟩ := radial_integral n (sub_pos.mpr hpd) hd hv
    refine ⟨hi.mul_const _, ?_⟩
    rw [integral_mul_const, he]
    have hA := radialCost_pos n (sub_pos.mpr hpd) hd
    have hB := radialCost_pos n (sub_pos.mpr k.degree_lt) hd
    refine (mul_le_mul_of_nonneg_left (profile_power k v) (by positivity)).trans ?_
    rw [mul_assoc, ← Real.rpow_add hv, show degree k - δ + -degree k = -δ by ring]
    exact mul_le_mul_of_nonneg_right (by unfold shiftCost; linarith only [hA,hB])
      (by positivity)
  · exact shift_positive k hd hd₁ hpd v h hc₁

end BoltzmannSoft.Uniform
