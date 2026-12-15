module

public import BoltzmannBlowup.Torus.Fourier.Variables
public import BoltzmannBlowup.Torus.Losses.Base
public import BoltzmannBlowup.Collision.RadialSphere
public import BoltzmannBlowup.Collision.GainSymmetry
public import BoltzmannBlowup.Conservation.Polar

/-!
# Ingredients of the weighted supremum estimate (§4.2, `eq:conv`)

* `fourierBobylev_peetre`: `⟨a⟩^{-6}⟨b⟩^{-6} ≤ 64 ⟨a+b⟩^{-6} (⟨a⟩^{-6} + ⟨b⟩^{-6})`;
* `fourierBobylev_sphere_le`: the spherical average of `⟨c + rσ⟩^{-6}` is at most
  `(1+r²)^{-1}`;
* `fourierBobylev_time_le`: on a time interval of length `h ≤ 2`,
  `∫ (1+|a + τ(s) K_m|²)^{-1} ds ≤ 2 √h n_m^{-1/2}`;
* `fourierBobylev_conv`: the convolution bound (4.5),
  `∑_{p+j=k} b_p b_j (n_k^{-1/2} + n_j^{-1/2}) ≤ C b_k`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-! ### Peetre's inequality -/

/-- `⟨x⟩^{-6} = (1 + |x|²)^{-3}`. -/
theorem fourierBobylev_br6_eq_inv (x : Vel) :
    bracket x ^ (-6 : ℝ) = ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := by
  rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg (bracket_pos x).le,
    Real.rpow_natCast, show bracket x ^ 6 = (bracket x ^ 2) ^ 3 by ring, bracket_sq]

/-- `⟨x⟩^{-6} ≤ 1`. -/
private theorem fourierBobylev_br6_le_one (x : Vel) : bracket x ^ (-6 : ℝ) ≤ 1 := by
  rw [fourierBobylev_br6_eq_inv]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [sq_nonneg ‖x‖]))

/-- Peetre's inequality for `⟨·⟩^{-6}` with two frequencies adding up to `a+b`. -/
theorem fourierBobylev_peetre (a b : Vel) :
    bracket a ^ (-6 : ℝ) * bracket b ^ (-6 : ℝ) ≤
      64 * bracket (a + b) ^ (-6 : ℝ) * (bracket a ^ (-6 : ℝ) + bracket b ^ (-6 : ℝ)) := by
  simp only [fourierBobylev_br6_eq_inv]
  set A := 1 + ‖a‖ ^ 2
  set B := 1 + ‖b‖ ^ 2
  set S := 1 + ‖a + b‖ ^ 2
  have hA : 1 ≤ A := by have := sq_nonneg ‖a‖; linarith
  have hB : 1 ≤ B := by have := sq_nonneg ‖b‖; linarith
  have hS : 1 ≤ S := by have := sq_nonneg ‖a + b‖; linarith
  have hSle : S ≤ 2 * (A + B) := by
    have h1 := norm_add_le a b
    have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have hS3 : S ^ 3 ≤ 64 * (A ^ 3 + B ^ 3) := by
    have h1 : S ^ 3 ≤ (2 * (A + B)) ^ 3 := pow_le_pow_left₀ (by linarith) hSle 3
    have h2 : (A + B) ^ 3 ≤ 4 * (A ^ 3 + B ^ 3) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A + B) (sq_nonneg (A - B))]
    have h3 : (2 * (A + B)) ^ 3 = 8 * (A + B) ^ 3 := by ring
    have h4 : 0 ≤ A ^ 3 + B ^ 3 := by positivity
    linarith
  have hA3 : 0 < A ^ 3 := by positivity
  have hB3 : 0 < B ^ 3 := by positivity
  have hS3p : 0 < S ^ 3 := by positivity
  rw [show 64 * (S ^ 3)⁻¹ * ((A ^ 3)⁻¹ + (B ^ 3)⁻¹) = 64 * (A ^ 3 + B ^ 3) / (S ^ 3 * (A ^ 3 * B ^ 3))
    by field_simp; ring, ← mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hA3 hB3]

/-- `⟨y⟩^{-6} ≤ (1 + |y|²)^{-1}`. -/
theorem fourierBobylev_br6_le_w (y : Vel) : bracket y ^ (-6 : ℝ) ≤ (1 + ‖y‖ ^ 2)⁻¹ := by
  rw [fourierBobylev_br6_eq_inv]
  have h1 : 1 ≤ 1 + ‖y‖ ^ 2 := by have := sq_nonneg ‖y‖; linarith
  exact inv_anti₀ (by positivity) (le_self_pow₀ h1 (by norm_num))

/-! ### Spherical averages -/

private theorem fourierBobylev_integral_inv_sq {A b : ℝ} (hb : 0 < b) (hAb : 0 < A - b) :
    ∫ t in (-1 : ℝ)..1, ((A + b * t) ^ 2)⁻¹ = 2 / ((A - b) * (A + b)) := by
  have hpos : ∀ t ∈ uIcc (-1 : ℝ) 1, 0 < A + b * t := by
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    nlinarith [ht.1]
  have hderiv : ∀ t ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t => -(b⁻¹ * (A + b * t)⁻¹)) (((A + b * t) ^ 2)⁻¹) t := by
    intro t ht
    have h0 := (hpos t ht).ne'
    have h1 : HasDerivAt (fun t : ℝ => A + b * t) b t := by
      simpa using ((hasDerivAt_id t).const_mul b).const_add A
    have h2 := (h1.inv h0).const_mul b⁻¹ |>.neg
    convert h2 using 1
    field_simp
  have hcont : ContinuousOn (fun t : ℝ => ((A + b * t) ^ 2)⁻¹) (uIcc (-1 : ℝ) 1) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_
    exact pow_ne_zero 2 (hpos t ht).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  have h1 : A + b * 1 ≠ 0 := (hpos 1 (by simp)).ne'
  have h2 : A + b * (-1) ≠ 0 := (hpos (-1) (by simp)).ne'
  have h3 : A - b ≠ 0 := hAb.ne'
  have h4 : A + b ≠ 0 := by simpa using h1
  rw [show A + b * 1 = A + b by ring, show A + b * (-1) = A - b by ring]
  field_simp
  ring

/-- The spherical average of `⟨c + rσ⟩^{-6}` is at most `(1+r²)^{-1}`: any
sphere of radius `r` meets the region where the weight is large in a set of
small relative area. -/
theorem fourierBobylev_sphere_le (c : Vel) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ σ, ENNReal.ofReal (bracket (c + r • σ.val) ^ (-6 : ℝ)) ∂scattering ≤
      ENNReal.ofReal ((1 + r ^ 2)⁻¹) := by
  have hconst : ∀ (F : Metric.sphere (0 : Vel) 1 → ℝ≥0∞) (M : ℝ≥0∞), (∀ σ, F σ ≤ M) →
      ∫⁻ σ, F σ ∂scattering ≤ M := fun F M hF =>
    (lintegral_mono hF).trans (by rw [lintegral_const, measure_univ, mul_one])
  rcases eq_or_ne c 0 with hc | hc
  · refine hconst _ _ fun σ => ENNReal.ofReal_le_ofReal ?_
    rw [hc, zero_add]
    refine (fourierBobylev_br6_le_w _).trans (le_of_eq ?_)
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr]
  rcases hr.eq_or_lt with hr0 | hrpos
  · refine hconst _ _ fun σ => ENNReal.ofReal_le_ofReal ?_
    rw [← hr0]
    simp only [zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      inv_one]
    exact fourierBobylev_br6_le_one c
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  set e := ‖c‖⁻¹ • c with he_def
  have he : ‖e‖ = 1 := by rw [he_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hcn.ne']
  set A := 1 + ‖c‖ ^ 2 + r ^ 2 with hA
  set b := 2 * r * ‖c‖ with hb
  have hbpos : 0 < b := by positivity
  have hAb : A - b = 1 + (‖c‖ - r) ^ 2 := by rw [hA, hb]; ring
  have hAb1 : 1 ≤ A - b := by rw [hAb]; nlinarith [sq_nonneg (‖c‖ - r)]
  have hpt : ∀ σ : Metric.sphere (0 : Vel) 1,
      ENNReal.ofReal (bracket (c + r • σ.val) ^ (-6 : ℝ)) =
        (fun t : ℝ => ENNReal.ofReal (((A + b * t) ^ 3)⁻¹)) ⟪e, σ.val⟫ := by
    intro σ
    simp only
    rw [fourierBobylev_br6_eq_inv]
    congr 3
    have hσ : ‖σ.val‖ = 1 := norm_eq_of_mem_sphere σ
    have hce : ⟪c, σ.val⟫ = ‖c‖ * ⟪e, σ.val⟫ := by
      rw [he_def, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hcn.ne', one_mul]
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hr, hσ, hce,
      hA, hb]
    ring
  rw [lintegral_congr hpt, lintegral_scattering_inner he
    (F := fun t : ℝ => ENNReal.ofReal (((A + b * t) ^ 3)⁻¹)) (by fun_prop)]
  have hpos : ∀ t ∈ Icc (-1 : ℝ) 1, 1 ≤ A + b * t := by
    intro t ht
    nlinarith [ht.1]
  have hle : ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal (((A + b * t) ^ 3)⁻¹) ≤
      ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal (((A + b * t) ^ 2)⁻¹) := by
    refine setLIntegral_mono (by fun_prop) fun t ht => ENNReal.ofReal_le_ofReal ?_
    have h1 := hpos t (Ioo_subset_Icc_self ht)
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by norm_num))
  have hcont : ContinuousOn (fun t : ℝ => ((A + b * t) ^ 2)⁻¹) (Icc (-1 : ℝ) 1) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_
    exact pow_ne_zero 2 (by linarith [hpos t ht])
  have hint : IntegrableOn (fun t : ℝ => ((A + b * t) ^ 2)⁻¹) (Ioo (-1 : ℝ) 1) :=
    (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hval : ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal (((A + b * t) ^ 2)⁻¹) =
      ENNReal.ofReal (2 / ((A - b) * (A + b))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun t => by positivity),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      fourierBobylev_integral_inv_sq hbpos (by linarith)]
  calc ENNReal.ofReal (1 / 2) * ∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal (((A + b * t) ^ 3)⁻¹)
      ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 / ((A - b) * (A + b))) := by
        rw [← hval]; exact mul_le_mul' le_rfl hle
    _ = ENNReal.ofReal (1 / ((A - b) * (A + b))) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    _ ≤ ENNReal.ofReal ((1 + r ^ 2)⁻¹) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [one_div]
        refine inv_anti₀ (by positivity) ?_
        have : 1 + r ^ 2 ≤ A + b := by rw [hA]; nlinarith [sq_nonneg ‖c‖]
        nlinarith

/-! ### Time integrals along shifted frequencies -/

/-- On every line, `∫ (1 + |R(b + r u)|²)^{-1} dr ≤ π / R`. -/
theorem fourierBobylev_line_w {R : ℝ} (hR : 0 < R) (b u : Vel) (hu : ‖u‖ = 1) :
    ∫⁻ r : ℝ, ENNReal.ofReal ((1 + ‖R • (b + r • u)‖ ^ 2)⁻¹) ≤
      ENNReal.ofReal (Real.pi / R) := by
  set c := ⟪b, u⟫
  have hpt : ∀ r : ℝ, (1 + ‖R • (b + r • u)‖ ^ 2)⁻¹ ≤ (1 + (R * (r + c)) ^ 2)⁻¹ := by
    intro r
    have hin : |r + c| ≤ ‖b + r • u‖ := by
      have h := abs_real_inner_le_norm (b + r • u) u
      rw [hu, mul_one, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu] at h
      simpa [c, add_comm] using h
    have h1 : (R * (r + c)) ^ 2 ≤ ‖R • (b + r • u)‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, mul_pow, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg R)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hin 2
    exact inv_anti₀ (by positivity) (by linarith)
  have hint : Integrable (fun r : ℝ => (1 + (R * (r + c)) ^ 2)⁻¹) := by
    have := (integrable_inv_one_add_sq.comp_mul_left' hR.ne').comp_add_right c
    simpa [Function.comp_def] using this
  have hval : ∫ r : ℝ, (1 + (R * (r + c)) ^ 2)⁻¹ = Real.pi / R := by
    rw [integral_add_right_eq_self (fun r => (1 + (R * r) ^ 2)⁻¹) c,
      Measure.integral_comp_mul_left (fun r => (1 + r ^ 2)⁻¹) R, integral_univ_inv_one_add_sq,
      abs_of_pos (inv_pos.mpr hR), smul_eq_mul]
    field_simp
  calc ∫⁻ r : ℝ, ENNReal.ofReal ((1 + ‖R • (b + r • u)‖ ^ 2)⁻¹)
      ≤ ∫⁻ r : ℝ, ENNReal.ofReal ((1 + (R * (r + c)) ^ 2)⁻¹) :=
        lintegral_mono fun r => ENNReal.ofReal_le_ofReal (hpt r)
    _ = ENNReal.ofReal (Real.pi / R) := by
        rw [← hval, ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun r => by positivity)]

/-- A non-zero lattice point has norm at least one. -/
theorem fourierBobylev_one_le_norm_lat {m : Lattice} (hm : m ≠ 0) : 1 ≤ ‖lat m‖ := by
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra h
    exact hm (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
  refine le_trans ?_ (loss_abs_le_norm_lat m i)
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hi

/-- The zero lattice point. -/
private theorem fourierBobylev_lat_zero : lat 0 = 0 := by
  ext i
  simp [lat]

/-- `n_0 = 1`. -/
private theorem fourierBobylev_nk_zero : nk 0 = 1 := by
  rw [nk, fourierBobylev_lat_zero, bracket, norm_zero]
  norm_num

/-- On a time interval of length `0 < h ≤ 2`,
`∫ (1 + |a + τ(s) K_m|²)^{-1} ds ≤ 2 √h n_m^{-1/2}`. -/
private theorem fourierBobylev_time_le (a : Vel) (m : Lattice) (t₀ : ℝ) {h : ℝ} (hh : 0 < h) (h2 : h ≤ 2) :
    ∫⁻ s in Icc t₀ (t₀ + h), ENNReal.ofReal ((1 + ‖a + τ s • Kf m‖ ^ 2)⁻¹) ≤
      ENNReal.ofReal (2 * Real.sqrt h * (Real.sqrt (nk m))⁻¹) := by
  have hX1 : ∫⁻ s in Icc t₀ (t₀ + h), ENNReal.ofReal ((1 + ‖a + τ s • Kf m‖ ^ 2)⁻¹) ≤
      ENNReal.ofReal h := by
    calc _ ≤ ∫⁻ s in Icc t₀ (t₀ + h), 1 := by
          refine lintegral_mono fun s => ENNReal.ofReal_le_one.mpr ?_
          exact inv_le_one_of_one_le₀ (by have := sq_nonneg ‖a + τ s • Kf m‖; linarith)
      _ = ENNReal.ofReal h := by
          rw [setLIntegral_const, one_mul, Real.volume_Icc]; congr 1; ring
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hhs : h = Real.sqrt h * Real.sqrt h := (Real.mul_self_sqrt hh.le).symm
  rcases eq_or_ne m 0 with hm | hm
  · refine hX1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hm, fourierBobylev_nk_zero, Real.sqrt_one, inv_one, mul_one]
    have : Real.sqrt h ≤ Real.sqrt 2 := Real.sqrt_le_sqrt h2
    have : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith
  have hl := fourierBobylev_one_le_norm_lat hm
  set R := ‖Kf m‖ with hR_def
  have hR : R = 2 * Real.pi * ‖lat m‖ := by
    rw [hR_def, Kf, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hRpos : 0 < R := by rw [hR]; positivity
  set u := R⁻¹ • Kf m
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, ← hR_def, inv_mul_cancel₀ hRpos.ne']
  have hrw : ∀ s, a + τ s • Kf m = R • (R⁻¹ • a + (1 - s) • u) := by
    intro s
    simp only [u, τ, smul_add, smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul]
    congr 2
    field_simp
  have hX2 : ∫⁻ s in Icc t₀ (t₀ + h), ENNReal.ofReal ((1 + ‖a + τ s • Kf m‖ ^ 2)⁻¹) ≤
      ENNReal.ofReal (Real.pi / R) := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    simp_rw [hrw]
    rw [lintegral_sub_left_eq_self
      (fun r : ℝ => ENNReal.ofReal ((1 + ‖R • (R⁻¹ • a + r • u)‖ ^ 2)⁻¹)) 1]
    exact fourierBobylev_line_w hRpos _ u hu
  have hq : Real.pi / R = (2 * ‖lat m‖)⁻¹ := by
    rw [hR]; field_simp
  rw [hq] at hX2
  have hmin := le_min hX1 hX2
  rw [← ENNReal.ofReal_min] at hmin
  refine hmin.trans (ENNReal.ofReal_le_ofReal ?_)
  -- `min h q ≤ √h √q ≤ 2 √h n^{-1/2}`
  set q := (2 * ‖lat m‖)⁻¹
  have hqpos : 0 < q := by positivity
  have hn := nk_pos m
  have hnle : nk m ≤ 2 * ‖lat m‖ := by
    rw [nk, bracket, Real.sqrt_le_left (by positivity)]
    nlinarith
  have h1 : min h q ≤ Real.sqrt h * Real.sqrt q := by
    rw [← Real.sqrt_mul hh.le]
    refine Real.le_sqrt_of_sq_le ?_
    have := min_le_left h q
    have := min_le_right h q
    have := le_min hh.le hqpos.le
    nlinarith
  have h2' : Real.sqrt q ≤ 2 * (Real.sqrt (nk m))⁻¹ := by
    rw [← Real.sqrt_inv, show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    rw [show q = (2 * ‖lat m‖)⁻¹ from rfl]
    rw [inv_le_comm₀ (by positivity) (by positivity), mul_inv, inv_inv]
    nlinarith
  calc min h q ≤ Real.sqrt h * Real.sqrt q := h1
    _ ≤ Real.sqrt h * (2 * (Real.sqrt (nk m))⁻¹) := mul_le_mul_of_nonneg_left h2' hsh.le
    _ = _ := by ring

/-! ### The convolution bound (4.5) -/

/-- `q_k = n_k^{1/4}`. -/
private def qk (k : Lattice) : ℝ := nk k ^ (1 / 4 : ℝ)

private theorem qk_pos (k : Lattice) : 0 < qk k := Real.rpow_pos_of_pos (nk_pos k) _

private theorem one_le_qk (k : Lattice) : 1 ≤ qk k := Real.one_le_rpow (one_le_nk k) (by norm_num)

private theorem qk_pow_four (k : Lattice) : qk k ^ 4 = nk k := by
  rw [qk, ← Real.rpow_natCast, ← Real.rpow_mul (nk_pos k).le]; norm_num

private theorem qk_mono {k j : Lattice} (h : nk k ≤ nk j) : qk k ≤ qk j :=
  Real.rpow_le_rpow (nk_pos k).le h (by norm_num)

private theorem sqrt_nk (k : Lattice) : Real.sqrt (nk k) = qk k ^ 2 := by
  rw [Real.sqrt_eq_rpow, qk, ← Real.rpow_natCast, ← Real.rpow_mul (nk_pos k).le]; norm_num

/-- `q_j n_k ≤ q_k n_j` when `n_k ≤ n_j`. -/
private theorem qk_ratio {k j : Lattice} (h : nk k ≤ nk j) : qk j * nk k ≤ qk k * nk j := by
  have hk := nk_pos k
  have h1 : 1 ≤ nk j / nk k := (one_le_div hk).mpr h
  have h2 : (nk j / nk k) ^ (1 / 4 : ℝ) ≤ nk j / nk k :=
    Real.rpow_le_self_of_one_le h1 (by norm_num)
  rw [Real.div_rpow (nk_pos j).le hk.le] at h2
  have hq := qk_pos k
  change qk j / qk k ≤ nk j / nk k at h2
  rw [div_le_div_iff₀ hq hk] at h2
  linarith

private theorem bk_le_inv (k : Lattice) : bk k ≤ (nk k ^ 3)⁻¹ := by
  have hn := nk_pos k
  have hL := one_lt_Lk k
  rw [bk, Real.rpow_neg hn.le, ← Real.rpow_natCast]
  push_cast
  refine mul_le_of_le_one_right (by positivity) ?_
  exact Real.rpow_le_one_of_one_le_of_nonpos hL.le (by norm_num)

/-- `b_p ≤ 16 b_k` when `n_k ≤ 2 n_p`. -/
private theorem bk_comp {k p : Lattice} (h : nk k ≤ 2 * nk p) : bk p ≤ 16 * bk k := by
  have hk := nk_pos k
  have hp := nk_pos p
  have hLk := one_lt_Lk k
  have hLp := one_lt_Lk p
  have hL : Lk k ≤ 2 * Lk p := by
    have h1 : Real.exp 1 + nk k ≤ 2 * (Real.exp 1 + nk p) := by
      have := Real.exp_pos 1; linarith
    have h2 : Lk k ≤ Real.log 2 + Lk p := by
      rw [Lk, Lk, ← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) h1
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    linarith
  have hn3 : nk p ^ (-3 : ℝ) ≤ 8 * nk k ^ (-3 : ℝ) := by
    have : nk p ^ (-3 : ℝ) ≤ (nk k / 2) ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    refine this.trans (le_of_eq ?_)
    rw [Real.div_rpow hk.le (by norm_num), div_eq_mul_inv, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      inv_inv]
    norm_num
    ring
  have hl : Lk p ^ (-(9 / 10 : ℝ)) ≤ 2 * Lk k ^ (-(9 / 10 : ℝ)) := by
    have : Lk p ^ (-(9 / 10 : ℝ)) ≤ (Lk k / 2) ^ (-(9 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have heq : (Lk k / 2) ^ (-(9 / 10 : ℝ)) = (2 : ℝ) ^ (9 / 10 : ℝ) * Lk k ^ (-(9 / 10 : ℝ)) := by
      rw [Real.div_rpow (by linarith) (by norm_num), div_eq_mul_inv, mul_comm,
        ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), neg_neg]
    rw [heq] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    calc (2 : ℝ) ^ (9 / 10 : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  unfold bk
  calc nk p ^ (-3 : ℝ) * Lk p ^ (-(9 / 10 : ℝ))
      ≤ (8 * nk k ^ (-3 : ℝ)) * (2 * Lk k ^ (-(9 / 10 : ℝ))) :=
        mul_le_mul hn3 hl (by positivity) (by positivity)
    _ = 16 * (nk k ^ (-3 : ℝ) * Lk k ^ (-(9 / 10 : ℝ))) := by ring

/-- `n_k^{-13/4} ≤ 8 b_k`: the logarithm is absorbed by `n_k^{1/4}`. -/
private theorem inv_nq_le_bk (k : Lattice) : (nk k ^ 3 * qk k)⁻¹ ≤ 8 * bk k := by
  have hn := nk_pos k
  have hn1 := one_le_nk k
  have hL := one_lt_Lk k
  have hq := qk_pos k
  -- `L ≤ 8 q`
  have hLq : Lk k ≤ 8 * qk k := by
    have h1 : Lk k ≤ (Real.exp 1 + nk k) ^ (1 / 4 : ℝ) / (1 / 4) :=
      Real.log_le_rpow_div (by positivity) (by norm_num)
    have h2 : Real.exp 1 + nk k ≤ 4 * nk k := by
      have := Real.exp_one_lt_d9; linarith
    have h3 : (Real.exp 1 + nk k) ^ (1 / 4 : ℝ) ≤ (4 * nk k) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    have h4 : (4 * nk k) ^ (1 / 4 : ℝ) ≤ 2 * qk k := by
      rw [Real.mul_rpow (by norm_num) hn.le, qk]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (4 : ℝ) ^ (1 / 4 : ℝ) ≤ 4 ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    have : (Real.exp 1 + nk k) ^ (1 / 4 : ℝ) / (1 / 4) = 4 * (Real.exp 1 + nk k) ^ (1 / 4 : ℝ) := by
      ring
    linarith
  have hL9 : Lk k ^ (9 / 10 : ℝ) ≤ 8 * qk k := by
    refine le_trans ?_ hLq
    calc Lk k ^ (9 / 10 : ℝ) ≤ Lk k ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)
      _ = Lk k := Real.rpow_one _
  have hb : bk k = (nk k ^ 3)⁻¹ * (Lk k ^ (9 / 10 : ℝ))⁻¹ := by
    rw [bk, Real.rpow_neg hn.le, Real.rpow_neg (by linarith), ← Real.rpow_natCast]
    norm_num
  rw [hb, mul_inv]
  have hL9p : 0 < Lk k ^ (9 / 10 : ℝ) := by positivity
  rw [← mul_assoc, mul_comm 8, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [inv_le_comm₀ hq (by positivity), mul_inv, inv_inv]
  calc 8⁻¹ * Lk k ^ (9 / 10 : ℝ) ≤ 8⁻¹ * (8 * qk k) := by gcongr
    _ = qk k := by ring

/-- The lattice embedding is additive. -/
theorem fourierBobylev_lat_sub (k p : Lattice) : lat (k - p) = lat k - lat p := by
  ext i
  simp [lat]

private theorem norm_le_bracket' (b : Vel) : ‖b‖ ≤ bracket b := by
  have h1 := bracket_sq b
  have h2 := bracket_pos b
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) h2.le (by norm_num : (2 : ℕ) ≠ 0)).mp
    (by rw [h1]; linarith)

private theorem bracket_le_add (a b : Vel) : bracket a ≤ bracket b + ‖a - b‖ := by
  have hb := bracket_pos b
  have ha := bracket_pos a
  have hnb := norm_le_bracket' b
  have hab : ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by
    have := norm_add_le b (a - b); simpa using this
  have h1 : ‖a‖ ^ 2 ≤ (‖b‖ + ‖a - b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hab 2
  have hd := norm_nonneg (a - b)
  refine (pow_le_pow_iff_left₀ ha.le (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp ?_
  rw [bracket_sq, add_sq, bracket_sq]
  nlinarith [norm_nonneg b]

/-- `n_k ≤ n_p + n_{k-p}`. -/
private theorem nk_tri (k p : Lattice) : nk k ≤ nk p + nk (k - p) := by
  have h := bracket_le_add (lat k) (lat (k - p))
  have he : lat k - lat (k - p) = lat p := by rw [fourierBobylev_lat_sub, sub_sub_cancel]
  rw [he] at h
  have hp : ‖lat p‖ ≤ nk p := norm_le_bracket' _
  unfold nk at *
  linarith

/-- The termwise bound behind (4.5). -/
private theorem conv_term (k p : Lattice) :
    bk p * bk (k - p) * ((Real.sqrt (nk k))⁻¹ + (Real.sqrt (nk (k - p)))⁻¹) ≤
      1536 * bk k * ((nk p ^ 3 * qk p)⁻¹ + (nk (k - p) ^ 3 * qk (k - p))⁻¹) := by
  set j := k - p
  have hk := nk_pos k
  have hp := nk_pos p
  have hj := nk_pos j
  have hqk := qk_pos k
  have hqp := qk_pos p
  have hqj := qk_pos j
  have hq1k := one_le_qk k
  have hbk := bk_pos k
  have hbp := bk_pos p
  have hbj := bk_pos j
  have htri : nk k ≤ nk p + nk j := nk_tri k p
  have hBp := bk_le_inv p
  have hBj := bk_le_inv j
  have hk8 := inv_nq_le_bk k
  rw [sqrt_nk, sqrt_nk]
  have hA : 0 ≤ (nk p ^ 3 * qk p)⁻¹ := by positivity
  have hB : 0 ≤ (nk j ^ 3 * qk j)⁻¹ := by positivity
  by_cases h2 : nk p < nk k / 2
  · -- the frequency `p` is small: `n_j ≥ n_k / 2`
    have hj2 : nk k ≤ 2 * nk j := by linarith
    have hbj16 := bk_comp hj2
    have hqjk : (qk j ^ 2)⁻¹ ≤ 2 * (qk k ^ 2)⁻¹ := by
      have h4 : qk k ^ 4 ≤ 2 * qk j ^ 4 := by rw [qk_pow_four, qk_pow_four]; exact hj2
      rw [inv_le_comm₀ (by positivity) (by positivity), mul_inv, inv_inv]
      nlinarith [sq_nonneg (qk k ^ 2 - qk j ^ 2), sq_nonneg (qk j)]
    have hF : (qk k ^ 2)⁻¹ + (qk j ^ 2)⁻¹ ≤ 3 * (qk k ^ 2)⁻¹ := by linarith
    have hqpk : qk p ≤ qk k := qk_mono (by linarith)
    have hbp' : bk p ≤ (nk p ^ 3 * qk p)⁻¹ * qk k := by
      refine hBp.trans ?_
      rw [mul_inv, mul_assoc]
      refine le_mul_of_one_le_right (by positivity) ?_
      rw [inv_mul_eq_div, one_le_div hqp]; exact hqpk
    calc bk p * bk j * ((qk k ^ 2)⁻¹ + (qk j ^ 2)⁻¹)
        ≤ ((nk p ^ 3 * qk p)⁻¹ * qk k) * (16 * bk k) * (3 * (qk k ^ 2)⁻¹) := by gcongr
      _ = 48 * bk k * (nk p ^ 3 * qk p)⁻¹ * (qk k)⁻¹ := by field_simp; norm_num
      _ ≤ 48 * bk k * (nk p ^ 3 * qk p)⁻¹ * 1 := by
          gcongr; exact inv_le_one_of_one_le₀ hq1k
      _ ≤ 1536 * bk k * ((nk p ^ 3 * qk p)⁻¹ + (nk j ^ 3 * qk j)⁻¹) := by nlinarith
  by_cases h3 : nk j < nk k / 2
  · -- the frequency `j` is small: `n_p ≥ n_k / 2`
    have hp2 : nk k ≤ 2 * nk p := by linarith
    have hbp16 := bk_comp hp2
    have hqjk : qk j ≤ qk k := qk_mono (by linarith)
    have hF : (qk k ^ 2)⁻¹ + (qk j ^ 2)⁻¹ ≤ 2 * (qk j ^ 2)⁻¹ := by
      have : (qk k ^ 2)⁻¹ ≤ (qk j ^ 2)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
      linarith
    have hq1j := one_le_qk j
    have hbj' : bk j * (qk j ^ 2)⁻¹ ≤ (nk j ^ 3 * qk j)⁻¹ := by
      refine (mul_le_mul_of_nonneg_right hBj (by positivity)).trans ?_
      rw [← mul_inv]
      refine inv_anti₀ (by positivity) ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith
    calc bk p * bk j * ((qk k ^ 2)⁻¹ + (qk j ^ 2)⁻¹)
        ≤ (16 * bk k) * bk j * (2 * (qk j ^ 2)⁻¹) := by gcongr
      _ = 32 * bk k * (bk j * (qk j ^ 2)⁻¹) := by ring
      _ ≤ 32 * bk k * (nk j ^ 3 * qk j)⁻¹ := by gcongr
      _ ≤ 1536 * bk k * ((nk p ^ 3 * qk p)⁻¹ + (nk j ^ 3 * qk j)⁻¹) := by nlinarith
  -- both frequencies are large
  push Not at h2 h3
  have hF : (qk k ^ 2)⁻¹ + (qk j ^ 2)⁻¹ ≤ 3 * (qk k ^ 2)⁻¹ := by
    have h4 : qk k ^ 4 ≤ 2 * qk j ^ 4 := by rw [qk_pow_four, qk_pow_four]; linarith
    have : (qk j ^ 2)⁻¹ ≤ 2 * (qk k ^ 2)⁻¹ := by
      rw [inv_le_comm₀ (by positivity) (by positivity), mul_inv, inv_inv]
      nlinarith [sq_nonneg (qk k ^ 2 - qk j ^ 2), sq_nonneg (qk j)]
    linarith
  -- `q_m n_k³ ≤ 64 n_m³ q_k` for `n_m ≥ n_k / 2`
  have hkey : ∀ m : Lattice, nk k / 2 ≤ nk m → qk m * nk k ^ 3 ≤ 64 * nk m ^ 3 * qk k := by
    intro m hm
    have hm0 := nk_pos m
    rcases le_total (nk m) (nk k) with hmk | hkm
    · have hq : qk m ≤ qk k := qk_mono hmk
      have : nk k ^ 3 ≤ 8 * nk m ^ 3 := by
        have : nk k ≤ 2 * nk m := by linarith
        calc nk k ^ 3 ≤ (2 * nk m) ^ 3 := pow_le_pow_left₀ hk.le this 3
          _ = 8 * nk m ^ 3 := by ring
      have hqm := qk_pos m
      have h5 := mul_le_mul hq this (by positivity) hqk.le
      have h6 : 0 ≤ qk k * nk m ^ 3 := by positivity
      linarith
    · have h1 := qk_ratio hkm
      have hqm := qk_pos m
      have h2 : nk k ^ 2 ≤ nk m ^ 2 := pow_le_pow_left₀ hk.le hkm 2
      have h5 : qk m * nk k * nk k ^ 2 ≤ qk k * nk m * nk m ^ 2 :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      have h6 : 0 ≤ qk k * nk m ^ 3 := by positivity
      calc qk m * nk k ^ 3 = qk m * nk k * nk k ^ 2 := by ring
        _ ≤ qk k * nk m * nk m ^ 2 := h5
        _ ≤ 64 * nk m ^ 3 * qk k := by nlinarith
  have hprod : bk p * bk j ≤ 64 * (nk k ^ 3 * qk k)⁻¹ * qk k ^ 2 *
      ((nk p ^ 3 * qk p)⁻¹ + (nk j ^ 3 * qk j)⁻¹) := by
    refine (mul_le_mul hBp hBj (by positivity) (by positivity)).trans ?_
    rcases le_total (nk p) (nk j) with hpj | hjp
    · have hq : qk p ≤ qk j := qk_mono hpj
      have hk1 := hkey j h3
      have : (nk p ^ 3)⁻¹ * (nk j ^ 3)⁻¹ ≤ 64 * (nk k ^ 3 * qk k)⁻¹ * qk k ^ 2 *
          (nk p ^ 3 * qk p)⁻¹ := by
        rw [show 64 * (nk k ^ 3 * qk k)⁻¹ * qk k ^ 2 * (nk p ^ 3 * qk p)⁻¹ =
          64 * qk k / (nk k ^ 3 * nk p ^ 3 * qk p) by field_simp]
        rw [← mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h7 := mul_le_mul_of_nonneg_left (hq.trans' le_rfl) (by positivity : (0:ℝ) ≤ nk k ^ 3)
        nlinarith [mul_le_mul_of_nonneg_left hk1 (by positivity : (0:ℝ) ≤ nk p ^ 3),
          mul_le_mul_of_nonneg_left h7 (by positivity : (0:ℝ) ≤ nk p ^ 3)]
      have h8 : 0 ≤ 64 * (nk k ^ 3 * qk k)⁻¹ * qk k ^ 2 * (nk j ^ 3 * qk j)⁻¹ := by positivity
      linarith
    · have hq : qk j ≤ qk p := qk_mono hjp
      have hk1 := hkey p h2
      have : (nk p ^ 3)⁻¹ * (nk j ^ 3)⁻¹ ≤ 64 * (nk k ^ 3 * qk k)⁻¹ * qk k ^ 2 *
          (nk j ^ 3 * qk j)⁻¹ := by
        rw [show 64 * (nk k ^ 3 * qk k)⁻¹ * qk k ^ 2 * (nk j ^ 3 * qk j)⁻¹ =
          64 * qk k / (nk k ^ 3 * nk j ^ 3 * qk j) by field_simp]
        rw [← mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h7 := mul_le_mul_of_nonneg_left (hq.trans' le_rfl) (by positivity : (0:ℝ) ≤ nk k ^ 3)
        nlinarith [mul_le_mul_of_nonneg_left hk1 (by positivity : (0:ℝ) ≤ nk j ^ 3),
          mul_le_mul_of_nonneg_left h7 (by positivity : (0:ℝ) ≤ nk j ^ 3)]
      have h8 : 0 ≤ 64 * (nk k ^ 3 * qk k)⁻¹ * qk k ^ 2 * (nk p ^ 3 * qk p)⁻¹ := by positivity
      linarith
  have hS : 0 ≤ (nk p ^ 3 * qk p)⁻¹ + (nk j ^ 3 * qk j)⁻¹ := by positivity
  calc bk p * bk j * ((qk k ^ 2)⁻¹ + (qk j ^ 2)⁻¹)
      ≤ (64 * (nk k ^ 3 * qk k)⁻¹ * qk k ^ 2 * ((nk p ^ 3 * qk p)⁻¹ + (nk j ^ 3 * qk j)⁻¹)) *
          (3 * (qk k ^ 2)⁻¹) := mul_le_mul hprod hF (by positivity) (by positivity)
    _ = 192 * (nk k ^ 3 * qk k)⁻¹ * ((nk p ^ 3 * qk p)⁻¹ + (nk j ^ 3 * qk j)⁻¹) := by
        field_simp; norm_num
    _ ≤ 192 * (8 * bk k) * ((nk p ^ 3 * qk p)⁻¹ + (nk j ^ 3 * qk j)⁻¹) := by gcongr
    _ = 1536 * bk k * ((nk p ^ 3 * qk p)⁻¹ + (nk j ^ 3 * qk j)⁻¹) := by ring

private theorem summable_inv_nq : Summable (fun p : Lattice => (nk p ^ 3 * qk p)⁻¹) := by
  refine (loss_summable (p := 13 / 8) (by norm_num)).congr fun p => ?_
  have hn := nk_pos p
  have h1 : 1 + ‖lat p‖ ^ 2 = nk p ^ (2 : ℝ) := by
    rw [nk, Real.rpow_two, bracket_sq]
  rw [h1, ← Real.rpow_mul hn.le, qk, ← Real.rpow_natCast, ← Real.rpow_add hn,
    ← Real.rpow_neg hn.le]
  norm_num

/-- The convolution bound (4.5):
`∑_{p+j=k} b_p b_j (n_k^{-1/2} + n_j^{-1/2}) ≤ C b_k`. -/
theorem fourierBobylev_conv : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Lattice,
    ∑' p : Lattice, ENNReal.ofReal (bk p * bk (k - p) *
      ((Real.sqrt (nk k))⁻¹ + (Real.sqrt (nk (k - p)))⁻¹)) ≤ ENNReal.ofReal (C * bk k) := by
  set Z := ∑' p : Lattice, (nk p ^ 3 * qk p)⁻¹
  have hZ : 0 ≤ Z := tsum_nonneg fun p => by have := nk_pos p; have := qk_pos p; positivity
  refine ⟨1536 * (2 * Z), by positivity, fun k => ?_⟩
  have hs := summable_inv_nq
  have hs' : Summable (fun p : Lattice => (nk (k - p) ^ 3 * qk (k - p))⁻¹) :=
    (Equiv.subLeft k).summable_iff.mpr hs
  have hZ' : ∑' p : Lattice, (nk (k - p) ^ 3 * qk (k - p))⁻¹ = Z :=
    (Equiv.subLeft k).tsum_eq (fun p => (nk p ^ 3 * qk p)⁻¹)
  have hbk := bk_pos k
  have hpos : ∀ p : Lattice, 0 ≤ 1536 * bk k * ((nk p ^ 3 * qk p)⁻¹ +
      (nk (k - p) ^ 3 * qk (k - p))⁻¹) := fun p => by
    have := nk_pos p; have := qk_pos p; have := nk_pos (k - p); have := qk_pos (k - p)
    positivity
  calc ∑' p : Lattice, ENNReal.ofReal (bk p * bk (k - p) *
        ((Real.sqrt (nk k))⁻¹ + (Real.sqrt (nk (k - p)))⁻¹))
      ≤ ∑' p : Lattice, ENNReal.ofReal (1536 * bk k * ((nk p ^ 3 * qk p)⁻¹ +
          (nk (k - p) ^ 3 * qk (k - p))⁻¹)) :=
        tsum_le_tsum fun p => ENNReal.ofReal_le_ofReal (conv_term k p)
    _ = ENNReal.ofReal (∑' p : Lattice, 1536 * bk k * ((nk p ^ 3 * qk p)⁻¹ +
          (nk (k - p) ^ 3 * qk (k - p))⁻¹)) :=
        (ENNReal.ofReal_tsum_of_nonneg hpos ((hs.add hs').mul_left _)).symm
    _ = ENNReal.ofReal (1536 * (2 * Z) * bk k) := by
        rw [tsum_mul_left, hs.tsum_add hs', hZ']
        congr 1
        ring

/-! ### The weighted supremum estimate -/

/-- The weight `(1+|y|²)^{-1}`. -/
private def wt (y : Vel) : ℝ := (1 + ‖y‖ ^ 2)⁻¹

private theorem wt_nonneg (y : Vel) : 0 ≤ wt y := by unfold wt; positivity

private theorem br6_measurable : Measurable (fun y : Vel => bracket y ^ (-6 : ℝ)) := by
  have : (fun y : Vel => bracket y ^ (-6 : ℝ)) = fun y => ((1 + ‖y‖ ^ 2) ^ 3)⁻¹ :=
    funext fourierBobylev_br6_eq_inv
  rw [this]; fun_prop

private theorem br6_nonneg (y : Vel) : 0 ≤ bracket y ^ (-6 : ℝ) :=
  Real.rpow_nonneg (bracket_pos y).le _

private theorem Kf_sub (k p : Lattice) : Kf (k - p) = Kf k - Kf p := by
  rw [Kf, Kf, Kf, fourierBobylev_lat_sub, smul_sub]

/-- Product of two weights with frequencies adding up to `ζ`. -/
private theorem prod_le {p j : Lattice} {a b ζ : Vel} (h : a + b = ζ) :
    ENNReal.ofReal (bk p * bracket a ^ (-6 : ℝ)) * ENNReal.ofReal (bk j * bracket b ^ (-6 : ℝ)) ≤
      ENNReal.ofReal (64 * (bk p * bk j * bracket ζ ^ (-6 : ℝ))) *
        (ENNReal.ofReal (bracket a ^ (-6 : ℝ)) + ENNReal.ofReal (bracket b ^ (-6 : ℝ))) := by
  have hp := bk_pos p
  have hj := bk_pos j
  have ha := br6_nonneg a
  have hb := br6_nonneg b
  have hz := br6_nonneg ζ
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add ha hb,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := fourierBobylev_peetre a b
  rw [h] at this
  calc bk p * bracket a ^ (-6 : ℝ) * (bk j * bracket b ^ (-6 : ℝ))
      = bk p * bk j * (bracket a ^ (-6 : ℝ) * bracket b ^ (-6 : ℝ)) := by ring
    _ ≤ bk p * bk j * (64 * bracket ζ ^ (-6 : ℝ) * (bracket a ^ (-6 : ℝ) +
          bracket b ^ (-6 : ℝ))) := by gcongr
    _ = _ := by ring

private theorem sphere_half_le (c η : Vel) :
    ∫⁻ σ, ENNReal.ofReal (bracket (c + (‖η‖ / 2) • σ.val) ^ (-6 : ℝ)) ∂scattering ≤
      ENNReal.ofReal (4 * wt η) := by
  refine (fourierBobylev_sphere_le c (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
  unfold wt
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [sq_nonneg ‖η‖]

/-- The gain part of the majorant at one time. -/
private theorem gain_le (k p : Lattice) (s : ℝ) (ζ : Vel) :
    ∫⁻ σ, ENNReal.ofReal (bk p * bracket (postV (ζ + τ s • Kf k) 0 σ.val - τ s • Kf p) ^
        (-6 : ℝ)) * ENNReal.ofReal (bk (k - p) *
        bracket (postW (ζ + τ s • Kf k) 0 σ.val - τ s • Kf (k - p)) ^ (-6 : ℝ)) ∂scattering ≤
      ENNReal.ofReal (512 * (bk p * bk (k - p) * bracket ζ ^ (-6 : ℝ)) *
        wt (ζ + τ s • Kf k)) := by
  set η := ζ + τ s • Kf k
  set c := ENNReal.ofReal (64 * (bk p * bk (k - p) * bracket ζ ^ (-6 : ℝ)))
  have hA : ∀ σ : Metric.sphere (0 : Vel) 1, postV η 0 σ.val - τ s • Kf p =
      ((1 / 2 : ℝ) • η - τ s • Kf p) + (‖η‖ / 2) • σ.val := by
    intro σ; simp only [postV, add_zero, sub_zero]; module
  have hB : ∀ σ : Metric.sphere (0 : Vel) 1, postW η 0 σ.val - τ s • Kf (k - p) =
      ((1 / 2 : ℝ) • η - τ s • Kf (k - p)) + (‖η‖ / 2) • (-σ).val := by
    intro σ; simp only [postW, add_zero, sub_zero, coe_neg_sphere]; module
  have hsum : ∀ σ : Metric.sphere (0 : Vel) 1, (postV η 0 σ.val - τ s • Kf p) +
      (postW η 0 σ.val - τ s • Kf (k - p)) = ζ := by
    intro σ
    simp only [postV, postW, add_zero, sub_zero, η, Kf_sub]
    module
  have hG : ∀ c' : Vel, Measurable (fun σ : Metric.sphere (0 : Vel) 1 =>
      ENNReal.ofReal (bracket (c' + (‖η‖ / 2) • σ.val) ^ (-6 : ℝ))) := fun c' =>
    ENNReal.measurable_ofReal.comp (br6_measurable.comp (by fun_prop))
  have h1 : ∫⁻ σ, ENNReal.ofReal (bracket (postV η 0 σ.val - τ s • Kf p) ^ (-6 : ℝ))
      ∂scattering ≤ ENNReal.ofReal (4 * wt η) := by
    simp_rw [hA]; exact sphere_half_le _ η
  have h2 : ∫⁻ σ, ENNReal.ofReal (bracket (postW η 0 σ.val - τ s • Kf (k - p)) ^ (-6 : ℝ))
      ∂scattering ≤ ENNReal.ofReal (4 * wt η) := by
    simp_rw [hB]
    rw [measurePreserving_scattering_neg.lintegral_comp (hG _)
      (f := fun σ => ENNReal.ofReal (bracket (((1 / 2 : ℝ) • η - τ s • Kf (k - p)) +
        (‖η‖ / 2) • σ.val) ^ (-6 : ℝ)))]
    exact sphere_half_le _ η
  have hmA : Measurable (fun σ : Metric.sphere (0 : Vel) 1 =>
      ENNReal.ofReal (bracket (postV η 0 σ.val - τ s • Kf p) ^ (-6 : ℝ))) :=
    ENNReal.measurable_ofReal.comp (br6_measurable.comp (by unfold postV; fun_prop))
  have hw := wt_nonneg η
  calc _ ≤ ∫⁻ σ, c * (ENNReal.ofReal (bracket (postV η 0 σ.val - τ s • Kf p) ^ (-6 : ℝ)) +
          ENNReal.ofReal (bracket (postW η 0 σ.val - τ s • Kf (k - p)) ^ (-6 : ℝ)))
          ∂scattering := lintegral_mono fun σ => prod_le (hsum σ)
    _ = c * ((∫⁻ σ, ENNReal.ofReal (bracket (postV η 0 σ.val - τ s • Kf p) ^ (-6 : ℝ))
          ∂scattering) + ∫⁻ σ, ENNReal.ofReal (bracket (postW η 0 σ.val - τ s • Kf (k - p)) ^
          (-6 : ℝ)) ∂scattering) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hmA]
    _ ≤ c * (ENNReal.ofReal (4 * wt η) + ENNReal.ofReal (4 * wt η)) := by gcongr
    _ = _ := by
        have hb := bk_pos p; have hb' := bk_pos (k - p); have hz := br6_nonneg ζ
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul
          (by positivity)]
        congr 1; ring

/-- The loss part of the majorant at one time. -/
private theorem loss_le (k p : Lattice) (s : ℝ) (ζ : Vel) :
    ENNReal.ofReal (bk p * bracket (ζ + τ s • Kf k - τ s • Kf p) ^ (-6 : ℝ)) *
        ENNReal.ofReal (bk (k - p) * bracket (-(τ s • Kf (k - p))) ^ (-6 : ℝ)) ≤
      ENNReal.ofReal (64 * (bk p * bk (k - p) * bracket ζ ^ (-6 : ℝ)) *
          wt (ζ + τ s • Kf (k - p))) +
        ENNReal.ofReal (64 * (bk p * bk (k - p) * bracket ζ ^ (-6 : ℝ)) *
          wt (0 + τ s • Kf (k - p))) := by
  have ha : ζ + τ s • Kf k - τ s • Kf p = ζ + τ s • Kf (k - p) := by
    rw [Kf_sub]; module
  have hsum : (ζ + τ s • Kf k - τ s • Kf p) + -(τ s • Kf (k - p)) = ζ := by
    rw [ha]; abel
  refine (prod_le hsum).trans ?_
  have hb := bk_pos p; have hb' := bk_pos (k - p); have hz := br6_nonneg ζ
  rw [← ENNReal.ofReal_add (br6_nonneg _) (br6_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by have := wt_nonneg (ζ + τ s • Kf (k - p)); positivity)
      (by have := wt_nonneg (0 + τ s • Kf (k - p)); positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · rw [ha]; exact fourierBobylev_br6_le_w _
  · rw [zero_add, wt, ← norm_neg]; exact fourierBobylev_br6_le_w _

private theorem wt_time_measurable (a : Vel) (m : Lattice) (c : ℝ) :
    Measurable (fun s : ℝ => ENNReal.ofReal (c * wt (a + τ s • Kf m))) := by
  unfold wt τ; fun_prop

/-- The weighted supremum estimate of §4.2 with factor `C √h`, for the inputs
`b_p ⟨ζ⟩^{-6}`. -/
theorem fourierBobylev_bilinear_sup : ∃ C : ℝ, 0 ≤ C ∧ ∀ t₀ h : ℝ, 0 < h → h ≤ 2 → ∀ k ζ,
    ∫⁻ s in Icc t₀ (t₀ + h), bobylevMajorant (fun p ζ => ENNReal.ofReal (bk p * bracket ζ ^ (-6 : ℝ)))
        k s (ζ + τ s • Kf k) ≤
      ENNReal.ofReal (C * Real.sqrt h * bk k * bracket ζ ^ (-6 : ℝ)) := by
  obtain ⟨C₄, hC₄, hconv⟩ := fourierBobylev_conv
  refine ⟨1024 * C₄, by positivity, fun t₀ h hh h2 k ζ => ?_⟩
  have hz := br6_nonneg ζ
  have hsh := Real.sqrt_nonneg h
  set X : Lattice → ℝ := fun p => bk p * bk (k - p) * bracket ζ ^ (-6 : ℝ)
  have hX : ∀ p, 0 ≤ X p := fun p => by
    have := bk_pos p; have := bk_pos (k - p); positivity
  set M : Lattice → ℝ → ℝ≥0∞ := fun p s =>
    ENNReal.ofReal (512 * X p * wt (ζ + τ s • Kf k)) +
      (ENNReal.ofReal (64 * X p * wt (ζ + τ s • Kf (k - p))) +
        ENNReal.ofReal (64 * X p * wt (0 + τ s • Kf (k - p))))
  have hpt : ∀ s, bobylevMajorant (fun p ζ => ENNReal.ofReal (bk p * bracket ζ ^ (-6 : ℝ)))
      k s (ζ + τ s • Kf k) ≤ ∑' p, M p s := by
    intro s
    unfold bobylevMajorant
    exact tsum_le_tsum fun p => add_le_add (gain_le k p s ζ) (loss_le k p s ζ)
  set T : Lattice → ℝ := fun p => bk p * bk (k - p) *
    ((Real.sqrt (nk k))⁻¹ + (Real.sqrt (nk (k - p)))⁻¹)
  have hint : ∀ p, ∫⁻ s in Icc t₀ (t₀ + h), M p s ≤
      ENNReal.ofReal (1024 * Real.sqrt h * bracket ζ ^ (-6 : ℝ)) * ENNReal.ofReal (T p) := by
    intro p
    have hconst : ∀ (c : ℝ) (a : Vel) (m : Lattice), 0 ≤ c →
        ∫⁻ s in Icc t₀ (t₀ + h), ENNReal.ofReal (c * wt (a + τ s • Kf m)) ≤
          ENNReal.ofReal (c * (2 * Real.sqrt h * (Real.sqrt (nk m))⁻¹)) := by
      intro c a m hc
      simp_rw [ENNReal.ofReal_mul hc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul' le_rfl (fourierBobylev_time_le a m t₀ hh h2)
    have hk := nk_pos k
    have hj := nk_pos (k - p)
    calc ∫⁻ s in Icc t₀ (t₀ + h), M p s
        = (∫⁻ s in Icc t₀ (t₀ + h), ENNReal.ofReal (512 * X p * wt (ζ + τ s • Kf k))) +
            ((∫⁻ s in Icc t₀ (t₀ + h), ENNReal.ofReal (64 * X p * wt (ζ + τ s • Kf (k - p)))) +
              ∫⁻ s in Icc t₀ (t₀ + h), ENNReal.ofReal (64 * X p * wt (0 + τ s • Kf (k - p)))) := by
          rw [lintegral_add_left (wt_time_measurable _ _ _),
            lintegral_add_left (wt_time_measurable _ _ _)]
      _ ≤ ENNReal.ofReal (512 * X p * (2 * Real.sqrt h * (Real.sqrt (nk k))⁻¹)) +
            (ENNReal.ofReal (64 * X p * (2 * Real.sqrt h * (Real.sqrt (nk (k - p)))⁻¹)) +
              ENNReal.ofReal (64 * X p * (2 * Real.sqrt h * (Real.sqrt (nk (k - p)))⁻¹))) := by
          gcongr
          · exact hconst _ _ _ (by have := hX p; positivity)
          · exact hconst _ _ _ (by have := hX p; positivity)
          · exact hconst _ _ _ (by have := hX p; positivity)
      _ ≤ ENNReal.ofReal (1024 * Real.sqrt h * bracket ζ ^ (-6 : ℝ)) *
            ENNReal.ofReal (T p) := by
          have h1 : 0 ≤ (Real.sqrt (nk k))⁻¹ := by positivity
          have h3 : 0 ≤ (Real.sqrt (nk (k - p)))⁻¹ := by positivity
          have hXp := hX p
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [T, X]
          have hb := bk_pos p; have hb' := bk_pos (k - p)
          have h4 : 0 ≤ bk p * bk (k - p) * bracket ζ ^ (-6 : ℝ) * Real.sqrt h *
              (Real.sqrt (nk (k - p)))⁻¹ := by positivity
          nlinarith
  calc ∫⁻ s in Icc t₀ (t₀ + h), bobylevMajorant
        (fun p ζ => ENNReal.ofReal (bk p * bracket ζ ^ (-6 : ℝ))) k s (ζ + τ s • Kf k)
      ≤ ∫⁻ s in Icc t₀ (t₀ + h), ∑' p, M p s := lintegral_mono hpt
    _ = ∑' p, ∫⁻ s in Icc t₀ (t₀ + h), M p s := by
        refine lintegral_tsum fun p => ?_
        exact ((wt_time_measurable _ _ _).add ((wt_time_measurable _ _ _).add
          (wt_time_measurable _ _ _))).aemeasurable
    _ ≤ ∑' p, ENNReal.ofReal (1024 * Real.sqrt h * bracket ζ ^ (-6 : ℝ)) *
          ENNReal.ofReal (T p) := tsum_le_tsum hint
    _ = ENNReal.ofReal (1024 * Real.sqrt h * bracket ζ ^ (-6 : ℝ)) *
          ∑' p, ENNReal.ofReal (T p) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (1024 * Real.sqrt h * bracket ζ ^ (-6 : ℝ)) *
          ENNReal.ofReal (C₄ * bk k) := mul_le_mul' le_rfl (hconv k)
    _ = ENNReal.ofReal (1024 * C₄ * Real.sqrt h * bk k * bracket ζ ^ (-6 : ℝ)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end BoltzmannBlowup.Torus
