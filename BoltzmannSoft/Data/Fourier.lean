module

public import BoltzmannSoft.Data.CriticalWeight
public import BoltzmannSoft.Data.Moments
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Spatial Fourier estimate for the sheared datum

This proves the fractional spatial estimate of §1.2 with Mathlib's
Fourier transform on Euclidean three-space. The order is the exact
s*, with no rounding. The independent estimate of derivatives in v
at fixed y and the shear on the full Sobolev space are separate steps.

§§1.2 and 1.3, `eq:datum` (1.2). Main declarations `sheared_fourier_sq`,
`sheared_fourier_bound_of_order`, `sheared_fourier_bound` and
`sheared_spatial_sobolev`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped FourierTransform Real

namespace BoltzmannSoft

/-- The spatial slice of the sheared datum F(y,v) in §1.2. -/
def shearedDatum (k : Kernel) (d : ℝ) (v y : Vel) : ℂ :=
  datum k d (y - v) v

private theorem gaussian_fourier_sq {b : ℝ} (hb : 0 < b) (A : ℝ) (ξ : Vel) :
    ‖𝓕 (fun y : Vel => ((A * Real.exp (-(b * ‖y‖ ^ 2)) : ℝ) : ℂ)) ξ‖ ^ 2 =
      A ^ 2 * (π / b) ^ 3 * Real.exp (-2 * π ^ 2 * ‖ξ‖ ^ 2 / b) := by
  have he :
      𝓕 (fun y : Vel => ((A * Real.exp (-(b * ‖y‖ ^ 2)) : ℝ) : ℂ)) ξ =
        (A : ℂ) * 𝓕 (fun y : Vel => Complex.exp (-(b : ℂ) * ‖y‖ ^ 2)) ξ := by
    rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_pow, neg_mul]
    ring
  have htrans :
      𝓕 (fun y : Vel => Complex.exp (-(b : ℂ) * ‖y‖ ^ 2)) ξ =
        (((π / b) ^ (3 / 2 : ℝ) * Real.exp (-π ^ 2 * ‖ξ‖ ^ 2 / b) : ℝ) : ℂ) := by
    rw [fourier_gaussian_innerProductSpace (b := (b : ℂ)) hb,
      show Module.finrank ℝ Vel = 3 by simp [Vel], Complex.ofReal_mul,
      Complex.ofReal_cpow (by positivity : 0 ≤ π / b), Complex.ofReal_exp]
    norm_num
  have hs : ((π / b) ^ (3 / 2 : ℝ)) ^ 2 = (π / b) ^ 3 := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ π / b),
      show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 3 by norm_num, Real.rpow_ofNat]
  rw [he, htrans, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, sq_abs, sq_abs, mul_pow, hs, sq (Real.exp _),
    ← Real.exp_add, show -π ^ 2 * ‖ξ‖ ^ 2 / b + -π ^ 2 * ‖ξ‖ ^ 2 / b =
      -2 * π ^ 2 * ‖ξ‖ ^ 2 / b by ring, ← mul_assoc (A ^ 2)]

/-- The exact spatial Fourier density before multiplying by the Sobolev weight. -/
theorem sheared_fourier_sq (k : Kernel) (d : ℝ) (v ξ : Vel) :
    ‖𝓕 (shearedDatum k d v) ξ‖ ^ 2 =
      (d * profile k v) ^ 2 * (π / (1 + width k v ^ 2)) ^ 3 *
        Real.exp (-2 * π ^ 2 * ‖ξ‖ ^ 2 / (1 + width k v ^ 2)) := by
  have he : shearedDatum k d v = fun y : Vel =>
      ((d * profile k v * Real.exp (-((1 + width k v ^ 2) * ‖y‖ ^ 2)) : ℝ) : ℂ) := by
    funext y
    simp only [shearedDatum, datum, sub_add_cancel]
  rw [he]
  exact gaussian_fourier_sq (by positivity) _ _

private theorem weighted_exp_le {D r s : ℝ} (hD : 1 ≤ D) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hs' : s ≤ 9) :
    (1 + r) ^ s * Real.exp (-2 * π ^ 2 * r / (1 + D ^ 2)) ≤
      D ^ (2 * s) * Real.exp (-(r / D ^ 2) / 2) := by
  have hD₀ := zero_lt_one.trans_le hD
  have hD₂ : 1 ≤ D ^ 2 := one_le_pow₀ hD
  have hp : (19 / 2 : ℝ) ≤ π ^ 2 := by nlinarith only [Real.pi_gt_d2]
  have hu : 1 + r ≤ D ^ 2 * (1 + r / D ^ 2) := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ (by positivity)]
    linarith only [hD₂]
  have hw : (1 + r) ^ s ≤ D ^ (2 * s) * Real.exp (r / D ^ 2 * s) := by
    refine (Real.rpow_le_rpow (by positivity) hu hs).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul hD₀.le,
      Real.rpow_ofNat, Real.exp_mul]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) hs)
      (by positivity)
  have hq : (19 / 2 : ℝ) / D ^ 2 ≤ 2 * π ^ 2 / (1 + D ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hD₂, mul_le_mul_of_nonneg_right hp (sq_nonneg D)]
  refine (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hq' := mul_le_mul_of_nonneg_right hq hr
  have hs'' := mul_le_mul_of_nonneg_left hs' (div_nonneg hr (sq_nonneg D))
  simp only [div_eq_mul_inv] at hq' hs'' ⊢
  linarith only [hq', hs'']

/-- Spatial Fourier estimate at any order between zero and nine. This covers
the order 3/2 in §1.3 and the kernel-dependent order s* in §1.2. -/
theorem sheared_fourier_bound_of_order (k : Kernel) (d : ℝ) (v ξ : Vel)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 9) :
    (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (shearedDatum k d v) ξ‖ ^ 2 ≤
      (d ^ 2 * π ^ 3 * (profile k v ^ 2 * width k v ^ (2 * s - 6))) *
      Real.exp (-(‖(width k v)⁻¹ • ξ‖ ^ 2) / 2) := by
  have hV : 1 ≤ bracket v := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hL : 1 ≤ Real.log (Real.exp 1 + bracket v) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (le_add_of_nonneg_right (zero_le_one.trans hV))
  have ha : 0 ≤ widthExponent k := by linarith only [(width_range k).1]
  have hD : 1 ≤ width k v := (Real.one_le_rpow hV ha).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hL (by norm_num : (0 : ℝ) ≤ 1 / 24)))
  have hD₀ := zero_lt_one.trans_le hD
  have hw := weighted_exp_le hD (sq_nonneg ‖ξ‖) hs hs'
  have hb : (π / (1 + width k v ^ 2)) ^ 3 ≤ (π / width k v ^ 2) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left Real.pi_pos.le
      (by positivity) (le_add_of_nonneg_left zero_le_one)) 3
  rw [sheared_fourier_sq, mul_left_comm]
  refine (mul_le_mul
    (mul_le_mul_of_nonneg_left hb (sq_nonneg (d * profile k v))) hw
    (by positivity) (by positivity)).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (width k v)⁻¹),
    mul_pow ((width k v)⁻¹), inv_pow, inv_mul_eq_div, Real.rpow_sub hD₀, Real.rpow_ofNat]
  apply le_of_eq
  field_simp

/-- The Gaussian decay absorbs the Sobolev multiplier after scaling ξ by D⁻¹. -/
theorem sheared_fourier_bound (k : Kernel) (d : ℝ) (v ξ : Vel) :
    (1 + ‖ξ‖ ^ 2) ^ sobolevIndex k * ‖𝓕 (shearedDatum k d v) ξ‖ ^ 2 ≤
      (d ^ 2 * π ^ 3 * (profile k v ^ 2 * width k v ^ (2 * sobolevIndex k - 6))) *
      Real.exp (-(‖(width k v)⁻¹ • ξ‖ ^ 2) / 2) :=
  sheared_fourier_bound_of_order k d v ξ (by linarith only [(sobolev_index_bounds k).1])
    (by linarith only [(sobolev_index_bounds k).2])

private theorem half_gaussian_integrable :
    Integrable (fun x : Vel => Real.exp (-(‖x‖ ^ 2) / 2)) := by
  have hs : 0 < Real.sqrt (1 / 2) := by positivity
  have hi := integrable_focusing_gaussian (show 1 - Real.sqrt (1 / 2) < 1 by linarith)
  rw [sub_sub_cancel] at hi
  refine hi.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2)]
  congr 1
  ring

/-- The partial Fourier transform of F in y belongs to weighted L²(dξ dv)
for the precise fractional Sobolev exponent in `theo:main`. -/
theorem sheared_spatial_sobolev (k : Kernel) (d : ℝ) :
    Integrable (fun z : Vel × Vel =>
      (1 + ‖z.1‖ ^ 2) ^ sobolevIndex k * ‖𝓕 (shearedDatum k d z.2) z.1‖ ^ 2)
      (volume.prod volume) := by
  let A := fun v : Vel => d ^ 2 * π ^ 3 * (profile k v ^ 2 * width k v ^ (2 * sobolevIndex k - 6))
  let G := fun ξ : Vel => Real.exp (-(‖ξ‖ ^ 2) / 2)
  let H := fun z : Vel × Vel => A z.2 * G ((width k z.2)⁻¹ • z.1)
  have hmeas : Measurable H := by
    unfold H A G width profile bracket
    fun_prop
  have hA (v : Vel) : 0 ≤ A v := by
    have hD := width_pos k v
    unfold A
    positivity
  have hHS (v : Vel) : (∫ ξ : Vel, ‖H (ξ, v)‖) =
      d ^ 2 * π ^ 3 * (∫ ξ, G ξ) * (profile k v ^ 2 * width k v ^ (2 * sobolevIndex k - 3)) := by
    have hD := width_pos k v
    have hpos (ξ : Vel) : 0 ≤ H (ξ, v) := mul_nonneg (hA v) (Real.exp_pos _).le
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hpos _)]
    change (∫ ξ : Vel, A v * G ((width k v)⁻¹ • ξ)) = _
    rw [integral_const_mul, Measure.integral_comp_inv_smul volume G,
      show Module.finrank ℝ Vel = 3 by simp [Vel], smul_eq_mul,
      abs_of_pos (pow_pos hD 3)]
    have he : width k v ^ (2 * sobolevIndex k - 3) =
        width k v ^ (2 * sobolevIndex k - 6) * width k v ^ 3 := by
      rw [← Real.rpow_ofNat (width k v) 3, ← Real.rpow_add hD]
      congr 1
      ring
    rw [he]
    unfold A
    ring
  have hi : Integrable H (volume.prod volume) := by
    refine (integrable_prod_iff' hmeas.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · refine Eventually.of_forall fun v => ?_
      have hs := (integrable_comp_smul_iff volume G
        (inv_ne_zero (width_pos k v).ne')).2 half_gaussian_integrable
      exact hs.const_mul (A v)
    · exact ((sobolev_weight_integrable k).const_mul (d ^ 2 * π ^ 3 * ∫ ξ, G ξ)).congr
        (Eventually.of_forall fun v => (hHS v).symm)
  have hm : Measurable (fun z : Vel × Vel =>
      (1 + ‖z.1‖ ^ 2) ^ sobolevIndex k * ‖𝓕 (shearedDatum k d z.2) z.1‖ ^ 2) := by
    simp only [sheared_fourier_sq]
    unfold width profile bracket
    fun_prop
  refine hi.mono' hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact sheared_fourier_bound k d z.2 z.1

end BoltzmannSoft
