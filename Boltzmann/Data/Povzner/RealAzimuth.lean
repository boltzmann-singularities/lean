module

public import Boltzmann.Data.Povzner.RealMixing
public import Boltzmann.Data.Povzner.Azimuth

/-!
# Azimuthal estimate at arbitrary real order

This is the estimate of the pair increment in §5, `eq:mom` (5.1).
`jump_bounds` applies the normalised calculation to the actual collision
map. The linear part is a constant times the transverse fluctuation and
vanishes in `mean_bounds`. The common translation x and scale τ are
arbitrary, including negative values of τ after the focus.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner.RealMoment
open MeasureTheory
open scoped RealInnerProductSpace

/-- General real moment of the translated and dilated velocity. -/
def weight (b : ℝ) (x : Vel) (τ : ℝ) (v : Vel) : ℝ := gauge x τ v ^ b

/-- Ratio of the smaller and larger incoming squared brackets in an ordered pair. -/
def ratio (x : Vel) (τ : ℝ) (v w : Vel) : ℝ := gauge x τ w ^ 2 / gauge x τ v ^ 2

/-- Linear coefficient in the original variables. -/
def linear (q a h k : ℝ) : ℝ := h ^ q * slope q a (k / h) / h

/-- Real powers are continuous here because the brackets are strictly positive. -/
theorem continuous_weight (b : ℝ) (x : Vel) (τ : ℝ) : Continuous (weight b x τ) := by
  have hg : Continuous (gauge x τ) := by unfold gauge bracket; fun_prop
  exact hg.rpow_const fun _ => Or.inl (bracket_pos _).ne'

/-- The normalisation preserves the real exponent of the moment. -/
theorem weight_eq (b : ℝ) (x : Vel) (τ : ℝ) (v : Vel) :
    weight b x τ v = (gauge x τ v ^ 2) ^ (b / 2) := by
  have hg : 0 < gauge x τ v := bracket_pos _
  rw [weight, ← Real.rpow_two, ← Real.rpow_mul hg.le, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- The incoming ratio is in the normalised range for ordered pairs. -/
theorem ratio_mem {x v w : Vel} {τ : ℝ} (hvw : gauge x τ w ≤ gauge x τ v) :
    ratio x τ v w ∈ Set.Ioc (0 : ℝ) 1 := by
  have hv : 0 < gauge x τ v := bracket_pos _
  have hw : 0 < gauge x τ w := bracket_pos _
  exact ⟨div_pos (by positivity) (by positivity),
    (div_le_one (by positivity)).mpr (pow_le_pow_left₀ hw.le hvw 2)⟩

private theorem scaled_bounds {q h k a z : ℝ} (hq : 1 < q) (hk : 0 < k) (hkh : k ≤ h)
    (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hx : 0 < mix a h k + z) (hy : 0 < mix a k h - z)
    (hz : z ^ 2 ≤ 16 * a * (1 - a) * h * k) :
    -(q * a * h ^ q) + linear q a h k * z ≤
      (mix a h k + z) ^ q + (mix a k h - z) ^ q - (h ^ q + k ^ q) ∧
    (mix a h k + z) ^ q + (mix a k h - z) ^ q - (h ^ q + k ^ q) ≤
      a * (1 - a) * upper q (k / h) * h ^ q + linear q a h k * z := by
  have hh := hk.trans_le hkh
  have hr := div_pos hk hh
  have hx' : h * (mix a 1 (k / h) + z / h) = mix a h k + z := by
    unfold mix
    field_simp
  have hy' : h * (mix a (k / h) 1 - z / h) = mix a k h - z := by
    unfold mix
    field_simp
  have hu := (mul_pos_iff_of_pos_left hh).mp (hx.trans_eq hx'.symm)
  have hv := (mul_pos_iff_of_pos_left hh).mp (hy.trans_eq hy'.symm)
  have hz' : (z / h) ^ 2 ≤ 16 * a * (1 - a) * (k / h) := by
    rw [div_pow, div_le_iff₀ (by positivity : 0 < h ^ 2)]
    exact hz.trans_eq (by field_simp)
  obtain ⟨hl, hb⟩ := mixed_bounds hq hr ((div_le_one hh).mpr hkh) ha ha' hu hv hz'
  have he :
      h ^ q * ((mix a 1 (k / h) + z / h) ^ q + (mix a (k / h) 1 - z / h) ^ q -
        (1 + (k / h) ^ q)) =
      (mix a h k + z) ^ q + (mix a k h - z) ^ q - (h ^ q + k ^ q) := by
    rw [mul_sub, mul_add, mul_add (h ^ q) 1, mul_one, ← Real.mul_rpow hh.le hu.le,
      ← Real.mul_rpow hh.le hv.le, ← Real.mul_rpow hh.le hr.le, hx', hy', mul_div_cancel₀ _ hh.ne']
  rw [← he]
  exact ⟨le_trans (le_of_eq (by unfold linear; ring))
      (mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hh.le _)),
    (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hh.le _)).trans_eq (by unfold linear; ring)⟩

/-- Pointwise upper and lower estimates for the physical collision,
with the first-order variation displayed explicitly. -/
theorem jump_bounds {b : ℝ} (hb : 2 < b) (x v w ω : Vel) (τ ρ : ℝ)
    (hvw : gauge x τ w ≤ gauge x τ v) (hω : ‖ω‖ = 1) (hperp : ⟪v - w, ω⟫ = 0) :
    let a := fraction ρ
    let h := gauge x τ v ^ 2
    let k := gauge x τ w ^ 2
    let d := linear (b / 2) a h k * fluctuation x v w τ ρ ω;
    -(b / 2 * a * weight b x τ v) + d ≤ jump (weight b x τ) v w ρ ω ∧
    jump (weight b x τ) v w ρ ω ≤
      a * (1 - a) * upper (b / 2) (ratio x τ v w) * weight b x τ v + d := by
  obtain ⟨hv, hw⟩ := gauge_post_sq x v w ω τ ρ hω hperp
  have hg (u : Vel) : 0 < gauge x τ u ^ 2 := pow_pos (bracket_pos _) _
  obtain ⟨ha, ha', _⟩ := fraction_bounds ρ
  have hkh := pow_le_pow_left₀ (bracket_pos _).le hvw 2
  simp only [jump, weight_eq, ratio, hv, hw]
  exact scaled_bounds (by linarith : 1 < b / 2) (hg w) hkh ha ha'
    ((hg _).trans_eq hv) ((hg _).trans_eq hw) (fluctuation_sq x v w ω τ ρ hω hvw)

/-- The two-sided averaged estimate with the exact power b and ratio
of the incoming squares. -/
theorem mean_bounds {b : ℝ} (hb : 2 < b) (x v w : Vel) (τ ρ : ℝ)
    (hvw : gauge x τ w ≤ gauge x τ v) :
    -(b / 2 * fraction ρ * weight b x τ v) ≤ meanJump (weight b x τ) v w ρ ∧
    meanJump (weight b x τ) v w ρ ≤ fraction ρ * (1 - fraction ρ) *
      upper (b / 2) (ratio x τ v w) * weight b x τ v := by
  let d := linear (b / 2) (fraction ρ) (gauge x τ v ^ 2) (gauge x τ w ^ 2)
  have hi := integrable_jump (continuous_weight b x τ) v w ρ
  have hj (c : ℝ) : Integrable (fun ω => c + d * fluctuation x v w τ ρ ω) (azimuth (v - w)) :=
    integrable_azimuth_of_continuous (by unfold fluctuation; fun_prop) _
  constructor
  · rw [← integral_fluctuation x v w τ ρ (-(b / 2 * fraction ρ * weight b x τ v)) d]
    refine integral_mono_ae (hj _) hi ?_
    filter_upwards [ae_azimuth (v - w)] with ω hω
    exact (jump_bounds hb x v w ω τ ρ hvw hω.1 hω.2).1
  · rw [← integral_fluctuation x v w τ ρ
      (fraction ρ * (1 - fraction ρ) * upper (b / 2) (ratio x τ v w) * weight b x τ v) d]
    refine integral_mono_ae hi (hj _) ?_
    filter_upwards [ae_azimuth (v - w)] with ω hω
    exact (jump_bounds hb x v w ω τ ρ hvw hω.1 hω.2).2

end Boltzmann.Povzner.RealMoment
