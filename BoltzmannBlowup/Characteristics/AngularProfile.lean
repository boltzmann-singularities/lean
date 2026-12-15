module

public import BoltzmannBlowup.Characteristics.AngularIntegral
public import BoltzmannBlowup.Data.Analytic

/-!
# The full angular profile bound

The proof of `eq:angular` (2.4) in §2.2 also gives bounds for the angular
average at fixed incoming velocities, and a cubic estimate on the small
partner region for the constant kernel. Here `outgoing_profile` retains
the exact power of the discriminant Δ by taking the extra factor
(V′U′)⁻ᵞ outside the cubic angular integral. This yields the instantaneous
decay in `outgoing_profile_decay` and the endpoint refinement
`angular_integral_constant_small`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter

namespace BoltzmannBlowup

/-- Square root of the discriminant in (2.4). -/
private def discRoot (v w : Vel) : ℝ :=
  Real.sqrt (bracket v ^ 2 + ‖w‖ ^ 2 + (inner ℝ v w) ^ 2)

/-- The factor L(V)^q in (1.2). -/
private def logFactor (v : Vel) : ℝ :=
  Real.log (Real.exp 1 + bracket v) ^ (9 / 10 : ℝ)

private theorem discRoot_ge_left (v w : Vel) : bracket v ≤ discRoot v w :=
  Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg ‖w‖,sq_nonneg (inner ℝ v w)])

private theorem discRoot_ge_right (v w : Vel) : bracket w ≤ discRoot v w := by
  apply Real.le_sqrt_of_sq_le
  rw [bracket_sq,bracket_sq]
  linarith only [sq_nonneg ‖v‖,sq_nonneg (inner ℝ v w)]

private theorem discRoot_le_outgoing (v w : Vel) (σ : sphere (0 : Vel) 1) :
    discRoot v w ≤ outgoingQ v w σ := by
  obtain ⟨e,he⟩ := angular_axis v w
  have he' : ‖e.val‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using e.property
  have hs : ‖σ.val‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using σ.property
  have h : (inner ℝ e.val σ.val) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    have hh := abs_real_inner_le_norm e.val σ.val
    rw [he',hs,one_mul] at hh
    exact pow_le_one₀ (abs_nonneg _) hh
  apply Real.sqrt_le_iff.mpr
  refine ⟨(outgoingQ_pos v w σ).le,?_⟩
  rw [outgoingQ_sq v w e he,← outgoing_discriminant]
  exact sub_le_sub_left (mul_le_of_le_one_right (sq_nonneg _) h) _

private theorem logFactor_ge_one (v : Vel) : 1 ≤ logFactor v := by
  apply Real.one_le_rpow _ (by norm_num)
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
    (le_add_of_nonneg_right (bracket_pos v).le)

private theorem logFactor_product {v x y : Vel} (h : bracket v ≤ bracket x * bracket y) :
    logFactor v ≤ 2 * (logFactor x * logFactor y) := by
  let L := fun z : Vel => Real.log (Real.exp 1 + bracket z)
  have hl (z : Vel) : 1 ≤ L z := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (le_add_of_nonneg_right (bracket_pos z).le)
  have hsub : L v ≤ L x + L y := by
    have hx := bracket_pos x
    have hy := bracket_pos y
    have he : 1 ≤ Real.exp 1 := (Real.one_lt_exp_iff.mpr zero_lt_one).le
    unfold L
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (add_pos (Real.exp_pos _) (bracket_pos _)) ?_
    linarith only [h, mul_pos (Real.exp_pos 1) hx, mul_pos (Real.exp_pos 1) hy,
      le_mul_of_one_le_left (Real.exp_pos 1).le he]
  have hx := zero_lt_one.trans_le (hl x)
  have hy := zero_lt_one.trans_le (hl y)
  have hh : L v ≤ 2 * (L x * L y) := by
    linarith only [hsub,le_mul_of_one_le_left hy.le (hl x),le_mul_of_one_le_right hx.le (hl y)]
  have h₂ : (2 : ℝ) ^ (9 / 10 : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show (1 : ℝ) ≤ 2 by norm_num) (show (9 / 10 : ℝ) ≤ 1 by norm_num)
  refine (Real.rpow_le_rpow (profile_log_pos v).le hh (by norm_num : (0 : ℝ) ≤ 9 / 10)).trans ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (mul_pos hx hy).le,Real.mul_rpow hx.le hy.le]
  exact mul_le_mul_of_nonneg_right h₂ (by positivity)

private theorem outgoing_profile_le (k : Kernel) (v w : Vel) (σ : sphere (0 : Vel) 1) :
    profile k (postV v w σ) * profile k (postW v w σ) ≤
      2 / (logFactor v * discRoot v w ^ k.γ) * (1 / outgoingQ v w σ) ^ 3 := by
  let x := postV v w σ
  let y := postW v w σ
  have hd := (bracket_pos v).trans_le (discRoot_ge_left v w)
  have hq := outgoingQ_pos v w σ
  have hl := zero_lt_one.trans_le (logFactor_ge_one v)
  have hx := bracket_pos x
  have hy := bracket_pos y
  have hc : logFactor v / 2 ≤ logFactor x * logFactor y := by
    have h : bracket v ≤ bracket x * bracket y :=
      (discRoot_ge_left v w).trans (discRoot_le_outgoing v w σ)
    linarith only [logFactor_product h]
  change 1 / (bracket x ^ degree k * logFactor x) * (1 / (bracket y ^ degree k * logFactor y)) ≤ _
  rw [one_div_mul_one_div,mul_mul_mul_comm,← Real.mul_rpow hx.le hy.le]
  change 1 / (outgoingQ v w σ ^ degree k * (logFactor x * logFactor y)) ≤ _
  rw [degree,Real.rpow_add hq, Real.rpow_ofNat]
  have hpow := Real.rpow_le_rpow hd.le (discRoot_le_outgoing v w σ) k.nonneg
  refine (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul (mul_le_mul_of_nonneg_left hpow (pow_pos hq 3).le) hc
      (by positivity) (by positivity))).trans_eq ?_
  field_simp

private theorem outgoing_profile_root (k : Kernel) (v w : Vel) :
    Integrable (fun σ : sphere (0 : Vel) 1 =>
      profile k (postV v w σ) * profile k (postW v w σ)) scattering ∧
    (∫ σ : sphere (0 : Vel) 1, profile k (postV v w σ) * profile k (postW v w σ)
        ∂scattering) ≤
      3 / (logFactor v * (((bracket v ^ 2 + bracket w ^ 2) / 2) ^ 2 *
        (discRoot v w * discRoot v w ^ k.γ))) := by
  let F := fun σ : sphere (0 : Vel) 1 => profile k (postV v w σ) * profile k (postW v w σ)
  have hm : Measurable F := by unfold F postV postW profile bracket; fun_prop
  have hc := (outgoing_three v w).1.const_mul (2 / (logFactor v * discRoot v w ^ k.γ))
  have hi : Integrable F scattering := by
    refine hc.mono' hm.aestronglyMeasurable (ae_of_all _ fun σ => ?_)
    have hn : 0 ≤ F σ := mul_nonneg (profile_pos _ _).le (profile_pos _ _).le
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact outgoing_profile_le k v w σ
  refine ⟨hi,(integral_mono hi hc (outgoing_profile_le k v w)).trans ?_⟩
  rw [integral_const_mul]
  have hd := (bracket_pos v).trans_le (discRoot_ge_left v w)
  have hl := zero_lt_one.trans_le (logFactor_ge_one v)
  refine (mul_le_mul_of_nonneg_left (outgoing_three v w).2 (by positivity)).trans_eq ?_
  unfold discRoot
  simp only [div_eq_mul_inv,mul_inv]
  ring

/-- The angular estimate after (2.4), with the factor L(V)⁻ᑫ retained
and the full discriminant exponent p/2 − 1. -/
theorem outgoing_profile (k : Kernel) (v w : Vel) :
    Integrable (fun σ : sphere (0 : Vel) 1 =>
      profile k (postV v w σ) * profile k (postW v w σ)) scattering ∧
    (∫ σ : sphere (0 : Vel) 1, profile k (postV v w σ) * profile k (postW v w σ)
        ∂scattering) ≤
      3 / (Real.log (Real.exp 1 + bracket v) ^ (9 / 10 : ℝ) *
        (((bracket v ^ 2 + bracket w ^ 2) / 2) ^ 2 *
          (bracket v ^ 2 + ‖w‖ ^ 2 + (inner ℝ v w) ^ 2) ^ (degree k / 2 - 1))) := by
  have h := outgoing_profile_root k v w
  have hd : 0 < bracket v ^ 2 + ‖w‖ ^ 2 + (inner ℝ v w) ^ 2 := by
    have := bracket_pos v
    positivity
  rw [show degree k / 2 - 1 = 1 / 2 + 1 / 2 * k.γ by unfold degree; ring,
    Real.rpow_add hd,Real.rpow_mul hd.le,← Real.sqrt_eq_rpow]
  exact h

/-- The angular product decays at least as U⁻⁵⁻ᵞ in the partner
bracket, uniformly even before restricting the incoming velocity. -/
theorem outgoing_profile_decay (k : Kernel) (v w : Vel) :
    (∫ σ : sphere (0 : Vel) 1, profile k (postV v w σ) * profile k (postW v w σ)
        ∂scattering) ≤ 12 / bracket w ^ (5 + k.γ) := by
  have hw := bracket_pos w
  have h₁ := discRoot_ge_right v w
  have h₂ := Real.rpow_le_rpow hw.le h₁ k.nonneg
  have h₃ : bracket w ^ 2 / 2 ≤ (bracket v ^ 2 + bracket w ^ 2) / 2 := by
    linarith only [sq_nonneg (bracket v)]
  have hden := mul_le_mul (logFactor_ge_one v)
    (mul_le_mul (pow_le_pow_left₀ (by positivity) h₃ 2)
      (mul_le_mul h₁ h₂ (by positivity) (hw.le.trans h₁)) (by positivity) (sq_nonneg _))
    (by positivity) (zero_le_one.trans (logFactor_ge_one v))
  refine (outgoing_profile_root k v w).2.trans
    ((div_le_div_of_nonneg_left (by norm_num) (by positivity) hden).trans_eq ?_)
  rw [Real.rpow_add hw, Real.rpow_ofNat]
  have hpow := Real.rpow_pos_of_pos hw k.γ
  field_simp
  ring

private theorem angular_constant_le_soft (v w : Vel) :
    (∫ σ, angularWeight .constant v w σ ∂scattering) ≤ 3 * softPartner v w := by
  have hm := (outgoing_profile_root .constant v w).2
  have hl := zero_lt_one.trans_le (logFactor_ge_one v)
  have hp := profile_pos .constant v
  unfold angularWeight
  rw [integral_div,integral_const_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm
    (Real.rpow_nonneg (norm_nonneg _) _)) hp.le).trans_eq ?_
  have hc : profile .constant v = 1 / (bracket v ^ 3 * logFactor v) := by
    simp only [profile,degree,Kernel.constant,add_zero,Real.rpow_ofNat,logFactor]
  rw [hc,show Kernel.constant.γ = 0 from rfl,zero_sub,Real.rpow_neg_one,
    Real.rpow_zero,mul_one]
  unfold softPartner
  change _ = 3 * (bracket v ^ 3 /
    (‖v - w‖ * (((bracket v ^ 2 + bracket w ^ 2) / 2) ^ 2 * discRoot v w)))
  simp only [div_eq_mul_inv,mul_inv,inv_inv,one_mul]
  have he := mul_inv_cancel₀ hl.ne'
  calc
    _ = (logFactor v * (logFactor v)⁻¹) * (3 * (bracket v ^ 3 *
        (‖v-w‖⁻¹ * ((((bracket v ^ 2 + bracket w ^ 2) * (2:ℝ)⁻¹) ^ 2)⁻¹ *
          (discRoot v w)⁻¹)))) := by ring
    _ = _ := by rw [he,one_mul]

/-- The cubic saving in (2.4) at γ = 0 on the restricted region
|w| < δ V. At general γ, `angular_integral_small` gives a quadratic saving. -/
theorem angular_integral_constant_small {v : Vel} (hv : 2 ≤ bracket v)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) :
    (∫ z : CollisionSpace, angularWeight .constant v z.1 z.2
      ∂(volume.restrict (ball (0 : Vel) (δ * bracket v))).prod scattering) ≤
        32 * Real.pi * δ ^ 3 := by
  let S := ball (0 : Vel) (δ * bracket v)
  have hi := (angular_integral_on .constant v S).1
  have hj : Integrable (softPartner v) (volume.restrict S) :=
    (soft_partner_integral v).1.integrableOn
  rw [integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left (hj.const_mul 3) (angular_constant_le_soft v)).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (soft_partner_small hv hδ hδ')
    (by norm_num : (0 : ℝ) ≤ 3)).trans_eq (by ring)

end BoltzmannBlowup
