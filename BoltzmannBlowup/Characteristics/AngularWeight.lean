module

public import BoltzmannBlowup.Characteristics.Outgoing
public import BoltzmannBlowup.Characteristics.SoftPartner
public import BoltzmannBlowup.Characteristics.HardPartner

/-!
# Angular averaging in (2.4) for every admissible γ

The logarithmic quotient is bounded by two. The remaining dependence
on γ is a single positive base raised to γ, bounded by the sum of its
endpoint values. We then integrate the true sphere densities using the
two estimates from the polar comparison.

§2.2, `eq:angular` (2.4). Main declarations `angularWeight_le` and `angularWeight_bound`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric

namespace BoltzmannBlowup

/-- Integrand in (2.4) before taking the angular average. -/
def angularWeight (k : Kernel) (v w : Vel) (σ : sphere (0 : Vel) 1) : ℝ :=
  ‖v - w‖ ^ (k.γ - 1) *
    (profile k (postV v w σ.val) * profile k (postW v w σ.val)) / profile k v

/-- The logarithmic factor L(V)^q in the denominator of the velocity profile. -/
private def angularLog (v : Vel) : ℝ :=
  Real.log (Real.exp 1 + bracket v) ^ (9 / 10 : ℝ)

private theorem bracket_positive (v : Vel) : 0 < bracket v := by
  unfold bracket
  positivity

private theorem log_one (v : Vel) : 1 ≤ Real.log (Real.exp 1 + bracket v) := by
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
    (le_add_of_nonneg_right (bracket_positive v).le)

private theorem angularLog_pos (v : Vel) : 0 < angularLog v :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le (log_one v)) _

private theorem angularLog_bound (v w : Vel) (σ : sphere (0 : Vel) 1) :
    angularLog v /
      (angularLog (postV v w σ.val) * angularLog (postW v w σ.val)) ≤ 2 := by
  let x := postV v w σ.val
  let y := postW v w σ.val
  have hσ : ‖σ.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using σ.property
  have hx := bracket_positive x
  have hy := bracket_positive y
  have hsum : bracket v ≤ bracket x + bracket y := by
    have he : ‖x‖ ^ 2 + ‖y‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := collision_energy v w σ.val hσ
    apply le_of_sq_le_sq _ (add_nonneg hx.le hy.le)
    rw [add_sq, bracket_sq v, bracket_sq x, bracket_sq y]
    linarith only [he, sq_nonneg ‖w‖, mul_pos hx hy]
  let L (z : Vel) := Real.log (Real.exp 1 + bracket z)
  have hl : L v ≤ L x + L y := by
    have h₁ : 1 ≤ Real.exp 1 := (Real.one_lt_exp_iff.mpr zero_lt_one).le
    have h₂ : 0 < Real.exp 1 := Real.exp_pos _
    unfold L
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (add_pos h₂ (bracket_positive v)) ?_
    linarith only [hsum, mul_nonneg hx.le hy.le, le_mul_of_one_le_left hx.le h₁,
      le_mul_of_one_le_left hy.le h₁, le_mul_of_one_le_left h₂.le h₁]
  have hlx : 1 ≤ L x := log_one x
  have hly : 1 ≤ L y := log_one y
  have hx' := zero_lt_one.trans_le hlx
  have hy' := zero_lt_one.trans_le hly
  have hl' : L v ≤ 2 * (L x * L y) := by
    linarith only [hl, le_mul_of_one_le_left hy'.le hlx, le_mul_of_one_le_right hx'.le hly]
  have h₂ : (2 : ℝ) ^ (9 / 10 : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show (1 : ℝ) ≤ 2 by norm_num) (show (9 / 10 : ℝ) ≤ 1 by norm_num)
  apply (div_le_iff₀ (mul_pos (angularLog_pos x) (angularLog_pos y))).mpr
  change L v ^ (9 / 10 : ℝ) ≤ 2 * (L x ^ (9 / 10 : ℝ) * L y ^ (9 / 10 : ℝ))
  have hz : 0 < L v := zero_lt_one.trans_le (log_one v)
  refine (Real.rpow_le_rpow hz.le hl' (by norm_num : (0 : ℝ) ≤ 9 / 10)).trans ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (mul_pos hx' hy').le,
    Real.mul_rpow hx'.le hy'.le]
  exact mul_le_mul_of_nonneg_right h₂ (by positivity)

private theorem interpolate_velocity (k : Kernel) {d V Q : ℝ}
    (hd : 0 < d) (hv : 0 < V) (hq : 0 < Q) :
    d ^ (k.γ - 1) * V ^ degree k / Q ^ degree k ≤
      V ^ 3 / d * (1 / Q) ^ 3 + V ^ 4 * (1 / Q) ^ 4 := by
  let R := d * V / Q
  have hr : 0 < R := div_pos (mul_pos hd hv) hq
  have hγ : R ^ k.γ ≤ 1 + R := by
    rcases le_total R 1 with h | h
    · exact (Real.rpow_le_one hr.le h k.nonneg).trans (le_add_of_nonneg_right hr.le)
    · have hh := Real.rpow_le_rpow_of_exponent_le h k.le_one
      rw [Real.rpow_one] at hh
      exact hh.trans (le_add_of_nonneg_left zero_le_one)
  calc
    _ = V ^ 3 / d * (1 / Q) ^ 3 * R ^ k.γ := by
      unfold R degree
      rw [Real.rpow_sub_one hd.ne', Real.rpow_add hv, Real.rpow_add hq,
        Real.rpow_ofNat, Real.rpow_ofNat, Real.div_rpow (mul_pos hd hv).le hq.le,
        Real.mul_rpow hd.le hv.le]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ ≤ V ^ 3 / d * (1 / Q) ^ 3 * (1 + R) :=
      mul_le_mul_of_nonneg_left hγ (by positivity)
    _ = _ := by
      have h : V ^ 3 / d * (1 / Q) ^ 3 * R = V ^ 4 * (1 / Q) ^ 4 := by
        calc
          _ = (d * d⁻¹) * (V ^ 4 * (1 / Q) ^ 4) := by unfold R; ring
          _ = _ := by rw [mul_inv_cancel₀ hd.ne', one_mul]
      rw [mul_add, mul_one, h]

/-- Factor the powers of the incoming and outgoing brackets away from
the logarithmic terms. -/
theorem angularWeight_le (k : Kernel) (v w : Vel) (hne : w ≠ v)
    (σ : sphere (0 : Vel) 1) :
    angularWeight k v w σ ≤
      2 * (bracket v ^ 3 / ‖v - w‖ * (1 / outgoingQ v w σ) ^ 3 +
        bracket v ^ 4 * (1 / outgoingQ v w σ) ^ 4) := by
  let x := postV v w σ.val
  let y := postW v w σ.val
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hv := bracket_positive v
  have hq := outgoingQ_pos v w σ
  have he : angularWeight k v w σ =
      angularLog v / (angularLog x * angularLog y) *
      (‖v - w‖ ^ (k.γ - 1) * bracket v ^ degree k / outgoingQ v w σ ^ degree k) := by
    change ‖v - w‖ ^ (k.γ - 1) * (1 / (bracket x ^ degree k * angularLog x) *
      (1 / (bracket y ^ degree k * angularLog y))) / (1 / (bracket v ^ degree k * angularLog v)) =
      angularLog v / (angularLog x * angularLog y) *
      (‖v - w‖ ^ (k.γ - 1) * bracket v ^ degree k / (bracket x * bracket y) ^ degree k)
    rw [Real.mul_rpow (bracket_positive x).le (bracket_positive y).le]
    simp only [div_eq_mul_inv, mul_inv, inv_inv, one_mul]
    ring
  rw [he]
  exact mul_le_mul (angularLog_bound v w σ) (interpolate_velocity k hd hv hq)
    (by positivity) (by norm_num)

/-- The full angular integral in (2.4) is controlled by the sum of
the two endpoint majorants. -/
theorem angularWeight_bound (k : Kernel) (v w : Vel) (hne : w ≠ v) :
    Integrable (angularWeight k v w) scattering ∧
      (∫ σ, angularWeight k v w σ ∂scattering) ≤
        3 * (softPartner v w + hardPartner v w) := by
  obtain ⟨hi₃, h₃⟩ := outgoing_three v w
  obtain ⟨hi₄, h₄⟩ := outgoing_four v w
  have hj₃ := hi₃.const_mul (bracket v ^ 3 / ‖v - w‖)
  have hj₄ := hi₄.const_mul (bracket v ^ 4)
  have hj := (hj₃.add hj₄).const_mul 2
  have hm : Measurable (angularWeight k v w) := by
    unfold angularWeight profile bracket postV postW
    fun_prop
  have hi : Integrable (angularWeight k v w) scattering := by
    refine hj.mono' hm.aestronglyMeasurable (ae_of_all _ fun σ => ?_)
    have hn : 0 ≤ angularWeight k v w σ :=
      div_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (mul_nonneg (profile_pos k _).le (profile_pos k _).le)) (profile_pos k v).le
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact angularWeight_le k v w hne σ
  refine ⟨hi, (integral_mono hi hj (angularWeight_le k v w hne)).trans ?_⟩
  simp only [integral_const_mul, Pi.add_apply, integral_add hj₃ hj₄]
  have hv := bracket_positive v
  have ha := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ bracket v ^ 3 / ‖v - w‖ by positivity)
  have hb := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ bracket v ^ 4 by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add ha hb) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  unfold softPartner hardPartner
  exact le_of_eq (by simp only [div_eq_mul_inv, mul_inv]; ring)

end BoltzmannBlowup
