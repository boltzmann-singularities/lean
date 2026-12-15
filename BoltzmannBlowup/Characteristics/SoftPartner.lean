module

public import BoltzmannBlowup.Collision.Geometry
public import BoltzmannBlowup.Characteristics.LossTail

/-!
# Partner velocity integration at the constant-kernel endpoint of (2.4)

Use the translated radial majorant from the loss proof with M = V.
On a small partner ball the relative velocity is comparable to V,
giving a cubic saving from the volume of the ball.

§2.2, `eq:angular` (2.4). Main declarations `soft_partner_integral` and `soft_partner_small`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Metric

namespace BoltzmannBlowup

/-- The angular bound after removing the numerical factor at γ = 0. -/
def softPartner (v w : Vel) : ℝ :=
  bracket v ^ 3 / (‖v - w‖ * (((bracket v ^ 2 + bracket w ^ 2) / 2) ^ 2 *
    Real.sqrt (bracket v ^ 2 + ‖w‖ ^ 2 + (inner ℝ v w) ^ 2)))

private theorem soft_bound {V r d S D : ℝ} (hv : 0 < V) (hr : 0 ≤ r)
    (hd : 0 < d) (ht : d ≤ V + r) (hs : V ^ 2 + r ^ 2 ≤ 2 * S)
    (hD : V + r ≤ 2 * D) :
    V ^ 3 / (d * (S ^ 2 * D)) ≤ 16 * V * tailRadial V d := by
  have hs' : (V + r) ^ 2 ≤ 4 * S := by nlinarith [sq_nonneg (V - r)]
  have hS : 0 < S := by nlinarith
  have hD' : 0 < D := by linarith
  have hmax : max d V ≤ V + r := max_le ht (le_add_of_nonneg_right hr)
  have hmax' := hd.trans_le (le_max_left d V)
  have hV : V ^ 2 ≤ 2 * S := (le_add_of_nonneg_right (sq_nonneg r)).trans hs
  have htD := ht.trans hD
  have hm := (pow_le_pow_left₀ hmax'.le hmax 2).trans hs'
  have hz : V ^ 2 * d * max d V ^ 2 ≤ 16 * (S ^ 2 * D) := by
    calc
      _ ≤ (2 * S) * (2 * D) * (4 * S) := by gcongr
      _ = _ := by ring
  unfold tailRadial
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  convert! mul_le_mul_of_nonneg_left hz (mul_nonneg hv.le hd.le) using 1 <;> ring

/-- Integrating over the full partner space. -/
theorem soft_partner_integral (v : Vel) :
    Integrable (softPartner v) ∧ (∫ w : Vel, softPartner v w) ≤ 128 * Real.pi := by
  have hv : 0 < bracket v := by unfold bracket; positivity
  obtain ⟨hi, he⟩ := tailRadial_integral hv
  let B := fun w : Vel => 16 * bracket v * tailRadial (bracket v) ‖w - v‖
  have hiB : Integrable B := (hi.comp_sub_right v).const_mul _
  have hm : Measurable (softPartner v) := by
    unfold softPartner bracket
    fun_prop
  have hn (w : Vel) : 0 ≤ softPartner v w := by
    unfold softPartner
    positivity
  have hu : softPartner v ≤ᵐ[volume] B := by
    filter_upwards [volume.ae_ne v] with w hw
    have ht := norm_sub_le v w
    have hnorm : ‖v‖ ≤ bracket v :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
    unfold B softPartner
    rw [norm_sub_rev w v]
    refine soft_bound hv (norm_nonneg w) (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hw)))
      (ht.trans (by gcongr)) ?_ ?_
    · rw [bracket_sq w]
      linarith
    · have h : bracket v ^ 2 + ‖w‖ ^ 2 + (inner ℝ v w) ^ 2 ≥ 0 := by positivity
      apply le_of_sq_le_sq _ (by positivity)
      have hs := Real.sq_sqrt h
      nlinarith only [sq_nonneg (bracket v - ‖w‖), sq_nonneg (inner ℝ v w),
        Real.sqrt_nonneg (bracket v ^ 2 + ‖w‖ ^ 2 + (inner ℝ v w) ^ 2), hs,
        sq_nonneg (bracket v), sq_nonneg ‖w‖]
  have hI : Integrable (softPartner v) := by
    refine hiB.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hu] with w hw
    rwa [Real.norm_eq_abs, abs_of_nonneg (hn w)]
  refine ⟨hI, (integral_mono_ae hI hiB hu).trans ?_⟩
  unfold B
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun w : Vel => tailRadial (bracket v) ‖w‖) v, he]
  exact le_of_eq (by field_simp; norm_num)

/-- The gain from small partner velocities enjoys the restricted bound
required for the remainder in (2.8). -/
theorem soft_partner_small {v : Vel} (hv : 2 ≤ bracket v) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1 / 4) :
    (∫ w in ball (0 : Vel) (δ * bracket v), softPartner v w) ≤
      (32 * Real.pi / 3) * δ ^ 3 := by
  have hv' : 0 < bracket v := by linarith
  have hbig : 3 / 4 * bracket v ≤ ‖v‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    nlinarith only [bracket_sq v, hv, sq_nonneg (bracket v - 2)]
  have hbound (w : Vel) (hw : w ∈ ball (0 : Vel) (δ * bracket v)) :
      softPartner v w ≤ 8 / bracket v ^ 3 := by
    rw [mem_ball, dist_zero_right] at hw
    have hd : bracket v / 2 ≤ ‖v - w‖ := by
      linarith only [hw, hbig, norm_sub_norm_le v w, mul_lt_mul_of_pos_right hδ' hv']
    have hS : bracket v ^ 2 / 2 ≤ (bracket v ^ 2 + bracket w ^ 2) / 2 := by
      linarith only [sq_nonneg (bracket w)]
    have hD : bracket v ≤ Real.sqrt (bracket v ^ 2 + ‖w‖ ^ 2 + (inner ℝ v w) ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg ‖w‖, sq_nonneg (inner ℝ v w)])
    unfold softPartner
    calc
      _ ≤ bracket v ^ 3 / (bracket v / 2 * ((bracket v ^ 2 / 2) ^ 2 * bracket v)) := by
        gcongr
      _ = _ := by field_simp; norm_num
  have hc : IntegrableOn (fun _ : Vel => 8 / bracket v ^ 3)
      (ball (0 : Vel) (δ * bracket v)) :=
    integrableOn_const (by rw [EuclideanSpace.volume_ball_fin_three]; finiteness)
  refine (setIntegral_mono_on (soft_partner_integral v).1.integrableOn hc
    measurableSet_ball hbound).trans ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real, EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  exact le_of_eq (by field_simp; ring)

end BoltzmannBlowup
