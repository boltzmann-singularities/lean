module

public import BoltzmannBlowup.Fluid.UniformPerturb.Critical

/-!
# An integrable coefficient for the gain from two narrow inputs

The unrestricted maximum in velocity of the normalized right-hand
side of `eq:plane` is too singular at the focusing time. Integrate
instead at fixed output velocity. Its time integral is uniformly
bounded, allowing this term to be absorbed by weighting the broad
part of the derivative estimate more heavily.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

namespace BoltzmannBlowup.Fluid.UniformPerturb

open Mild Perturb
open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

variable {ε T U B D C A a : ℝ} {G : ℝ → Gas} {F H : Gas}


namespace Fast

variable {K P L t : ℝ} {x y v : Vel}

/-- The coefficient on the critical broad tail coming from (4.3)
when the two orders are p and q. -/
def rate (ε T t : ℝ) (v : Vel) := bracket v ^ (1 + transportB) *
  min 1 ((|(T - t) / ε| * bracket v ^ (1 + transportB))⁻¹ ^ 2)

/-- Nonnegativity of the coefficient. -/
theorem rate_nonneg (ε T t : ℝ) (v : Vel) : 0 ≤ rate ε T t v :=
  mul_nonneg (Real.rpow_nonneg (bracket_pos v).le _) (le_min zero_le_one (sq_nonneg _))

/-- Convert the plane bound to the coefficient times the critical tail. -/
theorem rate_mul (ε T t : ℝ) (x v : Vel) :
    broad 2 1 x v * min 1 ((|(T - t) / ε| * bracket v ^ (1 + transportB))⁻¹ ^ 2) =
      rate ε T t v * critical x v := by
  have he : bracket v ^ (1 + transportB) * bracket v ^ (-(3 + transportB)) =
      bracket v ^ (-(2:ℝ)) := by
    rw [← Real.rpow_add (bracket_pos v),show 1 + transportB + -(3 + transportB) = -2 by ring]
  unfold rate critical broad
  rw [← he]
  ring

private theorem reciprocal_square (x : ℝ) :
    min 1 (|x|⁻¹ ^ 2) ≤ 2 * (1 + ‖x‖ ^ 2)⁻¹ := by
  rw [Real.norm_eq_abs,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  rcases le_total (|x| ^ 2) 1 with h|h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (by linarith only [h])
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
    rw [inv_pow, inv_mul_le_iff₀ (zero_lt_one.trans_le h)]
    linarith only [h]

/-- Uniform absolute time integral at fixed velocity, over the entire real line. -/
theorem rate_mass (hε : 0 < ε) :
    ∃ E > (0:ℝ), ∀ (T : ℝ) (v : Vel),
      IntegralBound volume (fun s => rate ε T s v) E := by
  let f := fun s : ℝ => (1 + ‖s‖ ^ 2) ^ (-(2:ℝ)/2)
  have hi : Integrable f := integrable_rpow_neg_one_add_norm_sq (by simp)
  have hn (s : ℝ) : 0 ≤ f s := by unfold f; positivity
  let D := 1 + ∫ s, f s
  have hD : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg hn)
  have hb : IntegralBound volume f D :=
    IntegralBound.of_nonneg hn hi (le_add_of_nonneg_left zero_le_one)
  refine ⟨2*ε*D,by positivity,fun T v => ?_⟩
  let V := bracket v ^ (1 + transportB)
  have hV : 0 < V := Real.rpow_pos_of_pos (bracket_pos _) _
  have hr := hb.affine (-(V/ε*T)) (div_pos hV hε).ne'
  rw [abs_of_pos (div_pos hV hε),Module.finrank_self,pow_one,inv_div] at hr
  have he : 2 * ε * D = (V*2) * (ε/V*D) := by field_simp
  rw [he]
  refine hr.dom (by positivity) (fun s => ?_)
  have hx : |-(V/ε*T) + (V/ε) • s| = |(T-s)/ε| * V := by
    rw [smul_eq_mul,show -(V/ε*T) + V/ε*s = -((T-s)/ε * V) by ring,
      abs_neg,abs_mul,abs_of_pos hV]
  have hs := reciprocal_square (-(V/ε*T) + (V/ε) • s)
  rw [hx] at hs
  unfold f
  rw [abs_of_nonneg (rate_nonneg ..),show -(2:ℝ)/2 = -1 by norm_num,
    Real.rpow_neg_one,mul_assoc]
  exact mul_le_mul_of_nonneg_left hs hV.le

end Fast

end BoltzmannBlowup.Fluid.UniformPerturb
