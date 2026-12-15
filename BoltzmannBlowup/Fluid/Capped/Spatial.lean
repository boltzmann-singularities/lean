module

public import BoltzmannBlowup.Fluid.Capped.Reference

/-!
# Spatial tails in the capped approximation

For Remark 4 (`sec:conclude`), a perturbation initially compact in position
has an integrable polynomial majorant. A velocity supremum supplies the
spatial weight when a free flight crosses a large distance.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Capped

open BoltzmannBlowup.Regular (norm_le_bracket bracket_le_norm)

variable {ε U t A B : ℝ} {f g : Vel → ℝ} {d : Vel → Vel → ℝ}

/-- A uniform pointwise comparison of two velocity slices. -/
theorem Slice.difference (h : Slice B f) (k : Slice B g) {m : ℝ} (hm : m ≤ 12) (v : Vel) :
    |f v - g v| ≤ (B+B) * bracket v ^ (-m) := by
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (h.decay hm _) (k.decay hm _))

/-- Any perturbed datum compactly supported in position relative to
the Maxwellian satisfies the required joint decay. -/
theorem Data.spatial (h : Data d) {R : ℝ} (hR : ∀ x v, R ≤ ‖x‖ → d x v = M v) :
    Spatial d := by
  obtain ⟨B,hm,hb⟩ := h.common
  have hB := hm.pos
  refine ⟨(B+B)*(1+|R|)^(4:ℝ), by positivity, fun x v => ?_⟩
  have hx := bracket_pos x
  have hv := bracket_pos v
  by_cases hr : R ≤ ‖x‖
  · rw [hR x v hr, sub_self, abs_zero]
    positivity
  have hc : bracket x ≤ (1+|R|)*1 := by
    rw [mul_one]
    exact (bracket_le_norm _).trans (add_le_add_right ((le_of_not_ge hr).trans (le_abs_self _)) _)
  have hw := Gain.decay_compare hx zero_lt_one (by positivity : 0 < 1+|R|)
    (by norm_num : (0:ℝ) ≤ 4) hc
  rw [Real.one_rpow] at hw
  refine ((hb x).difference hm (by norm_num : (7:ℝ) ≤ 12) v).trans ?_
  rw [mul_assoc (B+B)]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hw) (by positivity)

/-- The spatial tail implies phase integrability with two velocity moments. -/
theorem Spatial.integrable (h : Spatial d) (hf : Data d) :
    Integrable (phaseWeight 2 (d - Moments.equilibrium)) (volume.prod volume) := by
  obtain ⟨C,hC,hc⟩ := h
  have hi := ((Gain.integrable_bracket (by norm_num : (3:ℝ) < 4)).const_mul C).mul_prod
    (Gain.integrable_bracket (by norm_num : (3:ℝ) < 5))
  have hm : Measurable (Function.uncurry (d - Moments.equilibrium)) :=
    hf.continuous.measurable.sub Moments.equilibrium_meas
  refine hi.mono' (Moments.phaseWeight_meas _ hm).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Moments.phaseWeight_nonneg _ _ p)]
  refine (mul_le_mul_of_nonneg_left (hc p.1 p.2) (Moments.weight_pos 2 p.2).le).trans_eq ?_
  rw [mul_left_comm, ← Real.rpow_add (bracket_pos p.2)]
  norm_num

/-- Cost of transferring the spatial tail along a flight of duration at most U. -/
def flightCost (ε U : ℝ) := (2 * (1 + U/ε)) ^ (4:ℝ)

/-- Positivity of the transfer constant. -/
theorem flightCost_pos (hε : 0 < ε) (hU : 0 ≤ U) : 0 < flightCost ε U := by
  unfold flightCost
  positivity

private theorem flight_cases (hε : 0 < ε) (ht : |t| ≤ U) (y v : Vel) :
    bracket (freeX ε t y v) ≤ 2 * (1+U/ε) * bracket y ∨
    bracket (freeX ε t y v) ≤ 2 * (1+U/ε) * bracket v := by
  have hU := (abs_nonneg t).trans ht
  have hs : ‖y - freeX ε t y v‖ ≤ (U/ε) * bracket v := by
    rw [freeX, norm_sub_rev, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos hε]
    exact mul_le_mul (div_le_div_of_nonneg_right ht hε.le) (norm_le_bracket _)
      (norm_nonneg _) (by positivity)
  have hq := (Gain.bracket_triangle (freeX ε t y v) y).trans (add_le_add_left hs _)
  have hy := bracket_pos y
  have hv := bracket_pos v
  rcases le_total (bracket v) (bracket y) with h | h
  · left
    refine hq.trans ?_
    nlinarith only [hy, mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ U/ε),
      mul_nonneg (by positivity : 0 ≤ U/ε) hy.le]
  · right
    refine hq.trans ?_
    nlinarith only [h,hv,mul_nonneg (by positivity : 0 ≤ U/ε) hv.le]

/-- A uniform velocity bound with twelve inverse powers and a mixed bound
with four spatial and seven velocity powers imply the same mixed bound at
the endpoint of the flight. -/
theorem flight_spatial (hε : 0 < ε) (ht : |t| ≤ U) (hA : 0 ≤ A)
    {y v : Vel} {z : ℝ}
    (hy : z ≤ A * bracket y ^ (-(4:ℝ)) * bracket v ^ (-(7:ℝ)))
    (hv : z ≤ A * bracket v ^ (-(12:ℝ))) :
    z ≤ A * flightCost ε U * bracket (freeX ε t y v) ^ (-(4:ℝ)) * bracket v ^ (-(7:ℝ)) := by
  have hU := (abs_nonneg t).trans ht
  have hV := bracket_pos v
  have key (p : Vel) (h : bracket (freeX ε t y v) ≤ 2*(1+U/ε)*bracket p) :
      A * bracket p ^ (-(4:ℝ)) ≤ A * flightCost ε U * bracket (freeX ε t y v) ^ (-(4:ℝ)) := by
    rw [mul_assoc,flightCost]
    exact mul_le_mul_of_nonneg_left (Gain.decay_compare (bracket_pos _) (bracket_pos _)
      (by positivity) (by norm_num) h) hA
  rcases flight_cases hε ht y v with h | h
  · exact hy.trans (mul_le_mul_of_nonneg_right (key y h) (by positivity))
  · refine hv.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (key v h)
      (by positivity : 0 ≤ bracket v ^ (-(7:ℝ)))))
    rw [mul_assoc, ← Real.rpow_add hV]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (Moments.bracket_one v) (by norm_num)) hA

end BoltzmannBlowup.Fluid.Capped
