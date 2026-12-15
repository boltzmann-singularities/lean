module

public import BoltzmannBlowup.Fluid.Conclusion.Rate
public import BoltzmannBlowup.Fluid.Perturb.Lipschitz
public import BoltzmannBlowup.Fluid.Expansion.Gaussian

/-!
# Estimates at zero velocity

The polynomial gain at zero velocity only requires an exponent above
two. This removes the time singularity in `eq:gain` at the point
where we detect the loss of regularity in `eq:diff`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

open Gain Mild Perturb

variable {ε T U B c δ A t : ℝ} {G H F : Gas} {d : Bool}

/-- Gain evaluated at zero velocity. -/
def gainZero (F : Gas) (t : ℝ) (x : Vel) := Qplus (F t x) (F t x) 0

/-- The derivative along a line of zero velocity is an ordinary time derivative. -/
theorem zero_velocity_equation (h : Solution ε T U B F) (hU : T ≤ U)
    (ht : t ∈ Ioo 0 T) (x : Vel) : HasDerivAt (fun s => F s x 0)
    ((ε^2)⁻¹ * (gainZero F t x - F t x 0 * rho F t x)) t := by
  have htt := ht.2.trans_le hU
  have he := (h.flow t ⟨ht.1.le,htt.le⟩ ht.2.ne x 0).hasDerivAt (Icc_mem_nhds ht.1 htt)
  simpa only [freeX, smul_zero, add_zero, Q_self, gainZero, rho] using he

private theorem poly_weight (ε T t : ℝ) (x v : Vel) :
    envelope ε T t x v ≤ 2 * bracket v ^ (-decayQ) :=
  (envelope_le_weight _ _ _ _ _).trans (weight_le _ _ _ _ _)

private theorem slice_poly {x : Vel} {f : Vel → ℝ}
    (h : Slice ε T t B x f) (hB : 0 ≤ B) (v : Vel) :
    |f v| ≤ (2*B) * bracket v ^ (-decayQ) :=
  (h.bound _).trans ((mul_le_mul_of_nonneg_left (poly_weight _ _ _ _ _) hB).trans_eq (by ring))

/-- A time-independent bound on the gain despite possible density concentration. -/
theorem gainZero_uniform (h : Solution ε T U B F) (hB : 0 ≤ B) :
    ∃ C > (0:ℝ), ∀ t ∈ Icc 0 U, ∀ x, |gainZero F t x| ≤ C := by
  obtain ⟨C,hC,hc⟩ := polynomial_gain_zero (m := decayQ) (by norm_num [decayQ])
  refine ⟨2*B*(2*B)*C+1,by positivity,fun t ht x => ?_⟩
  have h' (v) : |F t x v| ≤ 2*B * bracket v ^ (-decayQ) :=
    (h.bound t ht x v).trans ((mul_le_mul_of_nonneg_left (poly_weight _ _ _ _ _) hB).trans_eq
      (by ring))
  exact (hc.dom (by positivity) (by positivity) h' h').abs_le.trans
    (le_add_of_nonneg_right zero_le_one)

/-- Both the density in phase space and the gain at v = 0 are uniformly
Lipschitz in position, even in the limit t ↑ T. -/
theorem gainZero_increment (h : SpatialBound ε T U B A F) :
    ∃ C > (0:ℝ), ∀ t ∈ Icc 0 U, ∀ x y, |F t x 0 - F t y 0| ≤ C * ‖y-x‖ ∧
      |gainZero F t x - gainZero F t y| ≤ C * ‖y-x‖ := by
  obtain ⟨D,hD,hd⟩ := polynomial_gain_zero (m := decayQ) (by norm_num [decayQ])
  have hb := h.pos
  have ha := hb.trans_le h.ge
  refine ⟨4*A + 4*A*(4*B)*D,by positivity,fun t ht x y => ?_⟩
  have hi := h.inc t ht x y
  have hx := slice_poly hi.left hb.le
  have hy := slice_poly hi.right hb.le
  have hp (v : Vel) :
      |(F t x - F t y) v| ≤ (4*A*‖y-x‖) * bracket v ^ (-decayQ) := by
    exact (hi.diff v).trans ((mul_le_mul_of_nonneg_left
      (add_le_add (weight_le _ _ _ _ _) (weight_le _ _ _ _ _)) (by positivity)).trans_eq
        (by ring))
  have hq (v : Vel) : |(F t x + F t y) v| ≤ 4*B * bracket v ^ (-decayQ) :=
    (abs_add_le _ _).trans ((add_le_add (hx v) (hy v)).trans_eq (by ring))
  constructor
  · have hh := hp 0
    simp only [Pi.sub_apply, bracket, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, Real.sqrt_one, Real.one_rpow, mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (norm_nonneg _))
  · have hm := hi.left.measurable
    have hn := hi.right.measurable
    have he : 0 ≤ 2*B := by positivity
    unfold gainZero
    rw [Qplus_difference ((hd.dom he he hx hx).integrable hm hm)
      ((hd.dom he he hy hy).integrable hn hn) ((hd.dom he he hx hy).integrable hm hn)
      ((hd.dom he he hy hx).integrable hn hm)]
    refine (hd.dom (by positivity) (by positivity) hp hq).abs_le.trans ?_
    linarith only [mul_nonneg ha.le (norm_nonneg (y-x))]

end BoltzmannBlowup.Fluid
