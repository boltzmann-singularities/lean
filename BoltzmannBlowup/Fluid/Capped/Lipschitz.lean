module

public import BoltzmannBlowup.Fluid.Capped.Velocity

/-!
# Local Lipschitz property with two different velocity weights

For the capped `eq:BE`, use the full decay exponent for the Picard limit and
a smaller one for the propagation of spatial localisation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Capped

variable {ε n B D m : ℝ} {f g : Vel → ℝ}

/-- Velocities with the prescribed inverse power have finite total mass. -/
def total (m : ℝ) := ∫ v : Vel, bracket v ^ (-m)

/-- The integral of the polynomial weight is nonnegative. -/
theorem total_nonneg (m : ℝ) : 0 ≤ total m :=
  integral_nonneg fun v => Real.rpow_nonneg (bracket_pos v).le _

/-- Integrate the difference of two velocity densities. -/
theorem Slice.mass_difference (hf : Slice B f) (hg : Slice B g) (hm : 3 < m)
    (hd : ∀ v, |f v - g v| ≤ D * bracket v ^ (-m)) :
    |mass f - mass g| ≤ D * total m := by
  rw [mass, mass, ← integral_sub hf.integrable hg.integrable, total, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (hf.integrable.sub hg.integrable).abs
      ((Gain.integrable_bracket hm).const_mul D) hd)

private theorem gain_constant (hm : 3 < m) (hm' : m ≤ 12) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f g}, Slice B f → Slice B g →
      ∀ {D : ℝ}, 0 ≤ D → (∀ v, |f v - g v| ≤ D * bracket v ^ (-m)) →
      ∀ v, |Qplus f f v - Qplus g g v| ≤ D * (B + B) * (C * bracket v ^ (-m)) := by
  obtain ⟨C,hC,hq⟩ := Gain.polynomial_gain hm
  refine ⟨C,hC,?_⟩
  intro f g hf hg D hD hd v
  have hi {a b : Vel → ℝ} (ha : Slice B a) (hb : Slice B b) :
      Integrable (QplusTerm a b v) collisionMeasure :=
    ((hq v).dom ha.pos.le hb.pos.le (ha.decay hm') (hb.decay hm')).integrable ha.meas hb.meas
  rw [Mild.Qplus_difference (hi hf hf) (hi hg hg) (hi hf hg) (hi hg hf)]
  refine ((hq v).dom (F := f-g) (G := f+g) hD (add_nonneg hf.pos.le hg.pos.le) hd ?_).abs_le
  intro z
  rw [Pi.add_apply, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf.decay hm' z) (hg.decay hm' z))

private theorem difference_formula (hf : Slice B f) (hg : Slice B g)
    (ε : ℝ) (hn : 0 < n) (v : Vel) :
    jump ε n f v - jump ε n g v =
      factor n (mass f) * (frequency ε n * (f v - g v) +
        (ε^2)⁻¹ * (Qplus f f v - Qplus g g v) -
        ((mass f - mass g)/n) * jump ε n g v) := by
  apply mul_left_cancel₀ (denominator hn hf.mass_nonneg).ne'
  rw [factor, ← mul_assoc _ _ (_ - _), mul_inv_cancel₀ (denominator hn hf.mass_nonneg).ne',
    one_mul, mul_sub, hf.jump_mul ε hn]
  linear_combination -hg.jump_mul ε hn v

private theorem difference_le (hf : Slice B f) (hg : Slice B g)
    (hε : 0 < ε) (hn : 0 < n) (v : Vel) :
    |jump ε n f v - jump ε n g v| ≤ frequency ε n * |f v - g v| +
      (ε^2)⁻¹ * |Qplus f f v - Qplus g g v| +
      (|mass f - mass g|/n) * jump ε n g v := by
  rw [difference_formula hf hg ε hn, abs_mul, abs_of_pos (factor_pos hn hf.mass_nonneg)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (factor_le hn hf.mass_nonneg)).trans
    ((abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans_eq ?_))
  rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hn,
    abs_of_pos (frequency_pos hε hn), abs_of_nonneg (hg.jump_nonneg hε hn v),
    abs_of_pos (by positivity : 0 < (ε ^ 2)⁻¹)]

/-- Local Lipschitz continuity of the jump term, also when the
difference is measured with fewer inverse velocity powers. -/
theorem jump_lipschitz (hε : 0 < ε) (hn : 0 < n) (hB : 0 < B) (hm : 3 < m) (hm' : m ≤ 12) :
    ∃ L : ℝ, 0 < L ∧ ∀ {f g}, Slice B f → Slice B g →
      ∀ {D : ℝ}, 0 ≤ D → (∀ v, |f v - g v| ≤ D * bracket v ^ (-m)) →
      ∀ v, |jump ε n f v - jump ε n g v| ≤ L * D * bracket v ^ (-m) := by
  obtain ⟨C,hC,hq⟩ := gain_constant hm hm' B
  have hν := frequency_pos hε hn
  have hk := growth_pos hε hn
  have hi := total_nonneg m
  refine ⟨frequency ε n + (ε^2)⁻¹ * (B + B) * C + (total m / n) * growth ε n * B,
    by positivity, ?_⟩
  intro f g hf hg D hD hd v
  have hgj : jump ε n g v ≤ growth ε n * B * bracket v ^ (-m) :=
    (hg.jump_bound hε hn v).trans
      (mul_le_mul_of_nonneg_left (Gain.decay_mono hm' _) (by positivity))
  refine (difference_le hf hg hε hn v).trans ((add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (hd v) hν.le)
      (mul_le_mul_of_nonneg_left (hq hf hg hD hd v) (by positivity)))
    (mul_le_mul (div_le_div_of_nonneg_right (hf.mass_difference hg hm hd) hn.le)
      hgj (hg.jump_nonneg hε hn v) (by positivity))).trans_eq ?_)
  ring

end BoltzmannBlowup.Fluid.Capped
