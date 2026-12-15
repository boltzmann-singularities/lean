module

public import BoltzmannBlowup.Fluid.Perturb.Weight

/-!
# Finite differences in the gain operator

For `eq:control` the post-collision velocities see potentially very
different packet widths. We use positivity to estimate a one-sided
increment at each velocity with the weight at just one position.
This avoids products of narrow weights centred at different points.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid.Perturb

open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

variable {ε T t B a C : ℝ} {x y v : Vel} {f g : Vel → ℝ}

/-- A nonnegative measurable velocity slice with its pointwise envelope. -/
structure Slice (ε T t B : ℝ) (x : Vel) (f : Vel → ℝ) : Prop where
  /-- Measurability in velocity. -/
  measurable : Measurable f
  /-- Positivity in the weak sense. -/
  nonneg : ∀ v, 0 ≤ f v
  /-- Bound by the transported envelope. -/
  le : ∀ v, f v ≤ B * envelope ε T t x v

/-- Absolute form of the slice bound. -/
theorem Slice.bound (h : Slice ε T t B x f) (v : Vel) : |f v| ≤ B * envelope ε T t x v := by
  rw [abs_of_nonneg (h.nonneg _)]
  exact h.le _

/-- An increment estimate at two positions with the sum of their derivative weights.
The factor a includes the size of the displacement. -/
structure Increment (ε T t B a : ℝ) (x y : Vel) (f g : Vel → ℝ) : Prop where
  /-- Nonnegative envelope bound. -/
  nonneg : 0 ≤ B
  /-- For wide displacements the zeroth-order estimate suffices. -/
  floor : B * ‖y-x‖ ≤ a
  /-- Slice at x. -/
  left : Slice ε T t B x f
  /-- Slice at y. -/
  right : Slice ε T t B y g
  /-- Bound for this displacement. -/
  diff : ∀ v, |f v - g v| ≤ a * (weight ε T t x v + weight ε T t y v)

/-- Reverse the roles of the two positions. -/
theorem Increment.symm (h : Increment ε T t B a x y f g) : Increment ε T t B a y x g f where
  nonneg := h.nonneg
  floor := by rw [norm_sub_rev]; exact h.floor
  left := h.right
  right := h.left
  diff v := by rw [abs_sub_comm, add_comm (weight _ _ _ y _)]; exact h.diff _

/-- The size factor is nonnegative. -/
theorem Increment.factor (h : Increment ε T t B a x y f g) : 0 ≤ a :=
  (mul_nonneg h.nonneg (norm_nonneg _)).trans h.floor

/-- A one-sided increment requires just the weight at x. -/
theorem Increment.one_sided (h : Increment ε T t B a x y f g) (v : Vel) :
    f v - g v ≤ 257 * a * weight ε T t x v := by
  have ha := h.factor
  have hw := (weight_pos ε T t x v).le
  rcases le_total (bracket v ^ transportB * ‖y-x‖) 1 with hs|hs
  · have H := (le_abs_self _).trans (h.diff v)
    linarith only [H, mul_le_mul_of_nonneg_left (weight_shift (ε := ε) (T := T) (t := t) hs) ha]
  · refine (sub_le_self _ (h.right.nonneg _)).trans ((h.left.le _).trans ?_)
    refine (mul_le_mul_of_nonneg_left (envelope_le_displacement hs) h.nonneg).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.floor.trans (le_mul_of_one_le_left ha (by norm_num))) hw

private theorem product_upper {a b c d A B : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (h₁ : a - c ≤ A) (h₂ : b - d ≤ B) :
    a*b - c*d ≤ A*b + a*B := by
  rcases le_total a c with h|h
  · nlinarith only [mul_le_mul_of_nonneg_right h hd, mul_le_mul_of_nonneg_left h₂ ha, mul_nonneg hA hb]
  · nlinarith only [mul_le_mul_of_nonneg_right h₁ hb, mul_le_mul_of_nonneg_left h₂ hc,
      mul_le_mul_of_nonneg_right h hB]

private theorem product_estimate (h : Increment ε T t B a x y f g) (u v : Vel) :
    f u * f v - g u * g v ≤ (257*a*B) * (weight ε T t x u * envelope ε T t x v) +
      (257*a*B) * (envelope ε T t x u * weight ε T t x v) := by
  have ha := h.factor
  have hu := weight_pos ε T t x u
  have hv := weight_pos ε T t x v
  have h₁ := product_upper (h.left.nonneg _) (h.left.nonneg _) (h.right.nonneg _)
    (h.right.nonneg _) (by positivity) (by positivity) (h.one_sided u) (h.one_sided v)
  exact h₁.trans ((add_le_add
    (mul_le_mul_of_nonneg_left (h.left.le v) (by positivity))
    (mul_le_mul_of_nonneg_right (h.left.le u) (by positivity))).trans_eq (by ring))

/-- A velocity integral of the slice is finite, including its mass bound. -/
theorem Slice.mass_bound (h : Slice ε T t B x f) (hB : 0 ≤ B)
    (hm : IntegralBound volume (envelope ε T t x) C) :
    Integrable f ∧ |mass f| ≤ B*C :=
  ⟨(hm.dom hB h.bound).integrable h.measurable, (hm.dom hB h.bound).abs_le⟩

/-- A bound on the mass increment. -/
theorem Increment.mass_bound (h : Increment ε T t B a x y f g)
    (hx : IntegralBound volume (weight ε T t x) C)
    (hy : IntegralBound volume (weight ε T t y) C) :
    |mass f - mass g| ≤ a * (C+C) := by
  have hi (z : Vel) (k : Vel → ℝ) (hk : Slice ε T t B z k)
      (hz : IntegralBound volume (weight ε T t z) C) : Integrable k :=
    (hz.dom h.nonneg (fun v => (hk.bound v).trans
      (mul_le_mul_of_nonneg_left (envelope_le_weight _ _ _ _ _) h.nonneg))).integrable hk.measurable
  unfold mass
  rw [← integral_sub (hi x f h.left hx) (hi y g h.right hy)]
  exact ((hx.add hy (weight_measurable _ _ _ _)).dom h.factor h.diff).abs_le

/-- Finiteness of the gain on a slice. -/
theorem Slice.gain_integrable (h : Slice ε T t B x f) (hB : 0 ≤ B)
    (hx : Gain.Bound (weight ε T t x) (envelope ε T t x) v C) :
    Integrable (QplusTerm f f v) collisionMeasure :=
  (hx.dom hB hB (fun z => (h.bound z).trans
    (mul_le_mul_of_nonneg_left (envelope_le_weight _ _ _ _ _) hB)) h.bound).integrable
    h.measurable h.measurable

private theorem gain_upper (h : Increment ε T t B a x y f g)
    (hx : Gain.Bound (weight ε T t x) (envelope ε T t x) v C)
    (hy : Gain.Bound (weight ε T t y) (envelope ε T t y) v C) :
    Qplus f f v - Qplus g g v ≤ 257*a*B*C + 257*a*B*C := by
  have hd := weight_measurable ε T t x
  have he := measurable_envelope ε T t x
  have hx' := hx.swap hd he
  have ha := h.factor
  have hB := h.nonneg
  have hc : 0 ≤ 257*a*B := by positivity
  have hi := (hx.integrable hd he).const_mul (257*a*B)
  have hi' := (hx'.integrable he hd).const_mul (257*a*B)
  unfold Qplus
  rw [← integral_sub (h.left.gain_integrable hB hx) (h.right.gain_integrable hB hy)]
  refine (integral_mono
    ((h.left.gain_integrable hB hx).sub (h.right.gain_integrable hB hy)) (hi.add hi')
    (fun p => product_estimate h (postV v p.1 p.2.val) (postW v p.1 p.2.val))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi hi', integral_const_mul, integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans hx.abs_le) hc)
    (mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans hx'.abs_le) hc)

/-- The gain increment has a pure polynomial tail, even for the full mixed solution weight. -/
theorem Increment.gain_bound (h : Increment ε T t B a x y f g)
    (hx : Gain.Bound (weight ε T t x) (envelope ε T t x) v C)
    (hy : Gain.Bound (weight ε T t y) (envelope ε T t y) v C) :
    |Qplus f f v - Qplus g g v| ≤ 514*a*B*C := by
  rw [abs_sub_le_iff]
  exact ⟨(gain_upper h hx hy).trans_eq (by ring), (gain_upper h.symm hy hx).trans_eq (by ring)⟩

/-- The loss term keeps the narrow part of the derivative bound. -/
theorem Increment.loss_bound (h : Increment ε T t B a x y f g)
    (hx : IntegralBound volume (weight ε T t x) C)
    (hy : IntegralBound volume (weight ε T t y) C) (v : Vel) :
    |f v * mass f - g v * mass g| ≤
      3 * a * B * C * (weight ε T t x v + weight ε T t y v) := by
  have ha := h.factor
  have hB := h.nonneg
  have hc := hx.nonneg
  have hv := weight_pos ε T t x v
  have hw := weight_pos ε T t y v
  have hm := (h.left.mass_bound hB (hx.mono (fun z => by
    rw [abs_of_pos (Gain.envelope_pos _ _ _ _ _)]
    exact envelope_le_weight _ _ _ _ _))).2
  have hg := (h.right.bound v).trans (mul_le_mul_of_nonneg_left
    (envelope_le_weight _ _ _ _ _) hB)
  rw [show f v * mass f - g v * mass g =
    (f v - g v) * mass f + g v * (mass f - mass g) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul (h.diff v) hm (abs_nonneg _) (by positivity))
    (mul_le_mul hg (h.mass_bound hx hy) (abs_nonneg _) (by positivity))).trans ?_
  linarith only [show 0 ≤ a*B*C*weight ε T t x v by positivity]

end BoltzmannBlowup.Fluid.Perturb
