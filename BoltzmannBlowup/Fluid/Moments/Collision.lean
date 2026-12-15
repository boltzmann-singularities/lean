module

public import BoltzmannBlowup.Fluid.Moments.Measurable
public import BoltzmannBlowup.Fluid.Energy.Absorption

/-!
# Collision estimates for velocity moments

The velocity estimate preceding `eq:integrated` in §5 follows from
energy conservation and exchange of the collision directions. We
first pull back a product majorant from the outgoing pair, then
integrate in the partner and the angle.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Moments

open Energy

variable {j A B a b : ℝ} {f g : Vel → ℝ}

/-- A power up to order two is majorised by the two outgoing moment weights. -/
theorem bracket_after (h₀ : 0 ≤ j) (h₂ : j ≤ 2) (p : Vel × CollisionSpace) :
    bracket p.1 ^ j ≤ bracket (afterPair p).1 ^ j + bracket (afterPair p).2 ^ j := by
  have h : bracket p.1 ^ 2 ≤ bracket (afterPair p).1 ^ 2 + bracket (afterPair p).2 ^ 2 := by
    simp only [afterPair, bracket_sq]
    linarith only [collision_energy p.1 p.2.1 p.2.2.val (norm_eq_of_mem_sphere p.2.2),
      sq_nonneg ‖p.2.1‖]
  have he (v : Vel) : (bracket v ^ 2) ^ (j / 2) = bracket v ^ j := by
    rw [← Real.rpow_natCast_mul (bracket_pos v).le]
    norm_num
    ring_nf
  have hn : 0 ≤ j / 2 := by positivity
  rw [← he p.1, ← he (afterPair p).1, ← he (afterPair p).2]
  exact (Real.rpow_le_rpow (sq_nonneg _) h hn).trans
    (Real.rpow_add_le_add_rpow (sq_nonneg _) (sq_nonneg _) hn (by linarith))

/-- Product majorant on the pair of velocities. -/
def pairWeight (j : ℝ) (f g : Vel → ℝ) (z : Vel × Vel) :=
  vWeight j f z.1 * |g z.2| + |f z.1| * vWeight j g z.2

/-- Estimate of the weighted gain integrand by the outgoing product. -/
theorem gain_pair_le (h₀ : 0 ≤ j) (h₂ : j ≤ 2) (f g : Vel → ℝ) (p : Vel × CollisionSpace) :
    bracket p.1 ^ j * |QplusTerm f g p.1 p.2| ≤ pairWeight j f g (afterPair p) := by
  change bracket p.1 ^ j * |f (afterPair p).1 * g (afterPair p).2| ≤ _
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right (bracket_after h₀ h₂ p)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq ?_
  unfold pairWeight vWeight
  ring

/-- Product majorants are measurable. -/
theorem pairWeight_meas (j : ℝ) (hf : Measurable f) (hg : Measurable g) :
    Measurable (pairWeight j f g) := by
  unfold pairWeight vWeight bracket
  fun_prop

namespace VBound

/-- Integrability of the product majorant. -/
theorem pair_int (hf : VBound j f A) (hf₀ : VBound 0 f a)
    (hg : VBound j g B) (hg₀ : VBound 0 g b) :
    Integrable (pairWeight j f g) (volume.prod volume) :=
  (hf.integrable.mul_prod (hg₀.int le_rfl).abs).add
    ((hf₀.int le_rfl).abs.mul_prod hg.integrable)

/-- Integral bound on the pair. -/
theorem pair_le (hf : VBound j f A) (hf₀ : VBound 0 f a)
    (hg : VBound j g B) (hg₀ : VBound 0 g b) :
    (∫ z, pairWeight j f g z ∂volume.prod volume) ≤ A * b + a * B := by
  unfold pairWeight
  rw [integral_add (hf.integrable.mul_prod (hg₀.int le_rfl).abs)
    ((hf₀.int le_rfl).abs.mul_prod hg.integrable),
    integral_prod_mul (vWeight j f) (fun v => |g v|),
    integral_prod_mul (fun v => |f v|) (vWeight j g)]
  exact add_le_add
    (mul_le_mul hf.le (hg₀.mass_abs le_rfl) (integral_nonneg fun _ => abs_nonneg _) hf.nonneg)
    (mul_le_mul (hf₀.mass_abs le_rfl) hg.le (moment_nonneg _ _) hf₀.nonneg)

/-- Velocity moment inequality for the gain. -/
theorem gain (hf : VBound j f A) (hf₀ : VBound 0 f a)
    (hg : VBound j g B) (hg₀ : VBound 0 g b) (h₀ : 0 ≤ j) (h₂ : j ≤ 2) :
    VBound j (Qplus f g) (A * b + a * B) := by
  have hm : Measurable (Qplus f g) :=
    (measurable_gain_term (f := fun _ : Vel => f) (g := fun _ : Vel => g)
      (hf.measurable.comp measurable_snd) (hg.measurable.comp measurable_snd)
      measurable_id).stronglyMeasurable.integral_prod_right'.measurable
  have hi := after_preserving.integrable_comp_of_integrable (hf.pair_int hf₀ hg hg₀)
  refine of_le hm hi.integral_prod_left ?_ ?_
  · filter_upwards [hi.prod_right_ae] with v hv
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm
      (μ := collisionMeasure) (QplusTerm f g v)) (weight_pos j v).le).trans ?_
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun p =>
      mul_nonneg (weight_pos _ _).le (norm_nonneg _)) hv
        (ae_of_all _ fun p => gain_pair_le h₀ h₂ f g (v,p))
  · rw [← integral_prod _ hi]
    exact (preserved_integral after_preserving (pairWeight_meas _ hf.measurable hg.measurable)).trans_le
      (hf.pair_le hf₀ hg hg₀)

/-- Velocity moment inequality for the symmetric signed operator. -/
theorem collide (hf : VBound j f A) (hf₀ : VBound 0 f a)
    (hg : VBound j g B) (hg₀ : VBound 0 g b) (h₀ : 0 ≤ j) (h₂ : j ≤ 2) :
    VBound j (Q f g) (2 * (A * b + a * B)) := by
  have h₁ := hf.gain hf₀ hg hg₀ h₀ h₂
  have h₂' := (hf.scale (-mass g / 2)).add (hg.scale (-mass f / 2))
  have he : Q f g = Qplus f g + ((fun v => -mass g / 2 * f v) + (fun v => -mass f / 2 * g v)) := by
    funext v
    simp only [Q, Pi.add_apply]
    ring
  rw [he]
  refine (h₁.add h₂').widen ?_
  rw [abs_div, abs_neg, abs_div, abs_neg, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  have h₃ := mul_le_mul_of_nonneg_right (hg₀.mass_le le_rfl) hf.nonneg
  have h₄ := mul_le_mul_of_nonneg_right (hf₀.mass_le le_rfl) hg.nonneg
  linarith only [h₃, h₄, h₁.nonneg]

end VBound

end BoltzmannBlowup.Fluid.Moments
