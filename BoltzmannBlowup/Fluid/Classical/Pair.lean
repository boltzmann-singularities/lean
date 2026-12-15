module

public import BoltzmannBlowup.Fluid.Classical.Integral
public import BoltzmannBlowup.Fluid.Gain.Estimates

/-!
# Incoming and outgoing pairs for the differentiated collisions

Section 5, `eq:control`. Both products in the collision operator have
the same velocity estimates. The energy identity permits uniform decay
of the product, even when one input velocity is small.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

/-- Lower bound on the bracket. -/
theorem one_le_bracket (v : Vel) : 1 ≤ bracket v :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

/-- The bracket dominates the norm. -/
theorem norm_le_bracket (v : Vel) : ‖v‖ ≤ bracket v :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)

/-- Upper bound on the bracket. -/
theorem bracket_le (v : Vel) : bracket v ≤ 1 + ‖v‖ :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg v]⟩

/-- First velocity in the outgoing (true) or incoming (false) pair. -/
def first (d : Bool) (v : Vel) (p : CollisionSpace) : Vel :=
  if d then postV v p.1 p.2.val else v

/-- Second velocity in the same pair. -/
def second (d : Bool) (v : Vel) (p : CollisionSpace) : Vel :=
  if d then postW v p.1 p.2.val else p.1

/-- Product in one of the two integrals. -/
def term (d : Bool) (f : Vel → ℝ) (v : Vel) (p : CollisionSpace) : ℝ :=
  f (first d v p) * f (second d v p)

/-- Integral of the product over incoming partners and scattering directions. -/
def pair (d : Bool) (f : Vel → ℝ) (v : Vel) : ℝ :=
  ∫ p, term d f v p ∂collisionMeasure

/-- Joint continuity of the first velocity. -/
@[fun_prop] theorem continuous_first (d : Bool) :
    Continuous (fun z : Vel × CollisionSpace => first d z.1 z.2) := by
  cases d <;> simp only [first, Bool.false_eq_true, ite_false, ite_true, postV] <;> fun_prop

/-- Joint continuity of the second velocity. -/
@[fun_prop] theorem continuous_second (d : Bool) :
    Continuous (fun z : Vel × CollisionSpace => second d z.1 z.2) := by
  cases d <;> simp only [second, Bool.false_eq_true, ite_false, ite_true, postW] <;> fun_prop

/-- Pointwise continuity of a product. -/
theorem continuous_term {f : Vel → ℝ} (hf : Continuous f) (d : Bool) (v : Vel) :
    Continuous (term d f v) :=
  (hf.comp ((continuous_first d).comp (continuous_const.prodMk continuous_id))).mul
    (hf.comp ((continuous_second d).comp (continuous_const.prodMk continuous_id)))

/-- Identification of the loss with an integral over the incoming pair. -/
theorem loss (f : Vel → ℝ) (v : Vel) : pair false f v = f v * mass f := by
  change (∫ p : CollisionSpace, f v * f p.1 ∂(volume.prod scattering)) = _
  rw [integral_const_mul, integral_fun_fst, probReal_univ, one_smul]
  rfl

/-- The collision operator on the diagonal is a difference of pair integrals. -/
theorem collision (f : Vel → ℝ) (v : Vel) :
    Q f f v = pair true f v - pair false f v := by
  rw [loss]
  change Qplus f f v - (f v * mass f + f v * mass f) / 2 = Qplus f f v - f v * mass f
  ring

/-- Energy of an incoming or outgoing pair. -/
theorem energy (d : Bool) (v : Vel) (p : CollisionSpace) :
    ‖first d v p‖ ^ 2 + ‖second d v p‖ ^ 2 = ‖v‖ ^ 2 + ‖p.1‖ ^ 2 := by
  cases d
  · rfl
  · exact collision_energy _ _ _ (by simpa only [Metric.mem_sphere, dist_zero_right] using p.2.prop)

/-- Each incoming bracket is bounded by the product of the two brackets. -/
theorem pair_bracket (d : Bool) (v : Vel) (p : CollisionSpace) :
    bracket v ≤ bracket (first d v p) * bracket (second d v p) ∧
    bracket p.1 ≤ bracket (first d v p) * bracket (second d v p) := by
  have h := energy d v p
  generalize first d v p = u, second d v p = w at *
  have hp := mul_nonneg (sq_nonneg ‖u‖) (sq_nonneg ‖w‖)
  have hq := mul_nonneg (bracket_pos u).le (bracket_pos w).le
  constructor <;> apply (Real.le_sqrt_of_sq_le _).trans (Real.sqrt_sq hq).le <;>
    rw [mul_pow, bracket_sq, bracket_sq, bracket_sq] <;>
    nlinarith only [h, hp, sq_nonneg ‖v‖, sq_nonneg ‖p.1‖]

/-- A convenient integrable majorant over the collision variables. -/
def tail (p : CollisionSpace) := (bracket p.1 ^ 4)⁻¹

/-- Integrability of the fourth-power velocity tail. -/
theorem tail_integrable : Integrable tail collisionMeasure := by
  have h : Integrable (fun w : Vel => (bracket w ^ 4)⁻¹) := by
    have he (w : Vel) : bracket w ^ (-(4:ℝ)) = (bracket w ^ 4)⁻¹ := by
      rw [Real.rpow_neg (bracket_pos _).le, show (4 : ℝ) = ↑(4:ℕ) by norm_num,
        Real.rpow_natCast]
    simpa only [he] using Gain.integrable_bracket (show 3 < (4:ℝ) by norm_num)
  exact h.comp_fst scattering

/-- Velocity powers on the output and partner can both be paid for by
powers on the two inputs. -/
theorem inverse_product (d : Bool) (v : Vel) (p : CollisionSpace) (k : ℕ) :
    (bracket (first d v p) ^ (k+4))⁻¹ * (bracket (second d v p) ^ (k+4))⁻¹ ≤
      (bracket v ^ k)⁻¹ * tail p := by
  unfold tail
  rw [← mul_inv, ← mul_inv, ← mul_pow, pow_add]
  have hv := bracket_pos v
  have hw := bracket_pos p.1
  rw [← one_div, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul (pow_le_pow_left₀ hv.le (pair_bracket d v p).1 k)
      (pow_le_pow_left₀ hw.le (pair_bracket d v p).2 4)
      (by positivity) (pow_nonneg (hv.le.trans (pair_bracket d v p).1) _)

end BoltzmannBlowup.Fluid.Classical
