module

public import BoltzmannBlowup.Fluid.Uniqueness.Basic
public import BoltzmannBlowup.Fluid.Expansion.Gaussian

/-!
# Sharp order-zero collision difference estimate

Remark after `sec:conclude`. At order zero no redistribution of velocity
powers is needed in the gain. Integrating the outgoing product directly
gives coefficient one for the gain and one for the loss. This gives
the coefficient 2 in the uniqueness estimate.
The main declarations are `rate` and `signed_difference`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open BoltzmannBlowup.Fluid.Moments
open BoltzmannBlowup.Fluid.Energy (afterPair after_preserving preserved_integral)

namespace BoltzmannBlowup.Fluid.Uniqueness

variable {A B D : ℝ} {f g : Vel → ℝ}

/-- The absolute mass of the gain is bounded by the product of the
absolute masses of its inputs. -/
theorem gain_zero (hf : VBound 0 f A) (hg : VBound 0 g B) :
    VBound 0 (Qplus f g) (A * B) := by
  have hm : Measurable (Qplus f g) :=
    (measurable_gain_term (f := fun _ : Vel => f) (g := fun _ : Vel => g)
      (hf.measurable.comp measurable_snd) (hg.measurable.comp measurable_snd)
      measurable_id).stronglyMeasurable.integral_prod_right'.measurable
  let P := fun z : Vel × Vel => |f z.1| * |g z.2|
  have hp : Measurable P := (hf.measurable.comp measurable_fst).norm.mul
    (hg.measurable.comp measurable_snd).norm
  have hi : Integrable P (volume.prod volume) :=
    (hf.int le_rfl).abs.mul_prod (hg.int le_rfl).abs
  have hu := after_preserving.integrable_comp_of_integrable hi
  refine VBound.of_le hm hu.integral_prod_left (ae_of_all _ fun v => ?_) ?_
  · have he (p : CollisionSpace) : ‖QplusTerm f g v p‖ = P (afterPair (v,p)) := by
      rw [Real.norm_eq_abs, QplusTerm, abs_mul]
      rfl
    simpa only [vWeight, Real.rpow_zero, one_mul, he, Real.norm_eq_abs, Qplus, Function.comp_apply] using
      norm_integral_le_integral_norm (μ := collisionMeasure) (QplusTerm f g v)
  · rw [← integral_prod _ hu]
    refine (preserved_integral after_preserving hp).trans_le ?_
    unfold P
    rw [integral_prod_mul (fun v => |f v|) (fun w => |g w|)]
    exact mul_le_mul (hf.mass_abs le_rfl) (hg.mass_abs le_rfl)
      (integral_nonneg fun _ => abs_nonneg _) hf.nonneg

/-- The symmetric signed bilinear collision term in the velocity L¹ norm. -/
theorem collision_zero (hf : VBound 0 f A) (hg : VBound 0 g B) :
    VBound 0 (Q f g) (2 * (A * B)) := by
  have h₁ := gain_zero hf hg
  have h₂ := (hf.scale (-mass g / 2)).add (hg.scale (-mass f / 2))
  have he : Q f g = Qplus f g + ((fun v => -mass g / 2 * f v) +
      (fun v => -mass f / 2 * g v)) := by
    ext v
    simp only [Q, Pi.add_apply]
    ring
  rw [he]
  refine (h₁.add h₂).widen ?_
  rw [abs_div, abs_neg, abs_div, abs_neg, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  linarith only [mul_le_mul_of_nonneg_right (hg.mass_le le_rfl) hf.nonneg,
    mul_le_mul_of_nonneg_right (hf.mass_le le_rfl) hg.nonneg]

/-- Order-zero Lipschitz estimate at fixed time and position. -/
theorem velocity_difference (hf : VBound 0 f A) (hg : VBound 0 g B)
    (hd : VBound 0 (f - g) D) :
    VBound 0 (Q f f - Q g g) (2 * (A + B) * D) := by
  have he := collision_zero hd (hf.add hg)
  have hq (u : Vel → ℝ) (hu : Measurable u) : Measurable (Q u u) :=
    measurable_Q (f := fun _ : Vel => u) (g := fun _ : Vel => u)
      (hu.comp measurable_snd) (hu.comp measurable_snd) measurable_id
  refine VBound.of_le ((hq f hf.measurable).sub (hq g hg.measurable)) he.integrable ?_
    (he.le.trans_eq (by ring))
  filter_upwards [difference_ae (hf.int le_rfl) (hg.int le_rfl)] with v hv
  simp only [vWeight,hv, le_refl]

/-- Order-zero difference after integrating in space. The density bounds
are required only for almost every spatial point. -/
theorem phase_difference {F G : Vel → Vel → ℝ}
    (hm : Measurable (Function.uncurry F)) (hn : Measurable (Function.uncurry G))
    (hf : ∀ᵐ x, VBound 0 (F x) A) (hg : ∀ᵐ x, VBound 0 (G x) B)
    (hd : Bound 0 (F - G) (phaseNorm 0 (F - G))) :
    Bound 0 (collision F F - collision G G) (2 * (A + B) * phaseNorm 0 (F - G)) := by
  refine Bound.of_slices ((measurable_collision hm hm).sub (measurable_collision hn hn))
    (hd.moment_int.const_mul (2 * (A + B))) ?_ ?_
  · filter_upwards [hf,hg,hd.slices] with x hx hy hz
    exact velocity_difference hx hy hz
  · rw [integral_const_mul, ← hd.phase_eq]

variable {ε U : ℝ} {F G : Gas} {a b : ℝ → ℝ}

/-- Nonnegativity identifies the absolute mass bound with the ordinary density
for almost every time and position. -/
theorem Admissible.velocity_bounds (hf : Admissible ε U F) (ha : DensityBound U F a) :
    ∀ᵐ t ∂volume.restrict (Icc 0 U), ∀ᵐ x, VBound 0 (F t x) (a t) := by
  filter_upwards [hf.nonnegative,ha.2,ae_restrict_mem measurableSet_Icc] with t hp hr ht
  filter_upwards [hp,hr,(hf.bound ht).slices] with x hx hx' hi
  have hu : Integrable (F t x) := by
    have hd := (hi.int le_rfl).add (show Integrable (equilibrium x) (volume : Measure Vel) from integrable_M)
    rw [Pi.sub_apply, sub_add_cancel] at hd
    exact hd
  refine VBound.zero (slice_meas (hf.slice ht) x) hu (le_trans ?_ hx')
  exact (integral_congr_ae (hx.mono (fun _ h => abs_of_nonneg h))).le

/-- The coefficient in the phase-space difference estimate, in physical time. -/
def rate (ε : ℝ) (a b : ℝ → ℝ) (t : ℝ) := (ε ^ 2)⁻¹ * (2 * (a t + b t))

/-- The difference of the two signed sources has finite phase mass with
the time-integrable rate of the remark. -/
theorem signed_difference (hf : Admissible ε U F) (hg : Admissible ε U G)
    (ha : DensityBound U F a) (hb : DensityBound U G b) :
    ∀ᵐ t ∂volume.restrict (Icc 0 U), Bound 0 (Mild.signed ε F t - Mild.signed ε G t)
      (rate ε a b t * phaseNorm 0 (F t - G t)) := by
  filter_upwards [hf.velocity_bounds ha,hg.velocity_bounds hb,ae_restrict_mem measurableSet_Icc]
    with t hft hgt ht
  have h := (phase_difference (hf.slice ht) (hg.slice ht) hft hgt
    (hf.difference hg ht ht)).scale ((ε ^ 2)⁻¹)
  have he : Mild.signed ε F t - Mild.signed ε G t =
      (fun x v => (ε ^ 2)⁻¹ * (collision (F t) (F t) - collision (G t) (G t)) x v) := by
    ext x v
    simp only [Mild.signed, Pi.sub_apply, collision, mul_sub]
  rw [he,rate,mul_assoc ((ε ^ 2)⁻¹)]
  rwa [abs_of_nonneg (by positivity : 0 ≤ (ε ^ 2)⁻¹)] at h

end BoltzmannBlowup.Fluid.Uniqueness
