module

public import BoltzmannBlowup.Mild.Attenuation
public import BoltzmannBlowup.Characteristics.GainEstimate
public import BoltzmannBlowup.Characteristics.InstantGain
public import BoltzmannBlowup.Mild.WeightedIteration
public import BoltzmannBlowup.Singularity.Envelope
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Pointwise and integral bounds on the positive ball

For the construction in §2.3, `eq:map` (2.5), the transported weight controls the
free term and all iterates. The collision integrals are genuine Bochner integrals
at every point away from the focusing time. At that time we still have the
instantaneous gain bound. The two time integrals are finite on every line
on each interval `[0,T]`.

Main declarations `GasBall.loss_line_integrable_on`, `GasBall.gain_line_integrable_on` and
`GasBall.loss_product_integrable_on`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannBlowup

/-- Strict positivity of the transported weight in (2.2). -/
theorem envelope_pos (k : Kernel) (t : ℝ) (x v : Vel) : 0 < envelope k t x v :=
  mul_pos (profile_pos k v) (Real.exp_pos _)

/-- The Gaussian can be discarded in the upper bound. -/
theorem envelope_le_profile (k : Kernel) (t : ℝ) (x v : Vel) :
    envelope k t x v ≤ profile k v :=
  mul_le_of_le_one_right (profile_pos k v).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))

/-- The logarithm and the algebraic weight in (1.2) are at least one. -/
theorem profile_le_one (k : Kernel) (v : Vel) : profile k v ≤ 1 := by
  have hb : 1 ≤ bracket v := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  refine (profile_le_cubic k v).trans ?_
  simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ hb : (1 : ℝ) ≤ bracket v ^ 3)

/-- The weighted supremum dominates the ordinary supremum. -/
theorem envelope_le_one (k : Kernel) (t : ℝ) (x v : Vel) : envelope k t x v ≤ 1 :=
  (envelope_le_profile k t x v).trans (profile_le_one k v)

/-- The free density costs at most the amplitude in the weighted norm. -/
theorem free_le_envelope (k : Kernel) {d : ℝ} (hd : 0 ≤ d) (t : ℝ) (x v : Vel) :
    free k d t x v ≤ d * envelope k t x v := by
  have h : x - t • v + v = focusY t x v := by unfold focusY; module
  rw [free, datum, h, envelope, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (le_mul_of_one_le_left (sq_nonneg _)
      (le_add_of_nonneg_right (sq_nonneg _))))) (mul_nonneg hd (profile_pos k v).le)

/-- The speed factor can be absorbed into the velocity tail while retaining
the whole constant-kernel profile. -/
theorem speed_profile_shift (k : Kernel) (v w : Vel) :
    ‖v - w‖ ^ k.γ * profile k w ≤ (1 + ‖v‖) * profile .constant w := by
  have hb : 1 ≤ bracket w := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hp := zero_lt_one.trans_le hb
  have hw : ‖w‖ ≤ bracket w := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  have h : ‖v - w‖ ≤ (1 + ‖v‖) * bracket w := by
    linarith only [norm_sub_le v w, hw, le_mul_of_one_le_right (norm_nonneg v) hb]
  have hv : (1 + ‖v‖) ^ k.γ ≤ 1 + ‖v‖ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (norm_nonneg v) : 1 ≤ 1 + ‖v‖) k.le_one
  have he : bracket w ^ k.γ * profile k w = profile .constant w := by
    have hn := (Real.rpow_pos_of_pos hp k.γ).ne'
    simp only [profile, degree, Kernel.constant, add_zero, Real.rpow_add hp]
    rw [mul_right_comm _ (bracket w ^ k.γ), mul_one_div, div_mul_eq_div_div_swap,
      div_self hn]
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) h k.nonneg)
    (profile_pos k w).le).trans ?_
  rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 1 + ‖v‖) hp.le, mul_assoc, he]
  exact mul_le_mul_of_nonneg_right hv (profile_pos _ w).le

/-- The partner Gaussian is integrable in velocity except at the focus. -/
theorem focus_gaussian_integrable {t : ℝ} (ht : t ≠ 1) (x : Vel) :
    Integrable (fun w : Vel => Real.exp (-‖focusY t x w‖ ^ 2)) := by
  let G := fun x : Vel => Real.exp (-‖x‖ ^ 2)
  have hi : Integrable G := by
    simpa only [G, sub_zero, one_smul] using
      integrable_focusing_gaussian (by norm_num : (0 : ℝ) < 1)
  have h := (integrable_comp_smul_iff volume (fun z => G (z + x))
    (sub_ne_zero.mpr ht.symm)).mpr (hi.comp_add_right x)
  simpa only [G, focusY, add_comm x] using h

variable {k : Kernel} {R : ℝ} {f : Gas}

/-- Every gas in the positive ball is nonnegative everywhere. -/
theorem GasBall.nonneg (hf : GasBall k R f) (t : ℝ) (x v : Vel) : 0 ≤ f t x v :=
  (hf.2 t x v).1

/-- Pointwise upper bound on a gas in the ball. -/
theorem GasBall.le (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    f t x v ≤ R * envelope k t x v :=
  (hf.2 t x v).2

/-- Absolute value version of the weighted upper bound. -/
theorem GasBall.abs_le (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    |f t x v| ≤ R * envelope k t x v := by
  rw [abs_of_nonneg (hf.nonneg t x v)]
  exact hf.le t x v

/-- Upper bound in the time-restricted form of the line estimates. -/
theorem GasBall.bound_on (T : ℝ) (hf : GasBall k R f) :
    ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |f s y w| ≤ R * envelope k s y w :=
  fun s _ => hf.abs_le s

/-- Specialisation of `GasBall.bound_on` to `[0,2]`. -/
theorem GasBall.bound (hf : GasBall k R f) :
    ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |f s y w| ≤ R * envelope k s y w :=
  GasBall.bound_on 2 hf

/-- A ball containing a gas must have nonnegative radius. -/
theorem GasBall.radius_nonneg (hf : GasBall k R f) : 0 ≤ R :=
  nonneg_of_mul_nonneg_left ((hf.nonneg 0 0 0).trans (hf.le 0 0 0)) (envelope_pos k 0 0 0)

/-- Pointwise bound independent of time, position and velocity. -/
theorem GasBall.le_radius (hf : GasBall k R f) (t : ℝ) (x v : Vel) : f t x v ≤ R :=
  (hf.le t x v).trans (mul_le_of_le_one_right hf.radius_nonneg (envelope_le_one k t x v))

/-- The frequency is a measurable scalar field. -/
theorem GasBall.loss_measurable (hf : GasBall k R f) : BorelGas (loss k f) :=
  BoltzmannBlowup.loss_measurable k hf.1

/-- Joint measurability of the gain on the positive ball. -/
theorem GasBall.gain_measurable (hf : GasBall k R f) : BorelGas (gain k f f) :=
  BoltzmannBlowup.gain_measurable k hf.1 hf.1

/-- Nonnegativity of the loss frequency, with the usual integral convention at t = 1. -/
theorem GasBall.loss_nonneg (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    0 ≤ loss k f t x v :=
  integral_nonneg fun w => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf.nonneg t x w)

/-- Nonnegativity of the gain on every velocity slice. -/
theorem GasBall.gain_nonneg (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    0 ≤ gain k f f t x v :=
  BoltzmannBlowup.gain_nonneg k v (hf.nonneg t x) (hf.nonneg t x)

/-- Velocity integrability of the loss at all points before and after focusing. -/
theorem GasBall.loss_integrable (hf : GasBall k R f) {t : ℝ} (ht : t ≠ 1) (x v : Vel) :
    Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * f t x w) := by
  have hmap : Measurable (fun w : Vel => (t,x,w)) := by fun_prop
  have hm : Measurable (fun w : Vel => ‖v - w‖ ^ k.γ * f t x w) :=
    Measurable.mul (show Measurable (fun w : Vel => ‖v - w‖ ^ k.γ) by fun_prop)
      ((show Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) from hf.1).comp hmap)
  refine ((focus_gaussian_integrable ht x).const_mul (R * (1 + ‖v‖))).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  have hn := Real.rpow_nonneg (norm_nonneg (v - w)) k.γ
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn (hf.nonneg t x w))]
  have hs := (speed_profile_shift k v w).trans
    (mul_le_of_le_one_right (by positivity) (profile_le_one _ _))
  refine (mul_le_mul_of_nonneg_left (hf.le t x w) hn).trans ?_
  rw [envelope, mul_left_comm, ← mul_assoc (‖v - w‖ ^ k.γ), mul_assoc R (1 + ‖v‖)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le)
    hf.radius_nonneg

/-- The gain integrates absolutely in both collision variables, including t = 1. -/
theorem GasBall.gain_integrable (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    Integrable (gainTerm k (f t x) (f t x) v) collisionMeasure := by
  have hmap : Measurable (fun z : CollisionSpace => ((t,x,v),z)) := by fun_prop
  have hm := (gainTerm_measurable k hf.1 hf.1).comp hmap
  exact ((envelope_gain_instant k t x v).1.const_mul (R * R)).mono'
    hm.aestronglyMeasurable (Eventually.of_forall
      (gainTerm_bound k (f := f) (g := f) (hf.abs_le t x) (hf.abs_le t x) v))

/-- Instantaneous gain bound, uniform for bounded incoming velocities. -/
theorem GasBall.gain_bound (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    gain k f f t x v ≤ R * R * (12 * bracket v * ∫ w : Vel, 1 / bracket w ^ 4) := by
  obtain ⟨hi,hb⟩ := envelope_gain_instant k t x v
  have h := norm_integral_le_of_norm_le (hi.const_mul (R * R)) (Eventually.of_forall
    (gainTerm_bound k (f := f) (g := f) (hf.abs_le t x) (hf.abs_le t x) v))
  rw [Real.norm_eq_abs, integral_const_mul] at h
  exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left hb (mul_self_nonneg _)))

/-- Integrability of the frequency on each full characteristic. -/
theorem GasBall.loss_line_integrable_on (T : ℝ) (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    IntegrableOn (fun s => loss k f s (flight t s x v) v) (Icc 0 T) :=
  weighted_loss_integrable_on T k hf.1 (hf.bound_on T) t x v

/-- Specialisation of `GasBall.loss_line_integrable_on` to `[0,2]`. -/
theorem GasBall.loss_line_integrable (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    IntegrableOn (fun s => loss k f s (flight t s x v) v) (Icc 0 2) :=
  GasBall.loss_line_integrable_on 2 hf t x v

/-- Integrability of the gain on each full characteristic. -/
theorem GasBall.gain_line_integrable_on (T : ℝ) (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    IntegrableOn (fun s => gain k f f s (flight t s x v) v) (Icc 0 T) :=
  weighted_gain_integrable_on T k hf.1 hf.1 (hf.bound_on T) (hf.bound_on T) t x v

/-- Specialisation of `GasBall.gain_line_integrable_on` to `[0,2]`. -/
theorem GasBall.gain_line_integrable (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    IntegrableOn (fun s => gain k f f s (flight t s x v) v) (Icc 0 2) :=
  GasBall.gain_line_integrable_on 2 hf t x v

/-- Integrability of the full loss term on each characteristic. -/
theorem GasBall.loss_product_integrable_on (T : ℝ) (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    IntegrableOn (fun s => f s (flight t s x v) v * loss k f s (flight t s x v) v)
      (Icc 0 T) := by
  have hm : Measurable (fun s : ℝ => (s,flight t s x v,v)) := by unfold flight; fun_prop
  have hp := ((show Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) from hf.1).comp hm).mul
    ((BoltzmannBlowup.loss_measurable k hf.1).comp hm)
  refine ((hf.loss_line_integrable_on T t x v).integrable.const_mul R).mono'
    hp.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf.nonneg _ _ _) (hf.loss_nonneg _ _ _))]
  exact mul_le_mul_of_nonneg_right (hf.le_radius _ _ _) (hf.loss_nonneg _ _ _)

/-- Specialisation of `GasBall.loss_product_integrable_on` to `[0,2]`. -/
theorem GasBall.loss_product_integrable (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    IntegrableOn (fun s => f s (flight t s x v) v * loss k f s (flight t s x v) v)
      (Icc 0 2) :=
  GasBall.loss_product_integrable_on 2 hf t x v

end BoltzmannBlowup
