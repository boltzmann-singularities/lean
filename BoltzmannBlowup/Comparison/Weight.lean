module

public import BoltzmannBlowup.Comparison.Data
public import BoltzmannBlowup.Mild.Bounds

/-!
# The weighted collision bound in §2.4

Theorem 1 (`theo:main`) compares the constructed gas with arbitrary
conservative mild competitors. The velocity cubic bound on the first
factor and a translated Gaussian estimate place only the mass and
energy weight on the second. The main result is `weighted_loss`, with
a constant uniform on the entire compact slab before the focus.
The estimate `uniform_velocity_moment` gives the exact moment of order 2 + γ.
Theorem `speed_le_product` separates the velocity factors as in §2.4.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannBlowup.Comparison

/-- The energy and mass weight in initial or current phase coordinates. -/
def weighted (f : Gas) (t : ℝ) (z : Vel × Vel) : ℝ :=
  bracket z.2 ^ 2 * f t z.1 z.2

/-- The phase integral of the weighted gas. -/
def total (f : Gas) (t : ℝ) : ℝ :=
  ∫ z : Vel × Vel, weighted f t z ∂volume.prod volume

/-- The loss term with two, possibly different, inputs. -/
def sink (k : Kernel) (f h : Gas) (t : ℝ) (x v : Vel) : ℝ :=
  f t x v * loss k h t x v

/-- The constant in the weighted loss bound, with the Gaussian taken
at the upper end of the slab. -/
def coefficient (R T : ℝ) : ℝ :=
  2 * R * ∫ w : Vel, Real.exp (-(‖(1 - T) • w‖ ^ 2))

variable {k : Kernel} {f g h : Gas} {R t T : ℝ}

/-- The kinetic weight is strictly positive. -/
theorem weight_pos (v : Vel) : 0 < bracket v ^ 2 := by
  rw [bracket_sq]
  positivity

/-- The weight preserves nonnegativity. -/
theorem weighted_nonneg (hn : ∀ x v, 0 ≤ f t x v) (z : Vel × Vel) :
    0 ≤ weighted f t z :=
  mul_nonneg (sq_nonneg _) (hn _ _)

/-- The weighted gas is jointly measurable. -/
theorem weighted_measurable (hf : BorelGas f) :
    Measurable (fun z : ℝ × Vel × Vel => weighted f z.1 z.2) := by
  refine Measurable.mul ?_ hf
  unfold bracket
  fun_prop

/-- Measurability of a weighted time slice. -/
theorem weighted_slice (hf : BorelGas f) (t : ℝ) : Measurable (weighted f t) := by
  have h := (weighted_measurable hf).comp (show Measurable (fun z : Vel × Vel => (t,z)) by fun_prop)
  simpa only [Function.comp_def] using h

/-- Measurability of phase integrals in the time parameter. -/
theorem total_measurable (hf : BorelGas f) : Measurable (total f) :=
  ((weighted_measurable hf).stronglyMeasurable.integral_prod_right'
    (ν := volume.prod volume)).measurable

/-- Joint measurability of the loss term. -/
theorem sink_measurable (k : Kernel) (hf : BorelGas f) (hh : BorelGas h) :
    BorelGas (sink k f h) :=
  Measurable.mul hf (loss_measurable k hh)

/-- Nonnegativity of the loss term. -/
theorem sink_nonneg (k : Kernel) (hf : ∀ x v, 0 ≤ f t x v)
    (hh : ∀ x v, 0 ≤ h t x v) (x v : Vel) : 0 ≤ sink k f h t x v :=
  mul_nonneg (hf x v) (integral_nonneg fun w =>
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hh x w))

/-- Nonnegativity of the slab constant. -/
theorem coefficient_nonneg (hR : 0 ≤ R) (T : ℝ) : 0 ≤ coefficient R T :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => (Real.exp_pos _).le)

/-- The product bound in §2.4 separates the two velocity weights with
the same exponent as the kernel, including at the constant kernel. -/
theorem speed_le_product (k : Kernel) (v w : Vel) :
    ‖v - w‖ ^ k.γ ≤ 2 * bracket v ^ k.γ * bracket w ^ k.γ := by
  have hv : 1 ≤ bracket v := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hw : 1 ≤ bracket w := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hv' : ‖v‖ ≤ bracket v := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  have hw' : ‖w‖ ≤ bracket w := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  have h : ‖v - w‖ ≤ 2 * (bracket v * bracket w) := by
    refine (norm_sub_le v w).trans ((add_le_add hv' hw').trans ?_)
    rw [two_mul]
    exact add_le_add (le_mul_of_one_le_right (zero_le_one.trans hv) hw)
      (le_mul_of_one_le_left (zero_le_one.trans hw) hv)
  have hV := zero_le_one.trans hv
  have hU := zero_le_one.trans hw
  refine (Real.rpow_le_rpow (norm_nonneg _) h k.nonneg).trans ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hV hU),
    Real.mul_rpow hV hU, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.rpow_nonneg hV _)
    (Real.rpow_nonneg hU _))
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    k.le_one).trans_eq (Real.rpow_one 2)

private theorem speed_bound (k : Kernel) (v w : Vel) :
    ‖v - w‖ ^ k.γ ≤ 2 * bracket v * bracket w ^ 2 := by
  have hv : 1 ≤ bracket v := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hw : 1 ≤ bracket w := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have h₁ := (Real.rpow_le_rpow_of_exponent_le hv k.le_one).trans_eq (Real.rpow_one _)
  have h₂ := (Real.rpow_le_rpow_of_exponent_le hw k.le_one).trans_eq (Real.rpow_one _)
  exact (speed_le_product k v w).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0 : ℝ) ≤ 2))
    (h₂.trans (by nlinarith only [hw]))
    (Real.rpow_nonneg (zero_le_one.trans hw) _) (mul_nonneg (by norm_num) (zero_le_one.trans hv)))

private theorem loss_bound (k : Kernel) (x v : Vel) (hn : ∀ w, 0 ≤ h t x w)
    (hi : Integrable (fun w : Vel => weighted h t (x,w))) :
    loss k h t x v ≤ (2 * bracket v) * ∫ w : Vel, weighted h t (x,w) := by
  rw [← integral_const_mul]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.const_mul (2 * bracket v)) ?_
  refine Eventually.of_forall fun w => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
    (Real.rpow_nonneg (norm_nonneg _) _) (hn w))]
  unfold weighted
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (speed_bound k v w) (hn w)

/-- The first factor in §2.4 supplies the third velocity moment through
the upper envelope, uniformly in the position. -/
theorem weighted_density_bound (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    bracket v ^ 3 * f t x v ≤ R * Real.exp (-(‖focusY t x v‖ ^ 2)) := by
  have hv : 0 < bracket v := by unfold bracket; positivity
  have hp : bracket v ^ 3 * profile k v ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (pow_pos hv 3)).mp (profile_le_cubic k v)
  refine (mul_le_mul_of_nonneg_left (hf.le t x v) (pow_nonneg hv.le 3)).trans ?_
  rw [envelope, mul_left_comm, ← mul_assoc (bracket v ^ 3)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (Real.exp_pos _).le hp) hf.radius_nonneg

private theorem gaussian_translate (ht : t ≤ T) (hT : T < 1) (x v : Vel) :
    Real.exp (-(‖focusY t x v‖ ^ 2)) ≤
      Real.exp (-(‖(1 - T) • (v + (1 - t)⁻¹ • x)‖ ^ 2)) := by
  have ha : 0 < 1 - t := sub_pos.mpr (ht.trans_lt hT)
  have he : focusY t x v = (1 - t) • (v + (1 - t)⁻¹ • x) := by
    rw [smul_add, smul_inv_smul₀ ha.ne', focusY, add_comm]
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  rw [he, norm_smul, norm_smul (1 - t), Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos ha, abs_of_pos (sub_pos.mpr hT)]
  exact pow_le_pow_left₀ (mul_nonneg (sub_pos.mpr hT).le (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (sub_le_sub_left ht 1) (norm_nonneg _)) _

private theorem slice_bound (hf : GasBall k R f) (hb : BorelGas h)
    (hn : ∀ x v, 0 ≤ h t x v) (ht : t ≤ T) (hT : T < 1)
    (x : Vel) (hi : Integrable (fun w : Vel => weighted h t (x,w))) :
    Integrable (fun v : Vel => weighted (sink k f h) t (x,v)) ∧
    (∫ v : Vel, weighted (sink k f h) t (x,v)) ≤
      coefficient R T * ∫ w : Vel, weighted h t (x,w) := by
  let N := ∫ w : Vel, weighted h t (x,w)
  let G := fun w : Vel => Real.exp (-(‖(1 - T) • w‖ ^ 2))
  let a := (1 - t)⁻¹ • x
  have hN : 0 ≤ N := integral_nonneg fun w => weighted_nonneg hn (x,w)
  have hG : Integrable G := integrable_focusing_gaussian hT
  have hmaj := (hG.comp_add_right a).const_mul (2 * R * N)
  have hm : Measurable (fun v : Vel => weighted (sink k f h) t (x,v)) :=
    (weighted_slice (sink_measurable k hf.1 hb) t).comp
      (show Measurable (fun v : Vel => (x,v)) by fun_prop)
  have hle (v : Vel) :
      weighted (sink k f h) t (x,v) ≤ 2 * R * N * G (v + a) := by
    change bracket v ^ 2 * (f t x v * loss k h t x v) ≤ _
    calc
      _ ≤ bracket v ^ 2 * (f t x v * (2 * bracket v * N)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (loss_bound k x v (hn x) hi) (hf.nonneg _ _ _)) (sq_nonneg _)
      _ = 2 * N * (bracket v ^ 3 * f t x v) := by ring
      _ ≤ 2 * N * (R * G (v+a)) :=
        mul_le_mul_of_nonneg_left ((weighted_density_bound hf t x v).trans
          (mul_le_mul_of_nonneg_left (gaussian_translate ht hT x v) hf.radius_nonneg))
          (by positivity)
      _ = _ := by ring
  have hI := hmaj.mono' hm.aestronglyMeasurable (Eventually.of_forall fun v => by
    rw [Real.norm_eq_abs, abs_of_nonneg
      (weighted_nonneg (sink_nonneg k (hf.nonneg t) hn) (x,v))]
    exact hle v)
  refine ⟨hI, (integral_mono hI hmaj hle).trans_eq ?_⟩
  rw [integral_const_mul, integral_add_right_eq_self]
  exact mul_right_comm _ _ _

/-- The bound for an arbitrary nonnegative second gas with finite
weighted mass. No third moment of the competitor is required. -/
theorem weighted_loss (hf : GasBall k R f) (hb : BorelGas h)
    (hn : ∀ x v, 0 ≤ h t x v)
    (hi : Integrable (weighted h t) (volume.prod volume)) (ht : t ≤ T) (hT : T < 1) :
    Integrable (weighted (sink k f h) t) (volume.prod volume) ∧
      total (sink k f h) t ≤ coefficient R T * total h t := by
  have hm := weighted_slice (sink_measurable k hf.1 hb) t
  have hs := hi.prod_right_ae.mono fun x hx => slice_bound hf hb hn ht hT x hx
  have hmaj := hi.integral_prod_left.const_mul (coefficient R T)
  have hI : Integrable (weighted (sink k f h) t) (volume.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨hs.mono fun _ hx => hx.1, hmaj.mono' hm.aestronglyMeasurable.norm.integral_prod_right' ?_⟩
    filter_upwards [hs] with x hx
    have he (w : Vel) : ‖weighted (sink k f h) t (x,w)‖ = weighted (sink k f h) t (x,w) :=
      (Real.norm_eq_abs _).trans (abs_of_nonneg
        (weighted_nonneg (sink_nonneg k (hf.nonneg t) hn) (x,w)))
    have hn' : 0 ≤ ∫ w : Vel, weighted (sink k f h) t (x,w) :=
      integral_nonneg fun w => weighted_nonneg (sink_nonneg k (hf.nonneg t) hn) (x,w)
    simp only [he, Real.norm_eq_abs, abs_of_nonneg hn']
    exact hx.2
  refine ⟨hI, ?_⟩
  unfold total
  rw [integral_prod _ hI, integral_prod _ hi, ← integral_const_mul]
  exact integral_mono_ae hI.integral_prod_left hmaj (hs.mono fun _ hx => hx.2)

/-- The uniform velocity moment used in §2.4 of Theorem 1, with an explicit
bound independent of the position and the time up to `T < 1`. -/
theorem uniform_velocity_moment (hf : GasBall k R f) (ht : t ≤ T) (hT : T < 1) (x : Vel) :
    Integrable (fun v : Vel => bracket v ^ (2 + k.γ) * f t x v) ∧
      (∫ v : Vel, bracket v ^ (2 + k.γ) * f t x v) ≤
        R * ∫ v : Vel, Real.exp (-(‖(1 - T) • v‖ ^ 2)) := by
  let G := fun v : Vel => Real.exp (-(‖(1 - T) • v‖ ^ 2))
  let a := (1 - t)⁻¹ • x
  have hm : Measurable (f t x) :=
    hf.1.comp (show Measurable (fun v : Vel => (t,x,v)) by fun_prop)
  have hmeas : Measurable (fun v : Vel => bracket v ^ (2 + k.γ) * f t x v) := by
    unfold bracket
    fun_prop
  have hbound (v : Vel) : bracket v ^ (2 + k.γ) * f t x v ≤ R * G (v+a) := by
    have hv : 1 ≤ bracket v := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
    have hp : bracket v ^ (2 + k.γ) ≤ bracket v ^ 3 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hv (by norm_num; linarith only [k.le_one])
    exact (mul_le_mul_of_nonneg_right hp (hf.nonneg t x v)).trans
      ((weighted_density_bound hf t x v).trans
        (mul_le_mul_of_nonneg_left (gaussian_translate ht hT x v) hf.radius_nonneg))
  have hG : Integrable G := integrable_focusing_gaussian hT
  have hmaj := (hG.comp_add_right a).const_mul R
  have hi := hmaj.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun v => by
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (show 0 ≤ bracket v from Real.sqrt_nonneg _) (2 + k.γ)) (hf.nonneg t x v))]
    exact hbound v)
  refine ⟨hi, (integral_mono hi hmaj hbound).trans_eq ?_⟩
  rw [integral_const_mul, integral_add_right_eq_self]

end BoltzmannBlowup.Comparison
