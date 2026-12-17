module

public import Boltzmann.Uniqueness.Frame

/-!
# Recovering a velocity jet from transport words

The pointwise derivative estimate after `eq:fields` in §4. Instead
of differentiating the coefficients of a chosen resolution, we
differentiate the fields. Their velocity slopes are uniformly bounded
and have zero spatial component. A second application of the frame
estimate then gains a second inverse power of L.

Equation (4.2) (`eq:fields`). See `velocity_gradient_of_words` and
`velocity_hessian_of_words`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Geometry Set
open scoped ContDiff

/-- Velocity-dependent part of the transport field. -/
def TransportField.vertical : TransportField → Vel → Vel
  | .space _, _ => 0
  | .boost _, _ => 0
  | .scale, a => a
  | .rotate i j, a => rotationDir i j a

/-- Operator norm bound independent of the point of evaluation. -/
theorem TransportField.norm_vertical (Z : TransportField) (a : Vel) :
    ‖Z.vertical a‖ ≤ 2 * ‖a‖ := by
  cases Z with
  | space | boost => simp [vertical, norm_nonneg]
  | scale => unfold vertical; linarith [norm_nonneg a]
  | rotate i j =>
    unfold vertical rotationDir
    apply (norm_sub_le _ _).trans
    simp only [norm_smul, norm_coord, mul_one, Real.norm_eq_abs]
    linarith only [abs_coord_le_norm a i, abs_coord_le_norm a j]

/-- Exact affine dependence on velocity. -/
theorem TransportField.dir_add_vertical (Z : TransportField) (t r : ℝ) (x v a : Vel) :
    Z.dir t (x, v + r • a) = Z.dir t (x, v) + r • ((0 : Vel), Z.vertical a) := by
  cases Z with
  | space | boost | scale => apply Prod.ext <;> simp [dir, vertical]
  | rotate i j =>
    apply Prod.ext
    · simp [dir]
    · simp [dir, vertical, rotationDir]
      module

private theorem velocityLine (v a : Vel) : HasDerivAt (fun r : ℝ => v + r • a) a 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add v

private theorem phaseLine (x v a : Vel) :
    HasDerivAt (fun r : ℝ => (x, v + r • a)) ((0 : Vel), a) 0 :=
  (hasDerivAt_const _ x).prodMk (velocityLine v a)

private theorem fieldLine (Z : TransportField) (t : ℝ) (x v a : Vel) :
    HasDerivAt (fun r : ℝ => Z.dir t (x, v + r • a)) ((0 : Vel), Z.vertical a) 0 := by
  simp only [Z.dir_add_vertical]
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const ((0 : Vel), Z.vertical a)).const_add
    (Z.dir t (x, v))

variable {h : Gas} {t A : ℝ} {x v w : Vel}

private theorem velocitySlice
    (hf : ContDiff ℝ ∞ (fun z : Vel × Vel => h t z.1 z.2)) (x : Vel) :
    ContDiff ℝ ∞ (h t x) :=
  hf.comp (show ContDiff ℝ ∞ (fun v : Vel => (x, v)) by fun_prop)

/-- A first partial velocity derivative is the phase derivative on the vertical axis. -/
theorem fderiv_velocity_eq_phase
    (hf : ContDiff ℝ ∞ (fun z : Vel × Vel => h t z.1 z.2)) (x v a : Vel) :
    fderiv ℝ (h t x) v a =
      fderiv ℝ (fun z : Vel × Vel => h t z.1 z.2) (x, v) (0, a) := by
  have hd := hf.differentiable (by simp) (x, v)
  exact DFunLike.congr_fun ((hd.hasFDerivAt.comp v (hasFDerivAt_prodMk_right x v)).fderiv) a

/-- Restricting both arguments of the phase Hessian to velocity axes gives the
velocity Hessian. -/
theorem fderiv_fderiv_velocity_eq_phase
    (hf : ContDiff ℝ ∞ (fun z : Vel × Vel => h t z.1 z.2)) (x v a b : Vel) :
    fderiv ℝ (fderiv ℝ (h t x)) v b a =
      fderiv ℝ (fderiv ℝ (fun z : Vel × Vel => h t z.1 z.2)) (x, v) (0, b) (0, a) := by
  have hd := ((velocitySlice hf x).fderiv_right (m := 1) (by simp)).differentiable (by simp) v
  have hd' := (hf.fderiv_right (m := 1) (by simp)).differentiable (by simp) (x, v)
  have h₁ := (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (velocityLine v b) (by simp)).clm_apply
    (hasDerivAt_const 0 a)
  have h₂ := (hd'.hasFDerivAt.comp_hasDerivAt_of_eq 0 (phaseLine x v b) (by simp)).clm_apply
    (hasDerivAt_const 0 ((0 : Vel), a))
  simp only [Function.comp_def, map_zero, add_zero] at h₁ h₂
  simp only [fderiv_velocity_eq_phase hf] at h₁
  exact h₁.unique h₂

/-- Differentiating one transport field produces one Hessian term and one
pure velocity derivative with the slope of the field as its direction. -/
theorem fderiv_velocity_act
    (hf : ContDiff ℝ ∞ (fun z : Vel × Vel => h t z.1 z.2)) (Z : TransportField) (x v b : Vel) :
    fderiv ℝ (Z.act h t x) v b =
      fderiv ℝ (fderiv ℝ (fun z : Vel × Vel => h t z.1 z.2)) (x, v)
        (0, b) (Z.dir t (x, v)) + fderiv ℝ (h t x) v (Z.vertical b) := by
  have hd : DifferentiableAt ℝ (Z.act h t x) v :=
    (velocitySlice (word_contDiff hf [Z]) x).differentiable (by simp) v
  have hd' := (hf.fderiv_right (m := 1) (by simp)).differentiable (by simp) (x, v)
  have h₁ := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (velocityLine v b) (by simp)
  have h₂ := (hd'.hasFDerivAt.comp_hasDerivAt_of_eq 0 (phaseLine x v b) (by simp)).clm_apply
    (fieldLine Z t x v b)
  simp only [Function.comp_def, zero_smul, add_zero] at h₂
  rw [fderiv_velocity_eq_phase hf]
  exact h₁.unique h₂

private theorem frame_bound (ht : t ∈ Icc (0 : ℝ) 2) (hw : ‖w - v‖ ≤ L x v / 16)
    (M : (Vel × Vel) →L[ℝ] ℝ) (hA : 0 ≤ A)
    (hM : ∀ Z : TransportField, |M (Z.dir t (x,w))| ≤ A) (a : Vel) :
    |M (0, a)| ≤ 96 * ‖a‖ / L x v * A := by
  obtain ⟨c, hc, h'⟩ := exists_velocity_representation_near ht x v a hw
  rw [← hc, map_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h' hA)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro Z _
  rw [map_smul, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hM Z) (abs_nonneg _)

/-- Velocity gradient in one direction from the first-order word bounds at
the point of differentiation. -/
theorem velocity_derivative_of_words (ht : t ∈ Icc (0 : ℝ) 2)
    (hf : ContDiff ℝ ∞ (fun z : Vel × Vel => h t z.1 z.2))
    (hw : ‖w - v‖ ≤ L x v / 16) (hA : 0 ≤ A)
    (hZ : ∀ Z : TransportField, |Z.act h t x w| ≤ A) (a : Vel) :
    |fderiv ℝ (h t x) w a| ≤ 96 * ‖a‖ / L x v * A := by
  rw [fderiv_velocity_eq_phase hf]
  exact frame_bound ht hw _ hA hZ a

/-- The gradient on a small-jump ball has precisely one inverse power of L. -/
theorem velocity_gradient_of_words (ht : t ∈ Icc (0 : ℝ) 2)
    (hf : ContDiff ℝ ∞ (fun z : Vel × Vel => h t z.1 z.2))
    (hw : ‖w - v‖ ≤ L x v / 16) (hA : 0 ≤ A)
    (hZ : ∀ Z : TransportField, |Z.act h t x w| ≤ A) :
    ‖iteratedFDeriv ℝ 1 (h t x) w‖ ≤ 96 * A / L x v := by
  have hL := L_pos x v
  rw [norm_iteratedFDeriv_one]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  rw [Real.norm_eq_abs]
  exact (velocity_derivative_of_words ht hf hw hA hZ a).trans_eq (by ring)

/-- Two inverse powers of L for the Hessian, using only values of transport
words of lengths one and two at the point of differentiation. -/
theorem velocity_hessian_of_words (ht : t ∈ Icc (0 : ℝ) 2)
    (hf : ContDiff ℝ ∞ (fun z : Vel × Vel => h t z.1 z.2))
    (hw : ‖w - v‖ ≤ L x v / 16) (hA : 0 ≤ A)
    (hZ : ∀ Z : TransportField, |Z.act h t x w| ≤ A)
    (hZZ : ∀ Z Y : TransportField, |Y.act (Z.act h) t x w| ≤ A) :
    ‖iteratedFDeriv ℝ 2 (h t x) w‖ ≤ 27648 * A / L x v ^ 2 := by
  have hL := L_pos x v
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro b
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  let D := fderiv ℝ (fderiv ℝ (fun z : Vel × Vel => h t z.1 z.2)) (x,w) (0,b)
  have hD (Z : TransportField) : |D (Z.dir t (x,w))| ≤ 288 * ‖b‖ / L x v * A := by
    have h₁ := velocity_derivative_of_words ht (h := Z.act h) (word_contDiff hf [Z])
      hw hA (hZZ Z) b
    have h₂ := velocity_derivative_of_words ht hf hw hA hZ (Z.vertical b)
    have he : D (Z.dir t (x,w)) =
        fderiv ℝ (Z.act h t x) w b - fderiv ℝ (h t x) w (Z.vertical b) := by
      rw [fderiv_velocity_act hf, add_sub_cancel_right]
    rw [he]
    apply (abs_sub _ _).trans
    refine (add_le_add h₁ (h₂.trans (c := 96 * (2 * ‖b‖) / L x v * A) ?_)).trans_eq ?_
    · exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Z.norm_vertical b)
          (by norm_num : (0 : ℝ) ≤ 96)) hL.le) hA
    · ring
  rw [Real.norm_eq_abs, fderiv_fderiv_velocity_eq_phase hf]
  exact (frame_bound ht hw D (by positivity) hD a).trans_eq (by ring)

end Boltzmann
