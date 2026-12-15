module

public import BoltzmannBlowup.Fluid.GainCompact.Translation
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Uniform approximation by averaging over small shifts

Remark 4 after `sec:conclude`. A continuous compactly supported
probability density concentrated in a sufficiently small velocity
ball regularizes every gain in the bounded family to any prescribed
L¹ accuracy.
The main declarations are `smooth_error` and `smoother`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace BoltzmannBlowup.Fluid.GainCompact

/-- Test an integrable function against translates of a fixed density. -/
def smooth (k f : Vel → ℝ) (u : Vel) : ℝ := ∫ v, f v * k (v - u)

variable {k f : Vel → ℝ} {B R η δ : ℝ}

/-- Translated coordinates for the averaging integral. -/
theorem smooth_eq (k f : Vel → ℝ) (u : Vel) :
    smooth k f u = ∫ a, f (u + a) * k a := by
  rw [smooth, ← integral_add_left_eq_self (fun v => f v * k (v - u)) u]
  simp only [add_sub_cancel_left]

private theorem product_shift (hf : Integrable f) (hk : Integrable k) :
    Integrable (fun q : Vel × Vel => f (q.1 + q.2) * k q.2) (volume.prod volume) :=
  (measurePreserving_add_prod (volume : Measure Vel) (volume : Measure Vel)).integrable_comp_of_integrable
    (hf.mul_prod hk)

/-- The averaged function remains integrable. -/
theorem smooth_int (hf : Integrable f) (hk : Integrable k) : Integrable (smooth k f) := by
  refine (product_shift hf hk).integral_prod_left.congr ?_
  exact ae_of_all _ fun u => (smooth_eq _ _ u).symm

/-- The averaging error is controlled by a bound for the translated differences
on the support of the averaging density. -/
theorem smooth_error (hf : Integrable f) (hk : Integrable k)
    (hc : ∀ a, 0 ≤ k a) (hu : (∫ a, k a) = 1)
    (ht : ∀ a, k a ≠ 0 → (∫ u, |f (u + a) - f u|) ≤ η) :
    (∫ u, |smooth k f u - f u|) ≤ η := by
  let E (q : Vel × Vel) := (f (q.1 + q.2) - f q.1) * k q.2
  have hi : Integrable E (volume.prod volume) := by
    simp only [E, sub_mul]
    exact (product_shift hf hk).sub (hf.mul_prod hk)
  have he : ∀ᵐ u, smooth k f u - f u = ∫ a, E (u,a) := by
    filter_upwards [(product_shift hf hk).prod_right_ae] with u hi'
    simp only [E, sub_mul]
    rw [integral_sub hi' (hk.const_mul _), integral_const_mul, hu, mul_one, smooth_eq]
  calc
    _ ≤ ∫ u, ∫ a, |E (u,a)| :=
      integral_mono_ae ((smooth_int hf hk).sub hf).abs hi.abs.integral_prod_left
        (he.mono fun u h => by
          simp only [Pi.sub_apply, h]
          exact abs_integral_le_integral_abs)
    _ = ∫ a, ∫ u, |E (u,a)| := (integral_prod _ hi.abs).symm.trans (integral_prod_symm _ hi.abs)
    _ ≤ ∫ a, η * k a := by
      apply integral_mono hi.abs.integral_prod_right (hk.const_mul _)
      intro a
      simp only [E, abs_mul, abs_of_nonneg (hc a), integral_mul_const]
      by_cases ha : k a = 0
      · simp [ha]
      · exact mul_le_mul_of_nonneg_right (ht a ha) (hc a)
    _ = η := by rw [integral_const_mul, hu, mul_one]

/-- A single continuous averaging density works for the whole family. -/
theorem smoother (B R : ℝ) (hη : 0 < η) :
    ∃ (k : Vel → ℝ) (A : ℝ), Continuous k ∧ Integrable k ∧ (∀ v, |k v| ≤ A) ∧
      ∀ f : Vel → ℝ, Confined B R f →
        (∫ u, |smooth k (Qplus f f) u - Qplus f f u|) ≤ η := by
  obtain ⟨δ,hδ,ht⟩ := translation (B := B) (R := R) hη
  let b : ContDiffBump (0 : Vel) := ⟨δ / 2,δ,by positivity,by linarith⟩
  let k := b.normed volume
  have hc : Continuous k := b.continuous_normed
  obtain ⟨A,hA⟩ := b.hasCompactSupport_normed.exists_bound_of_continuous hc
  refine ⟨k,A,hc,b.integrable_normed,hA,fun f hf => ?_⟩
  apply smooth_error (integrable_gain hf.int hf.int) b.integrable_normed b.nonneg_normed
    b.integral_normed
  intro a ha
  rw [← Function.mem_support, b.support_normed_eq, mem_ball, dist_zero_right] at ha
  exact ht f hf a ha

end BoltzmannBlowup.Fluid.GainCompact
