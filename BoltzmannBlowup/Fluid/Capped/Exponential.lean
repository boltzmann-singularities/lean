module

public import BoltzmannBlowup.Fluid.Mild.Transport

/-!
# Exponential comparison for the capped approximation

The same scalar estimate controls growth and contraction of successive
approximations for `eq:BE`, as well as propagation of spatial tails and
velocity moments.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Capped

variable {A B K d t W a : ℝ} {g : ℝ → ℝ}

/-- Exponential supersolution in a weighted supremum class. -/
def major (A K t : ℝ) := A * Real.exp (K*t)

/-- Positivity of the majorant. -/
theorem major_pos (hA : 0 < A) (K t : ℝ) : 0 < major A K t := mul_pos hA (Real.exp_pos _)

/-- The majorant is increasing in time for a nonnegative growth rate. -/
theorem major_mono (hA : 0 ≤ A) (hK : 0 ≤ K) : Monotone (major A K) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hK)) hA

/-- Lower bound by the initial size. -/
theorem le_major (hA : 0 ≤ A) (hK : 0 ≤ K) (ht : 0 ≤ t) : A ≤ major A K t :=
  le_mul_of_one_le_right hA (Real.one_le_exp (mul_nonneg hK ht))

/-- Continuity in the time parameter. -/
theorem continuous_major (A K : ℝ) : Continuous (major A K) := by unfold major; fun_prop

/-- Reverse the integrating factor. -/
theorem exp_reverse (z x : ℝ) : Real.exp (-z) * (Real.exp z * x) = x := by
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Exponential primitive identity used for the background Maxwellian
and the growth estimates. -/
theorem exp_primitive (d b : ℝ) (ht : 0 ≤ t) :
    Real.exp (d*t) * b = b + ∫ s in Icc 0 t, Real.exp (d*s) * (d*b) := by
  let F := fun s => Real.exp (d*s) * b
  let g := fun s => Real.exp (d*s) * (d*b)
  have hd (s : ℝ) : HasDerivAt F (g s) s := by
    convert (((hasDerivAt_id' s).const_mul d).exp.mul_const b) using 1
    unfold g
    ring
  have h := Mild.recover_integral (T := 0) (U := t) (F := F) (g := g) le_rfl
    (by unfold F; fun_prop) ((show Continuous g by unfold g; fun_prop).continuousOn.integrableOn_Icc)
    (fun s _ => (hd s).hasDerivWithinAt) t ⟨ht,le_rfl⟩
  simpa only [F,g,mul_zero,Real.exp_zero,one_mul] using h

private theorem comparison_eq (d A K W : ℝ) (ht : 0 ≤ t) :
    Real.exp (d*t) * (major A K t * W) = A * W +
      ∫ s in Icc 0 t, Real.exp (d*s) * ((K+d) * major A K s * W) := by
  have h (s : ℝ) : Real.exp (d*s) * (major A K s * W) = Real.exp ((K+d)*s) * (A*W) := by
    rw [major, add_mul K d, Real.exp_add]
    ring
  rw [h, exp_primitive _ _ ht]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  simp only [major, add_mul K d s, Real.exp_add]
  ring

/-- Comparison in the integrated Duhamel formula, using exponential damping
on the initial term and the time integral. -/
theorem comparison (hd : 0 ≤ d) (ht : 0 ≤ t) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (ha : a ≤ A * W) (hi : IntegrableOn g (Icc 0 t))
    (hg : ∀ s ∈ Icc 0 t, g s ≤ Real.exp (d*s) * (K * major A K s * W)) :
    Real.exp (-(d*t)) * (a + ∫ s in Icc 0 t, g s) ≤ major A K t * W := by
  conv_rhs => rw [← exp_reverse (d*t) (major A K t * W), comparison_eq _ _ _ _ ht]
  refine mul_le_mul_of_nonneg_left (add_le_add ha ?_) (Real.exp_pos _).le
  refine setIntegral_mono_on hi (ContinuousOn.integrableOn_Icc ?_) measurableSet_Icc ?_
  · unfold major
    fun_prop
  intro s hs
  have he : 0 ≤ major A K s := mul_nonneg hA (Real.exp_pos _).le
  exact (hg s hs).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd) he) hW) (Real.exp_pos _).le)

/-- Absolute value version of the exponential comparison. -/
theorem comparison_abs (hd : 0 ≤ d) (ht : 0 ≤ t) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (ha : |a| ≤ A * W) (hi : IntegrableOn g (Icc 0 t))
    (hg : ∀ s ∈ Icc 0 t, |g s| ≤ Real.exp (d*s) * (K * major A K s * W)) :
    |Real.exp (-(d*t)) * (a + ∫ s in Icc 0 t, g s)| ≤ major A K t * W := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add_right abs_integral_le_integral_abs _)) (Real.exp_pos _).le).trans ?_
  exact comparison hd ht hA hW ha hi.abs hg

end BoltzmannBlowup.Fluid.Capped
