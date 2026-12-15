module

public import BoltzmannBlowup.Fluid.Rough.Basic
public import BoltzmannBlowup.Fluid.Space.Paths

/-!
# Sum norm on values and weak derivatives

The norm topology used in `eq:profile` and `eq:match` is realised
on representatives by separate Lᵖ estimates. These estimates also
apply to pairs of a field and its proposed derivative before checking
the weak differentiation identity.

Remark 2 after Theorem 1. Main declarations
`size_add_le`, `grad_le_add`, `grad_scale`, `finite_path`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Rough

variable {A B C : Data} {f g : Vel → Vel} {r : ℝ}

/-- Real value of a spatial Lᵖ norm. -/
def lp (p : ℝ≥0∞) (f : Vel → Vel) : ℝ := (eLpNorm f p volume).toReal

/-- The spatial gradient seminorm is nonnegative. -/
theorem grad_nonneg (A : Data) : 0 ≤ grad A :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

/-- The full norm is nonnegative. -/
theorem size_nonneg (A : Data) : 0 ≤ size A :=
  add_nonneg ENNReal.toReal_nonneg (grad_nonneg A)

/-- The full norm dominates the norm of the value. -/
theorem value_le_size (A : Data) : lp 6 A.1 ≤ size A :=
  le_add_of_nonneg_right (grad_nonneg A)

/-- The full norm dominates the gradient sum. -/
theorem grad_le_size (A : Data) : grad A ≤ size A :=
  le_add_of_nonneg_left ENNReal.toReal_nonneg

/-- The full norm dominates each column. -/
theorem column_le_size (A : Data) (i : Idx) : lp 2 (A.2 i) ≤ size A :=
  (Finset.single_le_sum (f := fun j => lp 2 (A.2 j))
    (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)).trans (grad_le_size A)

/-- Smooth X membership gives the corresponding product-space membership. -/
theorem finite_classical (hf : MemX f) : FiniteX (classical f) := ⟨hf.2.1, hf.2.2⟩

/-- Closure of the product space under differences. -/
theorem FiniteX.sub (ha : FiniteX A) (hb : FiniteX B) : FiniteX (A - B) :=
  ⟨ha.value.sub hb.value, fun i => (ha.column i).sub (hb.column i)⟩

/-- Closure under sums. -/
theorem FiniteX.add (ha : FiniteX A) (hb : FiniteX B) : FiniteX (A + B) :=
  ⟨ha.value.add hb.value, fun i => (ha.column i).add (hb.column i)⟩

/-- Triangle inequality for gradients. -/
theorem grad_add_le (ha : FiniteX A) (hb : FiniteX B) : grad (A + B) ≤ grad A + grad B := by
  unfold grad
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => real_eLpNorm_add_le (by norm_num) (ha.column i) (hb.column i)

/-- Triangle inequality for the sum norm. -/
theorem size_add_le (ha : FiniteX A) (hb : FiniteX B) : size (A + B) ≤ size A + size B := by
  rw [size, size, size, add_add_add_comm]
  exact add_le_add (real_eLpNorm_add_le (by norm_num) ha.value hb.value) (grad_add_le ha hb)

/-- Triangle inequality in distance form. -/
theorem triangle (ha : FiniteX A) (hb : FiniteX B) (hc : FiniteX C) :
    size (A - C) ≤ size (A - B) + size (B - C) := by
  simpa only [sub_add_sub_cancel] using size_add_le (ha.sub hb) (hb.sub hc)

/-- Symmetry of the distance. -/
theorem symm (A B : Data) : size (A - B) = size (B - A) := by
  rw [← neg_sub B A]
  simp only [size, grad, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, eLpNorm_neg]

/-- Perturbation estimate for the gradient sum. -/
theorem grad_le_add (ha : FiniteX A) (hb : FiniteX B) :
    grad A ≤ size (A - B) + grad B := by
  have h := grad_add_le (ha.sub hb) hb
  rw [sub_add_cancel] at h
  exact h.trans (add_le_add_left (grad_le_size _) _)

/-- The comparison using classical coordinates is the original X distance. -/
theorem size_classical (f : Vel → Vel) : size (classical f) = xNorm f := rfl

/-- Classical differentiation of a difference. -/
theorem classical_sub (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    classical (f - g) = classical f - classical g :=
  Prod.ext rfl (funext fun i => spatialDerivative_sub i hf hg)

/-- Classical differentiation of a sum. -/
theorem classical_add (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    classical (f + g) = classical f + classical g :=
  Prod.ext rfl (funext fun i => spatialDerivative_add i hf hg)

/-- The classical gradient has the specified scaling. -/
theorem classical_scale (hf : Differentiable ℝ f) (r : ℝ) :
    classical (rescale r f) = scale r (classical f) :=
  Prod.ext rfl (funext fun i => spatialDerivative_rescale i hf r)

/-- Scaling preserves integrability. -/
theorem FiniteX.dilate (ha : FiniteX A) (hr : 0 < r) : FiniteX (scale r A) :=
  ⟨(memLp_dilate ha.value hr).const_smul r,
    fun i => (memLp_dilate (ha.column i) hr).const_smul (r^2)⟩

/-- The rescaled gradient sum acquires the factor √r. -/
theorem grad_scale (ha : FiniteX A) (hr : 0 < r) :
    grad (scale r A) = Real.sqrt r * grad A := by
  have hd : r ^ 2 * r ^ (-(3 : ℝ) / 2) = Real.sqrt r := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hr]
    norm_num
  unfold grad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (eLpNorm ((r ^ 2) • (fun x : Vel => A.2 i (r • x))) 2 volume).toReal = _
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _), real_eLpNorm_dilate (ha.column i) hr,
    ENNReal.toReal_ofNat, ← mul_assoc, hd]

/-- Profile membership is preserved throughout the observation window. -/
theorem finite_path {T s : ℝ} {w : Field} {dw : Gradient} (hw : RoughProfile T w dw)
    (hr : r ∈ scaleRange T) (hs : s ∈ profileWindow) :
    FiniteX (path T w dw r s) := (hw.mem _ (profile_time hr hs)).dilate hr.1

end BoltzmannBlowup.Fluid.Rough
