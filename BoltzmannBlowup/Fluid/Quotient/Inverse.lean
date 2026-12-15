module

public import BoltzmannBlowup.Fluid.Quotient.Product

/-!
# The reciprocal of the rescaled density

The local limit of the density is one in `th:main` (iv). On each ball
its reciprocal differs from one by at most twice the density error,
and the derivative in `eq:rho` costs a factor of at most four for
times sufficiently close to the focus.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Velocity

/-- The relative factor taking the current to the intrinsic velocity. -/
def correction (d : ℝ → Vel → ℝ) (t : ℝ) (x : Vel) : ℝ := (d t x)⁻¹ - 1

private theorem inv_close {a : ℝ} (ha : |a - 1| ≤ 1 / 2) :
    |a⁻¹ - 1| ≤ 2 * |a - 1| := by
  have h : 1 / 2 ≤ a := by linarith only [(abs_le.mp ha).1]
  have hp : 0 < a := by linarith
  rw [show a⁻¹ - 1 = -(a - 1) / a by field_simp; ring, abs_div, abs_neg, abs_of_pos hp,
    div_le_iff₀ hp]
  nlinarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (a - 1))]

private theorem correction_gradient {f : Vel → ℝ} (hf : ContDiff ℝ 1 f)
    {x : Vel} (hx : |f x - 1| ≤ 1 / 2) (i : Fin 3) :
    ‖scalarColumn i (fun y => (f y)⁻¹ - 1) x‖ ≤ 4 * ‖scalarColumn i f x‖ := by
  have h : 1 / 2 ≤ f x := by linarith only [(abs_le.mp hx).1]
  have hp : 0 < f x := by linarith
  have hc : DifferentiableAt ℝ (fun a : ℝ => a⁻¹) (f x) := differentiableAt_inv hp.ne'
  have hb : (f x ^ 2)⁻¹ ≤ 4 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith only [h]
  unfold scalarColumn
  rw [fderiv_sub_const]
  change ‖fderiv ℝ ((fun a : ℝ => a⁻¹) ∘ f) x (axis i)‖ ≤ _
  rw [fderiv_comp x hc (hf.differentiable (by simp) x), fderiv_inv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, norm_smul,
    norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ (f x ^ 2)⁻¹), mul_comm]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

/-- Inversion preserves the local convergence of a positive density to one. -/
theorem reciprocal_error {d : ℝ → Vel → ℝ} {T : ℝ} (hT : 0 < T)
    (hs : ∀ t ∈ Ico 0 T, ContDiff ℝ 1 (d t))
    (hp : ∀ t ∈ Ico 0 T, ∀ x, 0 < d t x)
    (hv : ∀ R > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in 𝓝[<] T, ∀ x,
      ‖x‖ ≤ R → |d t x - 1| ≤ η)
    (hg : ∀ R > (0 : ℝ), ∀ i,
      Tendsto (fun t => lp R 3 (scalarColumn i (d t))) (𝓝[<] T) (𝓝 0)) :
    ScalarError T (correction d) := by
  have hd (t : ℝ) (ht : t ∈ Ico 0 T) : ContDiff ℝ 1 (correction d t) :=
    ((hs t ht).inv (fun x => (hp t ht x).ne')).sub contDiff_const
  refine ⟨hd, ?_, ?_⟩
  · intro R hR η hη
    filter_upwards [hv R hR (1 / 2) (by norm_num), hv R hR (η / 2) (by positivity)]
      with t ha hb
    intro x hx
    exact (inv_close (ha x hx)).trans (by linarith only [hb x hx])
  · intro R hR i
    have ht := (hg R hR i).const_mul 4
    rw [mul_zero] at ht
    refine squeeze_zero' (.of_forall fun _ => lp_nonneg ..) ?_ ht
    filter_upwards [eventually_before hT, hv R hR (1 / 2) (by norm_num)] with t ht h
    exact lp_dom (scalarColumn_cont (hd t ht) i) (scalarColumn_cont (hs t ht) i)
      (by norm_num) (fun x hx => correction_gradient (hs t ht) (h x hx) i) 3

end BoltzmannBlowup.Fluid.Velocity
