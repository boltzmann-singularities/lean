module

public import BoltzmannBlowup.Fluid.TruncatedJets.LocalWeight

/-!
# Interpolation with the stronger transported envelope

§5.2, `eq:control`. Estimate a derivative by a difference over a distance δ/X.
On that scale both the envelope and position powers are comparable at
the two endpoints. An error of order δ² in the estimate of derivative m
therefore gives an error of order δ for derivative m+1.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open BoltzmannBlowup.Regular (bracket_one)
open BoltzmannBlowup.Fluid.Classical (jet Ordinary)
namespace BoltzmannBlowup.Fluid.TruncatedJets


variable {ε T t A B C r δ : ℝ} {m : ℕ} {F : Gas}

private theorem local_first {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Phase → E} {g : Phase → G}
    (hf : Differentiable ℝ f) (hd : Differentiable ℝ g)
    {e : G ≃ₗᵢ[ℝ] (Phase →L[ℝ] E)} (he : fderiv ℝ f = e ∘ g) (z : Phase)
    (hr : 0 < r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ y ∈ Metric.closedBall z r, ‖f y‖ ≤ A)
    (hb : ∀ y ∈ Metric.closedBall z r, ‖fderiv ℝ g y‖ ≤ B) :
    ‖fderiv ℝ f z‖ ≤ 2*A/r + B*r := by
  have hc := convex_closedBall z r
  have hz := Metric.mem_closedBall_self (x := z) hr.le
  have he' (y : Phase) (hy : y ∈ Metric.closedBall z r) :
      ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ B * r := by
    rw [he,Function.comp_apply,Function.comp_apply,← map_sub,e.norm_map]
    refine (hc.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hd y) hb hz hy).trans ?_
    rw [Metric.mem_closedBall,dist_eq_norm] at hy
    exact mul_le_mul_of_nonneg_left hy hB
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun d hd => ?_
  have hrd : ‖r • d‖ = r := by rw [norm_smul,Real.norm_of_nonneg hr.le,hd,mul_one]
  have hy : z + r • d ∈ Metric.closedBall z r := by
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,hrd]
  have ht := hc.norm_image_sub_le_of_norm_fderiv_le' (fun y _ => hf y) he' hz hy
  rw [add_sub_cancel_left,hrd] at ht
  have hu := (norm_sub_le _ _).trans (add_le_add (ha _ hy) (ha z hz))
  have hh := (norm_sub_le (f (z + r • d) - f z)
    (f (z + r • d) - f z - fderiv ℝ f z (r • d))).trans (add_le_add hu ht)
  rw [sub_sub_cancel, map_smul, norm_smul, Real.norm_of_nonneg hr.le] at hh
  refine (mul_le_mul_iff_right₀ hr).mp (hh.trans_eq ?_)
  field_simp
  ring

private theorem local_jet (hA : 0 ≤ A) (ha : Ordinary ε T t F m A)
    {z w : Phase} (hx : bracket w.1 ≤ 2 * bracket z.1)
    (hw : Classical.weight ε T t w.1 w.2 ≤ C * Classical.weight ε T t z.1 z.2) :
    ‖jet m F t w‖ ≤ A * (2 * bracket z.1)^m * (C * Classical.weight ε T t z.1 z.2) := by
  have := bracket_pos z.1
  exact (ha w.1 w.2).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bracket_pos _).le hx _) hA)
    hw (Classical.weight_pos ..).le (by positivity))

private theorem step_identity {X W : ℝ} (_hX : 0 < X) (hδ : 0 < δ) (B C : ℝ) (m : ℕ) :
    2 * (δ^2 * (2*X)^m * (C * W)) / (δ / X) +
      B * (2*X)^(m+2) * (C * W) * (δ / X) =
      (2*2^m*C + B*2^(m+2)*C) * δ * X^(m+1) * W := by
  rw [mul_pow,mul_pow,pow_add X m 2,pow_succ X]
  field_simp
  ring

/-- Uniform estimate at order m+1 from smallness at order m and boundedness at m+2. -/
theorem short_step (hs : ContDiff ℝ ∞ (Function.uncurry (F t)))
    (hC : 0 < C) (hc : ∀ z : Phase, ∀ w ∈ Metric.closedBall z (bracket z.1)⁻¹,
      bracket w.1 ≤ 2 * bracket z.1 ∧
      Classical.weight ε T t w.1 w.2 ≤ C * Classical.weight ε T t z.1 z.2)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hB : 0 ≤ B)
    (ha : Ordinary ε T t F m (δ^2)) (hb : Ordinary ε T t F (m+2) B) :
    Ordinary ε T t F (m+1) ((2*2^m*C + B*2^(m+2)*C) * δ) := by
  intro x v
  have hx := bracket_pos x
  have hw := Classical.weight_pos ε T t x v
  have hr : δ / bracket x ≤ (bracket x)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hx.le) hδ'
  have hh (w : Phase) (h : w ∈ Metric.closedBall (x,v) (δ / bracket x)) :=
    hc (x,v) w (Metric.closedBall_subset_closedBall hr h)
  have hdiff (k : ℕ) : Differentiable ℝ (iteratedFDeriv ℝ k (Function.uncurry (F t))) :=
    hs.differentiable_iteratedFDeriv (m := k) (by exact_mod_cast WithTop.coe_lt_top k)
  rw [jet,← norm_fderiv_iteratedFDeriv]
  refine (local_first (A := δ^2*(2*bracket x)^m*(C*Classical.weight ε T t x v))
    (B := B*(2*bracket x)^(m+2)*(C*Classical.weight ε T t x v))
    (hdiff m) (hdiff (m+1)) fderiv_iteratedFDeriv (x,v) (div_pos hδ hx)
    (by positivity) (by positivity)
    (fun w h => local_jet (z := (x,v)) (w := w) (sq_nonneg δ) ha (hh w h).1 (hh w h).2)
    (fun w h => ?_)).trans_eq (step_identity (W := Classical.weight ε T t x v) hx hδ B C m)
  rw [norm_fderiv_iteratedFDeriv]
  exact local_jet (z := (x,v)) (w := w) hB hb (hh w h).1 (hh w h).2

end BoltzmannBlowup.Fluid.TruncatedJets
