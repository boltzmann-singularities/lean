module

public import Boltzmann.Fast.Flow
public import Boltzmann.Geometry.Basic
public import Boltzmann.Angular.Increment
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Decay estimates under similarity transformations

The velocity changes of variables used for `eq:commute` in §§4–5
preserve a polynomial envelope and two derivatives in velocity.
The closure lemmas are uniform in the parameter on a bounded interval.

Equation (4.3) (`eq:commute`). See `Fast.VelocityJet.extend_hessian` and
`Fast.VelocityJet.localBound`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

/-- A small step of the phase flow has dilation at most three. -/
theorem dilation_le (Z : TransportField) {a : ℝ} (ha : |a| ≤ 1) :
    Real.exp (degree Z * a) ≤ 3 := by
  refine (Real.exp_le_exp.mpr ?_).trans Real.exp_one_lt_three.le
  unfold degree
  split
  · simpa using (le_abs_self a).trans ha
  · simp

/-- The linear part of the change of velocity variables. -/
def linearStep (Z : TransportField) (a : ℝ) : Vel →L[ℝ] Vel :=
  Real.exp (degree Z * a) • (orthogonal Z a).toContinuousLinearEquiv.toContinuousLinearMap

/-- Norm of a displacement under the linear part. -/
theorem norm_linearStep (Z : TransportField) (a : ℝ) (v : Vel) :
    ‖linearStep Z a v‖ = Real.exp (degree Z * a) * ‖v‖ := by
  change ‖Real.exp (degree Z * a) • orthogonal Z a v‖ = _
  rw [norm_smul, (orthogonal Z a).norm_map, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The origin in velocity is displaced by at most the step length. -/
theorem norm_flow_zero (Z : TransportField) (t a : ℝ) (x : Vel) :
    ‖(flow Z t a (x, 0)).2‖ ≤ |a| := by
  cases Z <;> simp [flow, norm_smul, norm_coord, abs_nonneg]

/-- Upper bound for the new velocity after a bounded step. -/
theorem flow_norm_le (Z : TransportField) (t : ℝ) {a : ℝ} (ha : |a| ≤ 1) (x v : Vel) :
    ‖(flow Z t a (x, v)).2‖ ≤ 1 + 3 * ‖v‖ := by
  rw [← zero_add v, flow_add Z t a x 0, zero_add]
  exact (norm_add_le _ _).trans (add_le_add ((norm_flow_zero _ _ _ _).trans ha)
    ((norm_linearStep _ _ _).trans_le (mul_le_mul_of_nonneg_right (dilation_le Z ha)
      (norm_nonneg _))))

/-- Lower bound in bracket form for the new velocity. -/
theorem flow_bracket_le (Z : TransportField) (t : ℝ) {a : ℝ} (ha : |a| ≤ 1) (x v : Vel) :
    bracket v ≤ 7 * bracket (flow Z t a (x, v)).2 := by
  have hb : (Real.exp (degree Z * a))⁻¹ ≤ 3 := by
    rw [← Real.exp_neg, ← mul_neg]
    exact dilation_le Z (by simpa using ha)
  have h : ‖v‖ ≤ 3 * ‖linearStep Z a v‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    rw [norm_linearStep, ← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
  have he : (flow Z t a (x, v)).2 =
      (flow Z t a (x, 0)).2 + linearStep Z a v := by
    change _ = _ + Real.exp (degree Z * a) • orthogonal Z a v
    simpa only [zero_add] using congrArg Prod.snd (flow_add Z t a x 0 v)
  have ht := norm_sub_le (flow Z t a (x, v)).2 (flow Z t a (x, 0)).2
  rw [he, add_sub_cancel_left, ← he] at ht
  have h0 : bracket 0 = 1 := by simp [bracket]
  have hv := Geometry.bracket_add 0 v
  rw [zero_add, h0] at hv
  linarith only [h, ht, hv, ha, norm_flow_zero Z t a x, one_le_bracket (flow Z t a (x, v)).2,
    norm_le_bracket (flow Z t a (x, v)).2]

/-- A comparison of brackets in the direction useful for decay. -/
theorem inverse_bracket {q C : ℝ} (hq : 0 ≤ q) (hC : 0 < C) {z v : Vel}
    (hz : bracket v ≤ C * bracket z) :
    bracket z ^ (-q) ≤ C ^ q * bracket v ^ (-q) := by
  rw [Real.rpow_neg (bracket_pos v).le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos (bracket_pos v) _),
    Real.rpow_neg (bracket_pos z).le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos (bracket_pos z) _),
    mul_comm, ← Real.mul_rpow hC.le (bracket_pos z).le]
  exact Real.rpow_le_rpow (bracket_pos _).le hz hq

/-- Two velocity derivatives suffice to control the angular integrals in §5. -/
structure VelocityJet (q M : ℝ) (h : Vel → ℝ) : Prop where
  /-- The envelope constant is nonnegative. -/
  nonneg : 0 ≤ M
  /-- Smoothness of the velocity slice. -/
  smooth : ContDiff ℝ ∞ h
  /-- Polynomial decay at order zero. -/
  value : ∀ v, ‖h v‖ ≤ M * bracket v ^ (-q)
  /-- The Hessian has the same decay rate. -/
  hessian : ∀ v, ‖iteratedFDeriv ℝ 2 h v‖ ≤ M * bracket v ^ (-q)

variable {q M C : ℝ} {h : Vel → ℝ}

/-- Restricting a phase function to a velocity slice preserves its bounds. -/
theorem norm_hessian_affine {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {F : E → ℝ} (hF : ContDiff ℝ ∞ F)
    (z : E) (A : D →L[ℝ] E) (y : D) (hA : ‖A‖ ≤ C) :
    ‖iteratedFDeriv ℝ 2 (fun w => F (z + A w)) y‖ ≤ ‖iteratedFDeriv ℝ 2 F (z + A y)‖ * C ^ 2 := by
  have hg : ContDiff ℝ ∞ (fun x => F (z + x)) :=
    hF.comp (contDiff_const.add contDiff_id)
  change ‖iteratedFDeriv ℝ 2 ((fun x => F (z + x)) ∘ A) y‖ ≤ _
  rw [A.iteratedFDeriv_comp_right hg y (i := 2) (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [iteratedFDeriv_comp_add_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg A) hA _) (norm_nonneg _)

/-- The decay exponent is unchanged by an affine map with bounded distortion. -/
theorem VelocityJet.affine (hh : VelocityJet q M h) (hq : 0 ≤ q)
    (z : Vel) (A : Vel →L[ℝ] Vel) (hC : 1 ≤ C) (hA : ‖A‖ ≤ C)
    (he : ∀ w, bracket w ≤ C * bracket (z + A w)) :
    VelocityJet q (M * C ^ q * C ^ 2) (fun w => h (z + A w)) := by
  have hM := hh.nonneg
  have hC' := zero_lt_one.trans_le hC
  have hb (w : Vel) : M * bracket (z + A w) ^ (-q) ≤ M * C ^ q * bracket w ^ (-q) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (inverse_bracket hq hC' (he w)) hM
  refine ⟨by positivity, hh.smooth.comp (contDiff_const.add A.contDiff), fun w => ?_, fun w => ?_⟩
  · refine ((hh.value _).trans (hb w)).trans (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (bracket_pos _).le _))
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hC)
  · exact (norm_hessian_affine hh.smooth z A w hA).trans
      ((mul_le_mul_of_nonneg_right ((hh.hessian _).trans (hb w)) (sq_nonneg _)).trans_eq
        (by ring))

/-- Bounded velocity shifts preserve the class uniformly. -/
theorem VelocityJet.shift (hh : VelocityJet q M h) (hq : 0 ≤ q)
    {z : Vel} (hz : ‖z‖ ≤ C) :
    VelocityJet q (M * (1 + C) ^ q * (1 + C) ^ 2) (fun w => h (z + w)) := by
  have hC := (norm_nonneg z).trans hz
  refine hh.affine hq z (ContinuousLinearMap.id ℝ Vel) (by linarith) ?_ ?_
  · simp [hC]
  · intro w
    simp only [ContinuousLinearMap.id_apply, add_mul, one_mul]
    have h₁ := Geometry.bracket_sub w z
    rw [add_comm w z] at h₁
    exact h₁.trans (add_le_add le_rfl (hz.trans (le_mul_of_one_le_right hC (one_le_bracket _))))

/-- Bounded flows preserve the velocity class at each spatial point. -/
theorem velocityJet_pull {f : Gas} (Z : TransportField) (t : ℝ) {a : ℝ} (ha : |a| ≤ 1)
    (x : Vel) (hq : 0 ≤ q) (hf : ∀ y, VelocityJet q M (f t y)) :
    VelocityJet q (M * 7 ^ q * 7 ^ 2) (pull Z a f t x) := by
  have he (w : Vel) : flow Z t a (x, w) =
      ((flow Z t a (x, 0)).1, (flow Z t a (x, 0)).2 + linearStep Z a w) := by
    have h₁ := flow_add Z t a x 0 w
    rw [zero_add] at h₁
    exact h₁
  have hq' : pull Z a f t x = (fun w => f t (flow Z t a (x, 0)).1
      ((flow Z t a (x, 0)).2 + linearStep Z a w)) := by
    funext w
    unfold pull
    rw [he w]
  rw [hq']
  refine (hf _).affine hq _ _ (by norm_num) ?_ ?_
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro w
    rw [norm_linearStep]
    exact mul_le_mul_of_nonneg_right ((dilation_le Z ha).trans (by norm_num)) (norm_nonneg _)
  · intro w
    simpa only [he w] using flow_bracket_le Z t ha x w

/-- Restriction to one velocity fibre gives a velocity jet. -/
theorem velocityJet_of_phase {f : Gas} {t : ℝ} {x : Vel} (hM : 0 ≤ M)
    (hf : ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2))
    (hv : ∀ v, ‖f t x v‖ ≤ M * bracket v ^ (-q))
    (hh : ∀ v, ‖phaseD 2 f t x v‖ ≤ M * bracket v ^ (-q)) :
    VelocityJet q M (f t x) := by
  refine ⟨hM, hf.comp (contDiff_const (c := x) |>.prodMk contDiff_id), hv, fun v => ?_⟩
  have hA : ‖ContinuousLinearMap.inr ℝ Vel Vel‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    simp [Prod.norm_def]
  have h₁ := norm_hessian_affine hf (x, 0) _ v hA
  simpa [phaseD] using h₁.trans (by simpa [phaseD] using hh v :
      ‖iteratedFDeriv ℝ 2 (fun z : Vel × Vel => f t z.1 z.2)
        ((x, 0) + ContinuousLinearMap.inr ℝ Vel Vel v)‖ * 1 ^ 2 ≤ _)

/-- A velocity profile, extended constantly in the spatial variable. -/
def extend (h : Vel → ℝ) (z : Vel × Vel) : ℝ := h z.2

/-- Bounds inherited by the extended profile. -/
theorem VelocityJet.extend_hessian (hh : VelocityJet q M h) (z : Vel × Vel) :
    ‖iteratedFDeriv ℝ 2 (extend h) z‖ ≤ M * bracket z.2 ^ (-q) := by
  have hA : ‖ContinuousLinearMap.snd ℝ Vel Vel‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    simp [Prod.norm_def]
  have h₁ := norm_hessian_affine hh.smooth 0 _ z hA
  unfold extend
  simpa using h₁.trans (by simpa using hh.hessian z.2 :
    ‖iteratedFDeriv ℝ 2 h (0 + ContinuousLinearMap.snd ℝ Vel Vel z)‖ * 1 ^ 2 ≤ _)

/-- Discarding velocity decay gives a uniform bound for the averaged Taylor estimate. -/
theorem VelocityJet.localBound (hh : VelocityJet q M h) (hq : 0 ≤ q)
    (z : Vel × Vel) (r : ℝ) : Angular.LocalBound (extend h) z r M := by
  have hb (v : Vel) : M * bracket v ^ (-q) ≤ M :=
    mul_le_of_le_one_right hh.nonneg
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (neg_nonpos.mpr hq))
  exact ⟨(hh.smooth.comp contDiff_snd).of_le (by simp),
    fun y _ => (hh.value _).trans (hb _), fun y _ => (hh.extend_hessian y).trans (hb _)⟩

end Boltzmann.Fast
