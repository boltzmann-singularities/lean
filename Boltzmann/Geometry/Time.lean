module

public import Boltzmann.Conventions
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The scalar primitive in the characteristic weight

Section 3, `eq:phi` (3.4). We prove the formula for the derivative of `F`
away from zero and absolute continuity of both translated and rescaled
terms, including across the singular time. The absolute continuity proof
uses monotonicity to integrate the derivative and the fundamental theorem
on the two sides of the focus.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry

open MeasureTheory Filter Set
open scoped Topology

/-- The decaying weight P. We use the value supplied by real powers at zero,
which is 1 for η = 0 and 0 for 0 < η. -/
def P (η a : ℝ) : ℝ := a ^ (-η) / (1 + a ^ (1 - η)) ^ 2

/-- Odd scalar primitive in `eq:phi`, written in two branches. -/
def F (η a : ℝ) : ℝ :=
  if 0 ≤ a then a ^ (1 - η) / (1 + a ^ (1 - η))
  else -((-a) ^ (1 - η) / (1 + (-a) ^ (1 - η)))

/-- Positivity of P on its domain. -/
theorem P_nonneg (η : ℝ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ P η a := by
  unfold P
  positivity

/-- The nonsingular weight is bounded on the half-line. -/
theorem P_zero_le_one {a : ℝ} (ha : 0 ≤ a) : P 0 a ≤ 1 := by
  simp only [P, neg_zero, sub_zero, Real.rpow_zero, Real.rpow_one]
  exact div_le_one_of_le₀ (by nlinarith) (sq_nonneg _)

/-- Control of the local singularity by P. -/
theorem singular_power_le_P {η a : ℝ} (hη : η < 1) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    a ^ (-η) ≤ 4 * P η a := by
  have h : a ^ (1 - η) ≤ 1 :=
    Real.rpow_le_one ha ha' (sub_nonneg.mpr hη.le)
  have hp : 0 ≤ a ^ (1 - η) := by positivity
  unfold P
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm (4 : ℝ)]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

/-- The primitive vanishes at the focus for λ = 1 - η > 0. -/
theorem F_zero {η : ℝ} (hη : η < 1) : F η 0 = 0 := by
  simp [F, Real.zero_rpow (sub_pos.mpr hη).ne']

/-- Boundedness of the primitive. -/
theorem abs_F_le_one (η a : ℝ) : |F η a| ≤ 1 := by
  have aux (b : ℝ) (hb : 0 ≤ b) : |b ^ (1 - η) / (1 + b ^ (1 - η))| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  unfold F
  split
  · exact aux a (by assumption)
  · rw [abs_neg]
    exact aux (-a) (by linarith)

/-- Continuity of F, proved by matching the two branches at the origin. -/
theorem continuous_F {η : ℝ} (hη : η < 1) : Continuous (F η) := by
  have hpow : Continuous (fun a : ℝ => |a| ^ (1 - η)) :=
    continuous_id.abs.rpow_const (fun _ => Or.inr (by linarith))
  have h1 : Continuous (fun _ : ℝ => (1 : ℝ)) := continuous_const
  have h := hpow.div (h1.add hpow) (fun _ => by dsimp; positivity)
  have he : F η = fun a : ℝ => if 0 ≤ a then |a| ^ (1 - η) / (1 + |a| ^ (1 - η))
      else -(|a| ^ (1 - η) / (1 + |a| ^ (1 - η))) := by
    ext a
    unfold F
    split
    · rw [abs_of_nonneg (by assumption)]
    · rw [abs_of_neg (by linarith)]
  rw [he]
  refine h.if_le h.neg continuous_const continuous_id ?_
  intro x hx
  change (0 : ℝ) = x at hx
  subst x
  simp [Real.zero_rpow (sub_pos.mpr hη).ne']

/-- F is increasing along an increasing time coordinate. -/
theorem monotone_F {η : ℝ} (hη : η < 1) : Monotone (F η) := by
  have aux {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      a ^ (1 - η) / (1 + a ^ (1 - η)) ≤ b ^ (1 - η) / (1 + b ^ (1 - η)) := by
    have hb := ha.trans hab
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [Real.rpow_le_rpow ha hab (sub_nonneg.mpr hη.le)]
  intro a b hab
  unfold F
  rcases le_or_gt 0 a with ha|ha
  · rw [ite_eq_left ha, ite_eq_left (ha.trans hab)]
    exact aux ha hab
  rw [ite_eq_right ha.not_ge]
  have ha' : 0 < -a := by linarith
  split
  · exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
  · exact neg_le_neg (aux (by linarith) (neg_le_neg hab))

private theorem hasDerivAt_pos_branch (η : ℝ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun b : ℝ => b ^ (1 - η) / (1 + b ^ (1 - η)))
      ((1 - η) * P η a) a := by
  have h := (hasDerivAt_id' a).rpow_const (p := 1 - η) (Or.inl ha.ne')
  convert h.div (h.const_add 1) (by dsimp; positivity) using 1
  unfold P
  rw [show 1 - η - 1 = -η by ring]
  ring

/-- Formula F'(a) = λ P(|a|) at every nonzero a. -/
theorem hasDerivAt_F (η : ℝ) {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt (F η) ((1 - η) * P η |a|) a := by
  rcases lt_or_gt_of_ne ha with h|h
  · rw [abs_of_neg h]
    have ht := ((hasDerivAt_pos_branch η (neg_pos.mpr h)).comp a
      (hasDerivAt_id' a).neg).neg
    simp only [Function.comp_def, mul_neg, mul_one, neg_neg] at ht
    refine ht.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with x hx
    exact ite_eq_right (not_le.mpr hx)
  rw [abs_of_pos h]
  refine (hasDerivAt_pos_branch η h).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds h] with x hx
  exact ite_eq_left (le_of_lt hx)

/-- Derivative of a shifted, scaled copy of the primitive along a free line. -/
theorem hasDerivAt_F_scaled (η : ℝ) {V t : ℝ} (hV : 0 < V) (ht : t ≠ 1) :
    HasDerivAt (fun r : ℝ => F η ((r - 1) * V))
      ((1 - η) * P η (|1 - t| * V) * V) t := by
  have h := (hasDerivAt_F η (mul_ne_zero (sub_ne_zero.mpr ht) hV.ne')).comp t
    (((hasDerivAt_id' t).sub_const 1).mul_const V)
  simpa only [abs_mul, abs_of_pos hV, abs_sub_comm t, one_mul, Function.comp_def] using h

/-- The rescaled primitive is absolutely continuous on the whole slab.
The two integrals are based at the possible singularity t = 1. -/
theorem ac_F_scaled {η V : ℝ} (hη : η < 1) (hV : 0 < V) :
    AbsolutelyContinuousOnInterval (fun t : ℝ => F η ((t - 1) * V)) 0 2 := by
  let g := fun t : ℝ => F η ((t - 1) * V)
  have hg : Continuous g := (continuous_F hη).comp (by fun_prop :
    Continuous (fun t : ℝ => (t - 1) * V))
  have hm : Monotone g := fun _ _ h => monotone_F hη
    (mul_le_mul_of_nonneg_right (sub_le_sub_right h _) hV.le)
  have h1 : (1 : ℝ) ∈ uIcc (0 : ℝ) 2 := by norm_num
  have hac := (hm.monotoneOn _).intervalIntegrable_deriv
    |>.absolutelyContinuousOnInterval_intervalIntegral h1
  refine hac.congr ?_
  intro x _
  have hsub : ∫ r in (1 : ℝ)..x, deriv g r = g x - g 1 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right hg.continuousOn ?_
      (hm.monotoneOn _).intervalIntegrable_deriv
    intro r hr
    have hr' : r ≠ 1 := by
      rcases le_total (1 : ℝ) x with hx|hx
      · exact ne_of_gt (by simpa [min_eq_left hx] using hr.1)
      · exact ne_of_lt (by simpa [max_eq_left hx] using hr.2)
    exact (hasDerivAt_F_scaled η hV hr').differentiableAt.hasDerivAt.hasDerivWithinAt
  change (∫ r in (1 : ℝ)..x, deriv g r) = g x
  rw [hsub, show g 1 = 0 by simp [g, F_zero hη], sub_zero]

/-- The unscaled term of the primitive has the same property. -/
theorem ac_F_shift {η : ℝ} (hη : η < 1) :
    AbsolutelyContinuousOnInterval (fun t : ℝ => F η (t - 1)) 0 2 := by
  simpa only [mul_one] using ac_F_scaled hη (show (0 : ℝ) < 1 by norm_num)

/-- Multiplying the first derivative by the argument controls both
the singularity at zero and the tail at infinity. -/
theorem abs_mul_deriv_F_le_one {η a : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1) :
    |a * deriv (F η) a| ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  have ha' := abs_pos.mpr ha
  have hlam := sub_pos.mpr hη
  rw [abs_mul, (hasDerivAt_F η ha).deriv, abs_of_nonneg (mul_nonneg hlam.le
    (P_nonneg _ ha'.le)), mul_left_comm]
  refine le_trans (mul_le_of_le_one_left
    (mul_nonneg ha'.le (P_nonneg _ ha'.le)) (by linarith)) ?_
  unfold P
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
  have he : |a| * |a| ^ (-η) = |a| ^ (1 - η) := by
    rw [sub_eq_add_neg, Real.rpow_add ha', Real.rpow_one]
  rw [he]
  nlinarith [Real.rpow_nonneg ha'.le (1 - η)]

/-- Derivative of the scalar weight, with the logarithmic derivative
factored out for scale-invariant estimates. -/
theorem hasDerivAt_P (η : ℝ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (P η) (-(P η a / a) * (η + 2 * (1 - η) * F η a)) a := by
  have h := (hasDerivAt_id' a).rpow_const (p := -η) (Or.inl ha.ne')
  have h' := (hasDerivAt_id' a).rpow_const (p := 1 - η) (Or.inl ha.ne')
  convert h.div ((h'.const_add 1).pow 2) (by dsimp; positivity) using 1
  · rfl
  unfold F P
  rw [ite_eq_left ha.le, Real.rpow_sub_one ha.ne' (-η), Real.rpow_sub_one ha.ne' (1 - η)]
  norm_num
  field_simp
  ring

/-- Differentiability of the first derivative at nonzero arguments. -/
theorem differentiableAt_deriv_F (η : ℝ) {a : ℝ} (ha : a ≠ 0) :
    DifferentiableAt ℝ (deriv (F η)) a := by
  have h := ((hasDerivAt_P η (abs_pos.mpr ha)).comp a (hasDerivAt_abs ha)).const_mul (1 - η)
  refine (h.congr_of_eventuallyEq ?_).differentiableAt
  filter_upwards [eventually_ne_nhds ha] with x hx
  exact (hasDerivAt_F η hx).deriv

/-- Multiplying the second derivative by a² gives a uniform bound. -/
theorem abs_sq_mul_deriv_deriv_F_le {η a : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1) :
    |a ^ 2 * deriv (deriv (F η)) a| ≤ 2 := by
  by_cases ha : a = 0
  · norm_num [ha]
  have ha' := abs_pos.mpr ha
  have hs : ∃ s : ℝ, |s| = 1 ∧ HasDerivAt (|·|) s a := by
    rcases lt_or_gt_of_ne ha with h|h
    · exact ⟨-1, by simp, hasDerivAt_abs_neg h⟩
    · exact ⟨1, abs_one, hasDerivAt_abs_pos h⟩
  obtain ⟨s, hs, hds⟩ := hs
  let B := η + 2 * (1 - η) * F η |a|
  have hB : |B| ≤ 2 := by
    have hle := abs_F_le_one η |a|
    calc
      _ ≤ |η| + |2 * (1 - η) * F η (|a|)| := abs_add_le _ _
      _ ≤ 2 := by
        rw [abs_of_nonneg hη₀, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * (1 - η))]
        nlinarith only [hη₀, hη, hle]
  have h := ((hasDerivAt_P η ha').comp a hds).const_mul (1 - η)
  have he : deriv (F η) =ᶠ[𝓝 a] fun x => (1 - η) * P η |x| := by
    filter_upwards [eventually_ne_nhds ha] with x hx
    exact (hasDerivAt_F η hx).deriv
  have hmul : a ^ 2 * deriv (deriv (F η)) a = -(|a| * deriv (F η) a) * B * s := by
    rw [(h.congr_of_eventuallyEq he).deriv, (hasDerivAt_F η ha).deriv]
    change a ^ 2 * ((1 - η) * (-(P η |a| / |a|) * B * s)) = _
    rw [← sq_abs a]
    field_simp
  rw [hmul, abs_mul, hs, mul_one, abs_mul, abs_neg, abs_mul, abs_abs]
  have h₁ := abs_mul_deriv_F_le_one (a := a) hη₀ hη
  rw [abs_mul] at h₁
  simpa using mul_le_mul h₁ hB (abs_nonneg _) zero_le_one

end Boltzmann.Geometry
