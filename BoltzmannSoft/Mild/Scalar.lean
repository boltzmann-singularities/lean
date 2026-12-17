module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# From a damped integral to the characteristic equation

In §2.2 after `eq:approx` (2.5), the slab contains the exceptional time
one. The ordinary product rule for absolutely continuous functions and
Lebesgue differentiation suffice for `scalar_mild_equation`. No continuity
of the loss frequency at the exceptional time is required.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannSoft

/-- Exponentiation preserves absolute continuity on each closed interval. -/
theorem ac_exp {g : ℝ → ℝ} {a b : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun x => Real.exp (g x)) a b := by
  obtain ⟨C,hC⟩ := hg.exists_bound
  have h : ContDiffOn ℝ 1 Real.exp (Icc (-C) C) := Real.contDiff_exp.contDiffOn
  obtain ⟨K,hK⟩ := h.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  refine hK.comp_absolutelyContinuousOnInterval ?_ hg
  intro x hx
  exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hC x hx)

private theorem icc_interval {f : ℝ → ℝ} {a b : ℝ} (h : a ≤ b) :
    (∫ u in Icc a b, f u) = ∫ u in a..b, f u := by
  rw [intervalIntegral.integral_of_le h, integral_Icc_eq_integral_Ioc]

/-- Scalar variation of constants for the gain source q and the loss
frequency l on an arbitrary finite characteristic. -/
theorem scalar_mild_equation {F l q : ℝ → ℝ} {a t : ℝ} (ht : 0 ≤ t)
    (hl : IntegrableOn l (Icc 0 t)) (hq : IntegrableOn q (Icc 0 t))
    (he : ∀ s ∈ Icc 0 t, F s = Real.exp (-(∫ r in Icc 0 s, l r)) * a +
      ∫ u in Icc 0 s, Real.exp (-(∫ r in Icc u s, l r)) * q u) :
    AbsolutelyContinuousOnInterval F 0 t ∧
    F t = a + ∫ u in Icc 0 t, q u - F u * l u := by
  let L := fun s => ∫ r in (0 : ℝ)..s, l r
  let P := fun s => Real.exp (-L s)
  let Q := fun u => Real.exp (L u) * q u
  let B := fun s => a + ∫ u in (0 : ℝ)..s, Q u
  have hl' := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).2 hl
  have hq' := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).2 hq
  have hL : AbsolutelyContinuousOnInterval L 0 t :=
    hl'.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hP : AbsolutelyContinuousOnInterval P 0 t := ac_exp hL.neg
  have hQ : IntervalIntegrable Q volume 0 t := hq'.continuousOn_mul hL.continuousOn.rexp
  have ha : AbsolutelyContinuousOnInterval (fun _ : ℝ => a) 0 t :=
    contDiffOn_const.absolutelyContinuousOnInterval
  have hB : AbsolutelyContinuousOnInterval B 0 t :=
    ha.add (hQ.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hF (s : ℝ) (hs : s ∈ Icc 0 t) : F s = P s * B s := by
    rw [he s hs, icc_interval hs.1]
    unfold B
    rw [mul_add, ← icc_interval (f := Q) hs.1, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc (fun u hu => ?_)
    have h₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).2
      (hl.mono_set (Icc_subset_Icc le_rfl (hu.2.trans hs.2)))
    have h₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hu.2).2
      (hl.mono_set (Icc_subset_Icc hu.1 hs.2))
    have hsum := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
    have hneg : -(∫ r in Icc u s, l r) = -L s + L u := by
      rw [icc_interval hu.2]
      unfold L
      linarith only [hsum]
    rw [hneg, Real.exp_add, mul_assoc]
  refine ⟨(hP.mul hB).congr ?_, ?_⟩
  · rw [uIcc_of_le ht]
    exact fun s hs => (hF s hs).symm
  have hd : (∫ u in (0 : ℝ)..t, q u - F u * l u) =
      ∫ u in (0 : ℝ)..t, deriv P u * B u + P u * deriv B u := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hl'.ae_hasDerivAt_integral, hQ.ae_hasDerivAt_integral] with u h₁ h₂ hu
    have hu' : u ∈ uIcc (0 : ℝ) t := uIoc_subset_uIcc hu
    have hdl : HasDerivAt L (l u) u := h₁ hu' 0 left_mem_uIcc
    have hdp : HasDerivAt P (P u * -l u) u := hdl.neg.exp
    have hdb : HasDerivAt B (Q u) u := (h₂ hu' 0 left_mem_uIcc).const_add a
    have hPQ : P u * Q u = q u := by
      unfold P Q
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hdp.deriv, hdb.deriv, hF u (by rwa [← uIcc_of_le ht]), hPQ]
    ring
  have hzero : P 0 * B 0 = a := by simp [P, L, B]
  rw [icc_interval ht, hd, hP.integral_deriv_mul_eq_sub hB, hzero, hF t ⟨ht,le_rfl⟩]
  ring

end BoltzmannSoft
