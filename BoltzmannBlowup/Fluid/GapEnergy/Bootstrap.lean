module

public import BoltzmannBlowup.Fluid.GapEnergy.Balance
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Bootstrap and Grönwall for the gap estimate

The derivative comparison in `sec:regular` §2.2 is only needed where
E ≤ 1. We compare E² + ε² with a slightly faster exponential. At any
contact point E ≤ 1 and the derivative comparison is strict, so the
smallness assumption propagates on the entire interval.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannBlowup.Fluid.GapEnergy

open Energy

/-- Growth coefficient after absorbing the terms linear in Z. -/
def growth (c C : ℝ) : ℝ := (5 * C ^ 2 + 2 * c * C) / (2 * c)

/-- The squared-error constant, uniform on shorter time intervals. -/
def stability (T c C D : ℝ) : ℝ := Real.exp ((growth c C + 1) * T) * (D + 1)

variable {ε S T t c C D : ℝ} {e g a : Gas}

/-- Positivity of the growth coefficient. -/
theorem growth_pos (hc : 0 < c) (hC : 0 < C) : 0 < growth c C := by
  unfold growth
  positivity

/-- Strict positivity of the uniform bound in the bootstrap argument. -/
theorem stability_pos (T c C : ℝ) (hD : 0 ≤ D) : 0 < stability T c C D := by
  unfold stability
  positivity

private theorem young {x y d : ℝ} (hε : 0 < ε) (hc : 0 < c) (hC : 0 < C)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h₁ : x ≤ 1)
    (h : d / 2 + c * ε⁻¹ ^ 2 * y ^ 2 ≤ C * (ε⁻¹ * (x + x ^ 2) * y + y + ε * x)) :
    d ≤ growth c C * (x ^ 2 + ε ^ 2) := by
  have hxx : x + x ^ 2 ≤ 2 * x := by nlinarith
  have ha : d / 2 + c * ε⁻¹ ^ 2 * y ^ 2 ≤
      C * (ε⁻¹ * (2 * x) * y + ε * (ε⁻¹ * y) + ε * x) := by
    rw [mul_inv_cancel_left₀ hε.ne']
    exact h.trans (by gcongr)
  have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ 4*c by positivity)
  have ht := sq_nonneg (2 * c * ε⁻¹ * y - C * (2*x+ε))
  have hu := mul_nonneg (sq_nonneg C) (sq_nonneg (x-2*ε))
  have hv := mul_nonneg (mul_nonneg hc.le hC.le) (sq_nonneg (x-ε))
  rw [growth,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hb,ht,hu,hv]

/-- While the error is at most one the derivative obeys the simpler
Grönwall inequality of §2.2. -/
theorem Differential.small (h : Differential ε S c C e) (hε : 0 < ε)
    (hc : 0 < c) (hC : 0 < C) (ht : t ∈ Icc 0 S) (h₁ : E e t ≤ 1) :
    ∃ d : ℝ, HasDerivWithinAt (fun s => E e s ^ 2) d (Icc 0 S) t ∧
      d ≤ growth c C * (E e t ^ 2 + ε ^ 2) := by
  obtain ⟨d,hd,hb⟩ := h t ht
  exact ⟨d,hd,young hε hc hC (length_nonneg _) (length_nonneg _) h₁ hb⟩

/-- The initial Taylor estimate on each spatial derivative gives the
squared spatial error at the initial time. -/
theorem initial_bound (hi : InitialError (D * ε^2) (g 0) (a 0)) :
    E (g - a) 0 ^ 2 ≤ (Fintype.card H2.Index * D) * ε ^ 2 := by
  rw [E,length_sq,sqNorm,mul_assoc]
  have hb (i : H2.Index) : (∫ z, derivatives (g - a) 0 i z ^ 2 ∂phaseVolume) ≤ D * ε^2 :=
    hi i.val ((mem_words.mp i.property).trans (by decide : 2 ≤ 6))
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)

/-- Grönwall with the bootstrap included. Only the initial error and the
fixed comparison constants enter the smallness condition on ε. -/
theorem Differential.gronwall (h : Differential ε S c C e) (hε : 0 < ε)
    (hc : 0 < c) (hC : 0 < C) (hD : 0 ≤ D) (hST : S ≤ T)
    (hi : E e 0 ^ 2 ≤ D * ε ^ 2) (hs : stability T c C D * ε ^ 2 ≤ 1) :
    ∀ t ∈ Icc 0 S, E e t ^ 2 ≤ stability T c C D * ε ^ 2 := by
  let f := fun t => E e t ^ 2 + ε ^ 2
  let k := growth c C + 1
  let b := fun t => Real.exp (k * t) * (D+1) * ε ^ 2
  have hk : 0 < k := add_pos (growth_pos hc hC) one_pos
  have hb (t : ℝ) : HasDerivAt b (k * b t) t := by
    refine (((((hasDerivAt_id' t).const_mul k).exp).mul_const (D+1)).mul_const
      (ε ^ 2)).congr_deriv ?_
    unfold b
    ring
  have hsup (t) (ht : t ∈ Icc 0 S) : b t ≤ stability T c C D * ε ^ 2 := by
    change b t ≤ b T
    have := ht.2.trans hST
    unfold b
    gcongr
  have hbase : f 0 ≤ b 0 := by
    simp only [b,f,mul_zero,Real.exp_zero,one_mul]
    linarith only [hi]
  unfold Differential at h
  choose! d hd hp using h
  have hf (t) (ht : t ∈ Icc 0 S) : HasDerivWithinAt f (d t) (Icc 0 S) t :=
    (hd t ht).add_const (ε ^ 2)
  have hright (t) (ht : t ∈ Ico 0 S) : HasDerivWithinAt f (d t) (Ici t) t :=
    (hf t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl))
  have contact (t) (ht : t ∈ Ico 0 S) (he : f t = b t) : d t < k * b t := by
    have ht' := Ico_subset_Icc_self ht
    have hb' : E e t ^ 2 + ε ^ 2 ≤ 1 := he.trans_le ((hsup t ht').trans hs)
    have h₁ : E e t ≤ 1 := by nlinarith [sq_nonneg ε]
    have hd' := young hε hc hC (length_nonneg _) (length_nonneg _) h₁ (hp t ht')
    rw [← he]
    have hpos : 0 < f t := add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
    exact hd'.trans_lt (mul_lt_mul_of_pos_right (lt_add_one _) hpos)
  have hbar := image_le_of_deriv_right_lt_deriv_boundary
    (HasDerivWithinAt.continuousOn hf) hright hbase hb contact
  exact fun t ht => (le_add_of_nonneg_right (sq_nonneg ε)).trans
    ((hbar ht).trans (hsup t ht))

/-- The norm of the error is O(ε) throughout the slab. -/
theorem Differential.estimate (h : Differential ε S c C e) (hε : 0 < ε)
    (hc : 0 < c) (hC : 0 < C) (hD : 0 ≤ D) (hST : S ≤ T)
    (hi : E e 0 ^ 2 ≤ D * ε ^ 2) (hs : stability T c C D * ε ^ 2 ≤ 1) (ht : t ∈ Icc 0 S) :
    E e t ≤ Real.sqrt (stability T c C D) * ε := by
  have h₀ := (stability_pos T c C hD).le
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt h₀]
  exact h.gronwall hε hc hC hD hST hi hs t ht

end BoltzmannBlowup.Fluid.GapEnergy
