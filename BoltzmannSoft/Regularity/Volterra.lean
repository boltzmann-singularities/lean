module

public import BoltzmannSoft.Regularity.Collision
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Closing a regularised derivative bound

In §2.4 following `eq:product` (2.8), a time exponential
absorbs the term involving the top derivative. Here `damping_integral`
and `improve_constant` apply this argument to differences of the
solution itself. The transported weight is constant along each line.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannSoft.Regular

/-- Time exponential sufficient to absorb the coefficient in (2.8). -/
def dampingRate (C : ℝ) : ℝ := 2 * C

/-- The time exponential has a nonnegative rate. -/
theorem damping_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ dampingRate C := by
  unfold dampingRate
  positivity

/-- The integrated equation contracts the coefficient
of the order-`n` bound for differences. -/
theorem damping_integral {k : Kernel} {n : ℕ} {c C B D P t : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D) (hP : 0 ≤ P) (ht : 0 ≤ t)
    (z : Phase) {F : ℝ → ℝ}
    (hf : ∀ u ∈ Icc 0 t, |F u| ≤
      C * (D * Real.exp (dampingRate C * u) + B) * P * Z k n c z) :
    |∫ u in Icc 0 t, F u| ≤
      (D + B) / 2 * Real.exp (dampingRate C * t) * P * Z k n c z := by
  let K := dampingRate C
  let E := fun u => Real.exp (K * u) * Z k n c z
  let G := fun u => K * E u
  have hK := damping_nonneg hC
  have hE (u : ℝ) : 0 < E u := mul_pos (Real.exp_pos _) (Z_pos ..)
  have hG : Continuous G := by unfold G E Z; fun_prop
  have hprim : (∫ u in Icc 0 t, G u) ≤ E t := by
    have hd : ∀ u ∈ uIcc 0 t, HasDerivAt E (G u) u := by
      intro u _
      have he := (((hasDerivAt_id' u).const_mul K).exp).mul_const (Z k n c z)
      unfold G E
      convert he using 1
      ring
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hG.intervalIntegrable ..)]
    exact sub_le_self _ (hE _).le
  let L := (D+B)/2 * P
  have hL : 0 ≤ L := by unfold L; positivity
  have hbound (u : ℝ) (hu : u ∈ Icc 0 t) : ‖F u‖ ≤ L * G u := by
    have h₁ : 1 ≤ Real.exp (K * u) := Real.one_le_exp_iff.mpr (mul_nonneg hK hu.1)
    have h₂ : D * Real.exp (K * u) + B ≤ (D+B) * Real.exp (K * u) := by
      rw [add_mul]
      exact add_le_add_right (le_mul_of_one_le_right hB h₁) _
    rw [Real.norm_eq_abs]
    refine (hf u hu).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₂ hC) hP) (Z_pos ..).le).trans_eq ?_
    unfold G E L K dampingRate
    ring
  have hi : IntegrableOn G (Icc 0 t) := hG.integrableOn_Icc
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.integrable.const_mul L) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu using hbound u hu
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hprim hL).trans_eq (by unfold L E K; ring)

/-- A finite bound which can always be improved to `A + (D + B)/2` can be
chosen to depend only on `A` and `B`. -/
theorem improve_constant {S : Set ℝ} {A B : ℝ} (hne : S.Nonempty)
    (hn : ∀ x ∈ S, 0 ≤ x) (hi : ∀ x ∈ S, A + (x+B)/2 ∈ S) :
    ∃ x ∈ S, x ≤ 2*A + B + 2 := by
  have hb : BddBelow S := ⟨0,hn⟩
  obtain ⟨x,hx,h⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf S) zero_lt_one)
  exact ⟨x,hx,by linarith only [h, csInf_le hb (hi x hx)]⟩

end BoltzmannSoft.Regular
