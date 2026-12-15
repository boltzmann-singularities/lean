module

public import BoltzmannBlowup.Regularity.Collision
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Absorbing the relative speed in time

For §2.5 after `eq:product` (2.7), one can integrate the exponential
weight exactly for each fixed characteristic. This avoids introducing
the integrable singularity in the scalar time kernel. We use a finite,
regularised bound and improve it by a factor of one half.
The main results are `damping_integral` and `improve_constant`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Regular

/-- Time exponential sufficient to absorb the coefficient in (2.7). -/
def dampingRate (C : ℝ) : ℝ := 2 * C + 4 * C ^ 2

/-- The time exponential has a nonnegative rate. -/
theorem damping_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ dampingRate C := by
  unfold dampingRate
  positivity

private theorem absorb_speed (C y : ℝ) :
    C * (1 + y) ≤ (dampingRate C + y^2/4) / 2 := by
  unfold dampingRate
  nlinarith only [sq_nonneg (y / 2 - 2 * C)]

private theorem damping_primitive (k : Kernel) (n : ℕ) (c K : ℝ) (z : Phase) (u : ℝ) :
    HasDerivAt (fun t => Real.exp (K*t) * Z k n c t z)
      ((K + ‖Y z‖ ^ 2 / 4) * (Real.exp (K*u) * Z k n c u z)) u := by
  have h₁ := ((hasDerivAt_id' u).const_mul K).exp
  have h₂ := ((((hasDerivAt_id' u).div_const 4).const_sub c).neg.mul_const (‖Y z‖ ^ 2)).exp
  unfold Z
  convert! h₁.fun_mul (h₂.const_mul (orderWeight k n z)) using 1
  simp only [Pi.neg_apply]
  ring

/-- The integrated equation absorbs the speed and contracts the coefficient
of the order-`n` bound for differences. -/
theorem damping_integral {k : Kernel} {n : ℕ} {c C B D P t : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D) (hP : 0 ≤ P) (ht : 0 ≤ t)
    (z : Phase) {F : ℝ → ℝ}
    (hf : ∀ u ∈ Icc 0 t, |F u| ≤
      C * (D * Real.exp (dampingRate C * u) + B) * P * QWeight k n c u z) :
    |∫ u in Icc 0 t, F u| ≤
      (D + B) / 2 * Real.exp (dampingRate C * t) * P * Z k n c t z := by
  let K := dampingRate C
  let E := fun u => Real.exp (K * u) * Z k n c u z
  let G := fun u => (K + ‖Y z‖ ^ 2 / 4) * E u
  have hK := damping_nonneg hC
  have hE (u : ℝ) : 0 < E u := mul_pos (Real.exp_pos _) (Z_pos ..)
  have hG : Continuous G := by unfold G E Z; fun_prop
  have hprim : (∫ u in Icc 0 t, G u) ≤ E t := by
    have hd : ∀ u ∈ uIcc 0 t, HasDerivAt E (G u) u := fun u _ => damping_primitive k n c K z u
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
    have h₃ : QWeight k n c u z ≤ (1 + ‖Y z‖) * Z k n c u z :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) (pairWeight_le _))
        (Z_pos ..).le
    rw [Real.norm_eq_abs]
    refine (hf u hu).trans ?_
    have h₄ := QWeight_nonneg k n c u z
    have h₅ : 0 ≤ C * ((D+B) * Real.exp (K*u)) * P := by positivity
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hC) hP)
      h₃ h₄ h₅).trans ?_
    calc
      _ = C * (1 + ‖Y z‖) * ((D+B) * P * E u) := by unfold E; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (absorb_speed C ‖Y z‖)
        (mul_nonneg (by positivity) (hE _).le)).trans_eq (by unfold G K L; ring)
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

end BoltzmannBlowup.Regular
