module

public import BoltzmannBlowup.Fluid.Regular.Differences
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Uniform finite difference bounds for the Maxwellian kernel

For the regular gas of `sec:regular`, mixed differences of the square
root Maxwellian in relative collision coordinates are bounded by a common
integrable velocity tail. The constants may depend on the order of
differentiation but are uniform over the choice of increments.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric
open BoltzmannBlowup.Regular (diff diff_add diff_const_mul mixed_mvt)

namespace BoltzmannBlowup.Fluid.Regular

/-- A nonnegative bound for each of a finite number of orders can be
replaced by a common bound. -/
theorem finite_bound {P : ℕ → ℝ → Prop} {n : ℕ}
    (hm : ∀ i, Monotone (P i))
    (h : ∀ i < n, ∃ C : ℝ, 0 ≤ C ∧ P i C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i < n, P i C := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨A,hA,ha⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨B,hB,hb⟩ := h n (by omega)
    refine ⟨A+B,add_nonneg hA hB,fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
    · exact hm i (le_add_of_nonneg_right hB) (ha i hi)
    · exact hm i (le_add_of_nonneg_left hA) hb

/-- Integrable velocity tail used to dominate the collision kernel. -/
def tail (v : Vel) : ℝ := ((1+‖v‖)^4)⁻¹

/-- Positivity of the dominating tail. -/
theorem tail_pos (v : Vel) : 0 < tail v := by unfold tail; positivity

/-- The tail is normalised by its maximum value. -/
theorem tail_le_one (v : Vel) : tail v ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))

/-- Integrability of the dominating tail in three velocity dimensions. -/
theorem integrable_tail : Integrable tail := by
  have h := integrable_one_add_norm (μ := (volume : Measure Vel)) (r := 4)
    (by norm_num [Vel])
  have he (v : Vel) : (1 + ‖v‖)^(-(4:ℝ)) = tail v := by
    rw [Real.rpow_neg (by positivity),Real.rpow_ofNat,tail]
  simpa only [he] using h

private theorem tail_shift_bound {n : ℕ} {z w : Phase} {C D : ℝ}
    (hD : 0 ≤ D) (h : (1 + ‖w.2‖)^4 * D ≤ C)
    (hd : dist z w ≤ 2 * n) :
    D ≤ (1+2*(n:ℝ))^4 * C * tail z.2 := by
  have h₂ : dist z.2 w.2 ≤ 2*n := by
    rw [dist_eq_norm] at hd ⊢
    exact (norm_snd_le (z-w)).trans hd
  have h₃ : 1 + ‖z.2‖ ≤ (1 + 2 * (n:ℝ)) * (1 + ‖w.2‖) := by
    nlinarith [norm_le_norm_add_const_of_dist_le h₂, norm_nonneg w.2]
  rw [tail,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm D]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₃ 4) hD).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Uniform mixed difference bound for the equilibrium kernel on a ball
containing every translated point from the discrete product rule. -/
theorem equilibrium_difference (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : List Phase, Short l → l.length ≤ n →
      ∀ z s : Phase, ‖s‖ ≤ (n:ℝ) →
        |diff equilibrium l (z+s)| ≤ C * tail z.2 * steps l := by
  obtain ⟨A,hA,h⟩ := finite_bound (n := n+1)
    (P := fun i B => ∀ z : Phase, (1+‖z.2‖)^4 * ‖iteratedFDeriv ℝ i equilibrium z‖ ≤ B)
    (fun _ _ _ hab ha z => (ha z).trans hab) (fun i _ => equilibrium_derivative_bound i 4)
  refine ⟨(1+2*(n:ℝ))^4*A,by positivity,fun l hl hn z s hs => ?_⟩
  rw [← Real.norm_eq_abs,← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
  refine mixed_mvt equilibrium_smooth l hl (z+s) 0 ?_
  intro w hw
  rw [Nat.zero_add]
  refine tail_shift_bound (norm_nonneg _) (h _ (Nat.lt_succ_of_le hn) w) ?_
  rw [mem_closedBall,dist_comm] at hw
  have hs' : dist z (z+s) ≤ (n:ℝ) := by simpa only [dist_self_add_right] using hs
  exact (dist_triangle z (z+s) w).trans ((add_le_add hs' (hw.trans
    (Nat.cast_le.mpr hn : (l.length:ℝ) ≤ n))).trans_eq (by ring))

/-- Uniform mixed difference estimates on the initial material field. -/
theorem DataCore.start_difference {ε : ℝ} {d : Gas} (hp : DataCore ε d) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ parameters ε, ∀ l : List Phase,
      Short l → l.length = n → ∀ z, |diff (start ε (d a)) l z| ≤ C * steps l := by
  obtain ⟨A,hA,ha⟩ := equilibrium_difference n
  obtain ⟨B,hB,hb⟩ := hp.decay n 0
  refine ⟨A + |ε| * B,by positivity,fun a h l hl hn z => ?_⟩
  have h₁ : |diff equilibrium l z| ≤ A * steps l := by
    have hh := ha l hl hn.le z 0 (by simp)
    rw [add_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA
      (tail_le_one _)) (steps_nonneg _))
  have h₂ : |diff (Function.uncurry (d a)) l z| ≤ B * steps l := by
    rw [← Real.norm_eq_abs,← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
    exact mixed_mvt (hp.smooth a h) l hl z 0
      (fun w _ => by rw [Nat.zero_add, hn]; simpa only [pow_zero,one_mul] using hb a h w)
  change |diff (fun y => equilibrium y + ε * Function.uncurry (d a) y) l z| ≤ _
  rw [diff_add,diff_const_mul,add_mul,mul_assoc |ε|]
  refine (abs_add_le _ _).trans (add_le_add h₁ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)

/-- Initial difference bound for the Maxwellian lower preparation. -/
theorem Prepared.start_difference {ε : ℝ} {d : Gas} (hp : Prepared ε d) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ parameters ε, ∀ l : List Phase,
      Short l → l.length = n → ∀ z, |diff (start ε (d a)) l z| ≤ C * steps l :=
  hp.core.start_difference n

end BoltzmannBlowup.Fluid.Regular
