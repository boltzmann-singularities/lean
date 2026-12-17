module

public import BoltzmannSoft.Data.IntegralTest

/-!
# Divergent frequency for the free solution at the focus

Section 1.2, after `eq:datum` (1.2). Disjoint dyadic velocity shells
give a harmonic lower bound in `critical_tail`. For γ negative,
‖v‖^γ dominates the corresponding power of the bracket away from zero.
Thus `free_nonintegrable_at_focus` applies throughout the prescribed range.
-/

@[expose] public section

open MeasureTheory Metric

namespace BoltzmannSoft

/-- Three-dimensional Euclidean space for the dyadic velocity decomposition. -/
private abbrev Velocity3 := EuclideanSpace ℝ (Fin 3)

/-- The velocity shell with inner radius 2ⁿ and outer radius 2ⁿ⁺¹. -/
private noncomputable def dyadicShell (n : ℕ) : Set Velocity3 :=
  ball 0 ((2 : ℝ) ^ (n + 1)) \ ball 0 ((2 : ℝ) ^ n)

private theorem mem_dyadicShell {n : ℕ} {w : Velocity3} :
    w ∈ dyadicShell n ↔ ‖w‖ < (2 : ℝ) ^ (n + 1) ∧ (2 : ℝ) ^ n ≤ ‖w‖ := by
  simp only [dyadicShell, Set.mem_sdiff, mem_ball, dist_zero_right, not_lt]

private theorem dyadicShell_disjoint {m n : ℕ} (h : m < n) :
    Disjoint (dyadicShell m) (dyadicShell n) := by
  refine Set.disjoint_left.mpr fun w hw hw' => ?_
  have hp : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ n :=
    pow_le_pow_right₀ (by norm_num) h
  exact (not_lt_of_ge (hp.trans (mem_dyadicShell.mp hw').2)) (mem_dyadicShell.mp hw).1

private theorem dyadicShell_volume (n : ℕ) :
    volume.real (dyadicShell n) = 7 * (Real.pi * 4 / 3) * ((2 : ℝ) ^ n) ^ 3 := by
  have hsub : ball (0 : Velocity3) ((2 : ℝ) ^ n) ⊆ ball 0 ((2 : ℝ) ^ (n + 1)) :=
    ball_subset_ball (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
  have hvol (r : ℝ) (hr : 0 ≤ r) :
      volume.real (ball (0 : Velocity3) r) = r ^ 3 * (Real.pi * 4 / 3) := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity)]
  unfold dyadicShell
  have hfin : volume (ball (0 : Velocity3) ((2 : ℝ) ^ (n + 1))) ≠ ⊤ := by
    rw [EuclideanSpace.volume_ball_fin_three]
    finiteness
  rw [measureReal_sdiff hsub measurableSet_ball hfin, hvol ((2 : ℝ) ^ (n + 1)) (by positivity),
    hvol ((2 : ℝ) ^ n) (by positivity), pow_succ (2 : ℝ) n]
  ring

/-- A harmonic lower bound on dyadic shells prevents integrability. Values
inside the unit ball are unrestricted. No measurability assumption is needed. -/
theorem not_integrable_of_shell_lower {g : EuclideanSpace ℝ (Fin 3) → ℝ} {c : ℝ}
    (hc : 0 < c) (hg : ∀ n : ℕ, ∀ w : EuclideanSpace ℝ (Fin 3),
      (2 : ℝ) ^ n ≤ ‖w‖ → ‖w‖ < (2 : ℝ) ^ (n + 1) →
      c * ((n : ℝ) + 1)⁻¹ / ((2 : ℝ) ^ n) ^ 3 ≤ g w) : ¬ Integrable g := by
  intro hi
  have hm (n : ℕ) : MeasurableSet (dyadicShell n) :=
    measurableSet_ball.diff measurableSet_ball
  have hd : Pairwise (fun m n => Disjoint (dyadicShell m) (dyadicShell n)) := by
    intro m n h
    rcases lt_or_gt_of_ne h with hmn | hnm
    · exact dyadicShell_disjoint hmn
    · exact (dyadicShell_disjoint hnm).symm
  have hs : Summable (fun n => ∫ w in dyadicShell n, g w) :=
    (hasSum_integral_iUnion hm hd hi.integrableOn).summable
  let K : ℝ := 7 * (Real.pi * 4 / 3) * c
  have hK : 0 < K := by unfold K; positivity
  apply Real.not_summable_natCast_inv
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ (hs.div_const K)
  intro n
  simp only [Nat.cast_add, Nat.cast_one]
  apply (le_div_iff₀ hK).2
  calc
    ((n : ℝ) + 1)⁻¹ * K =
        ∫ _w in dyadicShell n, c * ((n : ℝ) + 1)⁻¹ / ((2 : ℝ) ^ n) ^ 3 := by
      rw [setIntegral_const, smul_eq_mul, dyadicShell_volume]
      unfold K
      field_simp
    _ ≤ ∫ w in dyadicShell n, g w := by
      refine setIntegral_mono_of_nonneg (fun _ _ => by positivity) ?_ hi.integrableOn
      intro w hw
      exact hg n w (mem_dyadicShell.mp hw).2 (mem_dyadicShell.mp hw).1

/-- The Japanese bracket on the ball of radius `2^(n+1)`. -/
theorem shell_bracket {n : ℕ} {w : Vel} (hu : ‖w‖ < (2 : ℝ) ^ (n + 1)) :
    0 < bracket w ∧ bracket w ≤ 4 * (2 : ℝ) ^ n := by
  have hR : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  rw [pow_succ] at hu
  unfold bracket
  refine ⟨Real.sqrt_pos.mpr (by positivity), Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  have h₁ := pow_le_pow_left₀ (norm_nonneg w) hu.le 2
  have h₂ := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hR 2
  nlinarith only [h₁, h₂]

/-- A uniform linear majorant in `n` for the logarithmic part of the
denominator on each shell. The exponent `9/10` can be decreased to any
smaller exponent in this estimate. -/
theorem shell_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : ℝ), 0 < x → x ≤ 4 * (2 : ℝ) ^ n →
      0 < Real.log (Real.exp 1 + x) ^ (9 / 10 : ℝ) ∧
        Real.log (Real.exp 1 + x) ^ (9 / 10 : ℝ) ≤ C * ((n : ℝ) + 1) := by
  have he := Real.exp_pos 1
  have h₀ : 1 ≤ Real.log (Real.exp 1 + 4) := by
    simpa only [Real.log_exp] using
      Real.log_le_log he (show Real.exp 1 ≤ Real.exp 1 + 4 by linarith)
  have h₂ := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  refine ⟨Real.log (Real.exp 1 + 4) + Real.log 2, by linarith, ?_⟩
  intro n x hx hxR
  have hR : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hl : 1 ≤ Real.log (Real.exp 1 + x) := by
    simpa only [Real.log_exp] using
      Real.log_le_log he (show Real.exp 1 ≤ Real.exp 1 + x by linarith)
  refine ⟨Real.rpow_pos_of_pos (by linarith) _, ?_⟩
  calc
    _ ≤ Real.log (Real.exp 1 + x) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    _ ≤ Real.log ((Real.exp 1 + 4) * (2 : ℝ) ^ n) := by
      rw [Real.rpow_one]
      apply Real.log_le_log (by positivity)
      linarith only [hxR, mul_le_mul_of_nonneg_left hR he.le]
    _ ≤ _ := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      linarith only [h₂, mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
        (show 0 ≤ Real.log (Real.exp 1 + 4) by linarith)]

/-- The cubic decay exactly cancels the scaling of three-dimensional
shell volume. The remaining factor dominates the harmonic sequence. -/
theorem shell_lower (k : Kernel) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (w : Vel),
      (2 : ℝ) ^ n ≤ ‖w‖ → ‖w‖ < (2 : ℝ) ^ (n + 1) →
        c * ((n : ℝ) + 1)⁻¹ / ((2 : ℝ) ^ n) ^ 3 ≤ speed k w * profile k w := by
  obtain ⟨C, hC, hlog⟩ := shell_log_bound
  refine ⟨(64 * C)⁻¹, by positivity, ?_⟩
  intro n w hl hu
  obtain ⟨hb, hbR⟩ := shell_bracket hu
  obtain ⟨hL, hLC⟩ := hlog n (bracket w) hb hbR
  have hd := mul_pos (Real.rpow_pos_of_pos hb (degree k)) hL
  have hr : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hl
  have hγ := Real.rpow_le_rpow_of_nonpos hr (norm_le_bracket w) k.nonpos
  have hp : bracket w ^ degree k ≤ (4 * (2 : ℝ) ^ n) ^ 3 * ‖w‖ ^ k.γ := by
    rw [degree, Real.rpow_add hb, Real.rpow_ofNat]
    exact mul_le_mul (pow_le_pow_left₀ hb.le hbR 3) hγ (Real.rpow_nonneg hb.le _) (by positivity)
  unfold profile
  rw [← mul_inv, div_eq_mul_inv, ← mul_inv, ← one_div, ← mul_div_assoc, mul_one,
    div_le_div_iff₀ (by positivity) hd, one_mul]
  refine (mul_le_mul hp hLC hL.le (by positivity)).trans ?_
  unfold speed
  exact le_of_eq (by ring)

/-- Critical decay of (1.2) prevents integrability at focus. -/
theorem critical_tail (k : Kernel) : ¬ Integrable (fun w => speed k w * profile k w) := by
  obtain ⟨c, hc, hs⟩ := shell_lower k
  exact not_integrable_of_shell_lower hc hs

/-- The free concentration of §1.1 makes the frequency integral divergent
on the focusing slice for every positive amplitude in (1.2). -/
theorem free_nonintegrable_at_focus (k : Kernel) {d : ℝ} (hd : 0 < d) :
    ¬ Integrable (fun w => speed k w * free k d 1 0 w) := by
  intro hi
  apply critical_tail k
  have he : (fun w => d⁻¹ * (speed k w * free k d 1 0 w)) =
      (fun w => speed k w * profile k w) := by
    funext w
    rw [free_at_one, mul_left_comm (speed k w) d, inv_mul_cancel_left₀ hd.ne']
  rw [← he]
  exact hi.const_mul _

end BoltzmannSoft
