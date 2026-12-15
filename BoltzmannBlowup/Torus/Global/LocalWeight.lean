module

public import BoltzmannBlowup.Torus.Construction.Counting

/-!
# The density of the weight after time two

For the local extension of §5.1 (`sec:global`). For `t ≥ 2` the signed time
satisfies `|τ| ≥ 1`. The counting argument of `eq:count` (2.3) for large `|τ|`
(`Construction.Counting`, comparing the lattice Gaussian sum with the integral
over `ℝ³`) bounds the integral of `H` over the shell `Σ_R` by `C R⁻²`,
uniformly in `τ`. Summing over dyadic shells gives the density bound of
`eq:plane` (2.4) with `K = 1`: `∫ W(t,x,w) dw ≤ C` for all `t ≥ 2`
(`localSol_density_late`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real
open scoped ENNReal

namespace BoltzmannBlowup.Torus

private theorem localWeight_one_le_br (u : Vel) : 1 ≤ bracket u :=
  Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖u‖])

private theorem localWeight_one_le_log_br (u : Vel) : 1 ≤ Real.log (Real.exp 1 + bracket u) := by
  have := localWeight_one_le_br u
  rw [Real.le_log_iff_exp_le (by positivity)]
  linarith

private theorem localWeight_B_le_br (u : Vel) : B u ≤ 1 / bracket u ^ 3 := by
  have hb := localWeight_one_le_br u
  have hdeg : degree κ = ((3 : ℕ) : ℝ) := by simp [degree, κ, Kernel.constant]
  unfold B profile
  rw [hdeg, Real.rpow_natCast]
  apply one_div_le_one_div_of_le (by positivity)
  exact le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow (localWeight_one_le_log_br u) (by norm_num))

private theorem localWeight_br_le_D (u : Vel) : bracket u ^ ((2 : ℝ) / 3) ≤ D u := by
  have hw : widthExponent κ = 2 / 3 := by simp [widthExponent, κ, Kernel.constant]
  unfold D width
  rw [hw]
  exact le_mul_of_one_le_right (by have := localWeight_one_le_br u; positivity)
    (Real.one_le_rpow (localWeight_one_le_log_br u) (by norm_num))

private theorem localWeight_shell_B {R : ℝ} (hR : 0 < R) {u : Vel} (hu : u ∈ shell R) :
    B u ≤ 1 / R ^ 3 :=
  (localWeight_B_le_br u).trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ hR.le hu.1 3))

private theorem localWeight_shell_D {R : ℝ} (hR : 0 < R) {u : Vel} (hu : u ∈ shell R) :
    R ^ ((4 : ℝ) / 3) / 4 ≤ D u ^ 2 / 4 := by
  have h1 : R ^ ((2 : ℝ) / 3) ≤ D u :=
    (Real.rpow_le_rpow hR.le hu.1 (by norm_num)).trans (localWeight_br_le_D u)
  have h2 : R ^ ((4 : ℝ) / 3) = (R ^ ((2 : ℝ) / 3)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]; norm_num
  rw [h2]
  gcongr

private theorem localWeight_shell_H {R : ℝ} (hR : 0 < R) (t : ℝ) (x : Vel) {u : Vel}
    (hu : u ∈ shell R) : ENNReal.ofReal (H t x u) ≤
      ENNReal.ofReal (1 / R ^ 3) * gaussSum (R ^ ((4 : ℝ) / 3) / 4) (x + τ t • u) := by
  rw [H_eq_theta, ENNReal.ofReal_mul (B_pos u).le, ofReal_theta (D_sq_div_pos u)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (localWeight_shell_B hR hu))
    (gaussSum_anti (localWeight_shell_D hR hu) _)

private theorem localWeight_space_big_arith {a R : ℝ} (ha : 0 < a) (hR : 1 ≤ R) :
    1 / R ^ 3 * ((Real.exp 1 * (2 * π / (R ^ ((4 : ℝ) / 3) / 4 * a ^ 2)) ^ ((3 : ℝ) / 2)) *
      (Real.exp 3 * (2 * π / (1 / (4 * R ^ 2) / (4 * a ^ 2))) ^ ((3 : ℝ) / 2))) =
      Real.exp 1 * Real.exp 3 * (256 * π ^ 2) ^ ((3 : ℝ) / 2) * R ^ (-(2 : ℝ)) := by
  have hR0 : 0 < R := by linarith
  have h43 : 0 < R ^ ((4 : ℝ) / 3) := by positivity
  have hprod : 2 * π / (R ^ ((4 : ℝ) / 3) / 4 * a ^ 2) * (2 * π / (1 / (4 * R ^ 2) / (4 * a ^ 2)))
      = 256 * π ^ 2 * R ^ ((2 : ℝ) / 3) := by
    have : R ^ ((2 : ℝ) / 3) * R ^ ((4 : ℝ) / 3) = R ^ 2 := by
      rw [← Real.rpow_add hR0, ← Real.rpow_natCast]; norm_num
    field_simp
    rw [← this]; ring
  have hR23 : (R ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) = R := by
    rw [← Real.rpow_mul hR0.le]; norm_num
  have hR2 : R ^ (-(2 : ℝ)) = 1 / R ^ 2 := by
    rw [Real.rpow_neg hR0.le, one_div]; norm_cast
  calc _ = 1 / R ^ 3 * (Real.exp 1 * Real.exp 3 *
        ((2 * π / (R ^ ((4 : ℝ) / 3) / 4 * a ^ 2)) *
          (2 * π / (1 / (4 * R ^ 2) / (4 * a ^ 2)))) ^ ((3 : ℝ) / 2)) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]; ring
    _ = _ := by
        rw [hprod, Real.mul_rpow (by positivity) (by positivity), hR23, hR2]
        field_simp

/-- Integral of `H` over one shell after time two. -/
private theorem localWeight_shell_lintegral {t : ℝ} (ht : 2 ≤ t) (x : Vel) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ w : Vel, (shell R).indicator
        (fun u => ENNReal.ofReal (1 / R ^ 3) * gaussSum (R ^ ((4 : ℝ) / 3) / 4) (x + τ t • u)) w ≤
      ENNReal.ofReal (Real.exp 1 * Real.exp 3 * (256 * π ^ 2) ^ ((3 : ℝ) / 2) *
        R ^ (-(1 / 3 : ℝ))) := by
  set C₂ := Real.exp 1 * Real.exp 3 * (256 * π ^ 2) ^ ((3 : ℝ) / 2)
  have hC₂ : 0 < C₂ := by positivity
  have hR0 : 0 < R := by linarith
  set s := τ t
  set a := |s|
  have ha1 : 1 ≤ a := by
    simp only [a, s, τ]
    rw [abs_of_nonpos (by linarith)]; linarith
  have ha0 : 0 < a := by linarith
  have hs0 : s ≠ 0 := abs_pos.mp ha0
  set c := R ^ ((4 : ℝ) / 3) / 4 with hc_def
  have hR43 : 1 ≤ R ^ ((4 : ℝ) / 3) := Real.one_le_rpow hR (by norm_num)
  set G : Vel → ℝ≥0∞ := fun u => gaussSum c (x + s • u)
  set bl := Metric.ball (0 : Vel) (2 * R)
  have hdim : ((Module.finrank ℝ Vel : ℕ) : ℝ) / 2 = 3 / 2 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num
  have hι : ∀ w : Vel, (0 : Vel) + (LinearIsometry.id : Vel →ₗᵢ[ℝ] Vel) w = w := fun w => by
    simp
  have hstep : ∫⁻ w : Vel, (shell R).indicator (fun u => ENNReal.ofReal (1 / R ^ 3) * G u) w ≤
      ENNReal.ofReal (1 / R ^ 3) * ∫⁻ w : Vel, bl.indicator G
        ((0 : Vel) + (LinearIsometry.id : Vel →ₗᵢ[ℝ] Vel) w) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w => ?_
    rw [hι]
    by_cases hw : w ∈ shell R
    · rw [indicator_of_mem hw, indicator_of_mem (shell_subset_ball R hw)]
    · rw [indicator_of_notMem hw]; exact bot_le
  refine hstep.trans ?_
  have haR : 1 ≤ a * R := by nlinarith
  have hs2 : s ^ 2 = a ^ 2 := (sq_abs s).symm
  have hm₂ : 1 / (4 * R ^ 2) ≤ c * s ^ 2 := by
    rw [hs2, hc_def, div_le_iff₀ (by positivity)]
    have : 1 ≤ (a * R) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hR43 (by positivity : (0 : ℝ) ≤ (a * R) ^ 2)]
  have hβ : 1 / (4 * R ^ 2) / (4 * s ^ 2) ≤ 1 := by
    rw [hs2, div_div, div_le_one (by positivity)]
    nlinarith
  calc _ ≤ ENNReal.ofReal (1 / R ^ 3) *
        (ENNReal.ofReal (Real.exp 1 * (2 * π / (c * s ^ 2)) ^ ((Module.finrank ℝ Vel : ℝ) / 2)) *
          gaussSum (1 / (4 * R ^ 2) / (4 * s ^ 2)) x) := by
        gcongr
        exact counting_lintegral_ball_gaussSum _ 0 x hR0 (by positivity) hs0 (by positivity)
          le_rfl hm₂
    _ ≤ ENNReal.ofReal (1 / R ^ 3) *
        (ENNReal.ofReal (Real.exp 1 * (2 * π / (c * s ^ 2)) ^ ((Module.finrank ℝ Vel : ℝ) / 2)) *
          ENNReal.ofReal (Real.exp 3 * (2 * π / (1 / (4 * R ^ 2) / (4 * s ^ 2))) ^
            ((3 : ℝ) / 2))) := by
        gcongr; exact gaussSum_le_small (by positivity) hβ x
    _ = ENNReal.ofReal (C₂ * R ^ (-(2 : ℝ))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hdim,
          hs2]
        congr 1
        rw [← localWeight_space_big_arith ha0 hR]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hR (by norm_num)) hC₂.le

private theorem localWeight_P_integrable : Integrable P := by
  have hi : Integrable (fun w : Vel => (1 + ‖w‖ ^ 2) ^ (-(3 + δ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by norm_num [δ, Vel])
  refine hi.congr (ae_of_all _ fun w => ?_)
  change (1 + ‖w‖ ^ 2) ^ (-(3 + δ) / 2) = Real.sqrt (1 + ‖w‖ ^ 2) ^ (-(3 + δ))
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  ring_nf

/-- (2.4) with `K = 1` after time two: the density of `W` is bounded uniformly in `t ≥ 2`. -/
theorem localSol_density_late : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t → ∀ x : Vel,
    ∫⁻ w, ENNReal.ofReal (W t x w) ≤ ENNReal.ofReal C := by
  set C₃ := Real.exp 1 * Real.exp 3 * (256 * π ^ 2) ^ ((3 : ℝ) / 2)
  have hC₃ : 0 < C₃ := by positivity
  set q : ℝ := (2 : ℝ) ^ (-(1 / 3 : ℝ))
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  set IP := ∫ w, P w
  have hIP : 0 ≤ IP := integral_nonneg fun w => (P_pos w).le
  have hinv : 0 < (1 - q)⁻¹ := inv_pos.mpr (sub_pos.mpr hq1)
  refine ⟨C₃ * (1 - q)⁻¹ + IP + 1, by positivity, ?_⟩
  intro t ht x
  set F : ℕ → Vel → ℝ≥0∞ := fun j => (shell ((2 : ℝ) ^ j)).indicator (fun u =>
    ENNReal.ofReal (1 / ((2 : ℝ) ^ j) ^ 3) *
      gaussSum (((2 : ℝ) ^ j) ^ ((4 : ℝ) / 3) / 4) (x + τ t • u))
  have hF : ∀ j, Measurable (F j) := fun j =>
    (measurable_const.mul ((gaussSum_measurable _).comp (by fun_prop))).indicator
      (shell_measurable _)
  have hPm : Measurable fun w => ENNReal.ofReal (P w) :=
    ENNReal.measurable_ofReal.comp P_continuous.measurable
  have hpt : ∀ w, ENNReal.ofReal (W t x w) ≤ (∑' j, F j w) + ENNReal.ofReal (P w) := by
    intro w
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (localWeight_one_le_br w) (one_lt_two : (1 : ℝ) < 2)
    have hw : w ∈ shell ((2 : ℝ) ^ j) := ⟨hj1, by rw [pow_succ] at hj2; linarith⟩
    rw [W, ENNReal.ofReal_add (H_pos t x w).le (P_pos w).le]
    gcongr
    refine le_trans ?_ (le_tsum (f := fun j => F j w) j)
    simp only [F, indicator_of_mem hw]
    exact localWeight_shell_H (by positivity) t x hw
  have hq : ∀ j : ℕ, ((2 : ℝ) ^ j) ^ (-(1 / 3 : ℝ)) = q ^ j := fun j => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  calc ∫⁻ w, ENNReal.ofReal (W t x w) ≤ ∫⁻ w, ((∑' j, F j w) + ENNReal.ofReal (P w)) :=
        lintegral_mono hpt
    _ = (∑' j, ∫⁻ w, F j w) + ENNReal.ofReal IP := by
        rw [lintegral_add_right _ hPm, lintegral_tsum fun j => (hF j).aemeasurable,
          ofReal_integral_eq_lintegral_ofReal localWeight_P_integrable
            (ae_of_all _ fun w => (P_pos w).le)]
    _ ≤ (∑' j : ℕ, ENNReal.ofReal (C₃ * q ^ j)) + ENNReal.ofReal IP := by
        gcongr with j
        rw [← hq j]
        exact localWeight_shell_lintegral ht x (one_le_pow₀ one_le_two)
    _ = ENNReal.ofReal (C₃ * (1 - q)⁻¹) + ENNReal.ofReal IP := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
          ((summable_geometric_of_lt_one hq0 hq1).mul_left _), tsum_mul_left,
          tsum_geometric_of_lt_one hq0 hq1]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) hIP]
        apply ENNReal.ofReal_le_ofReal
        linarith

end BoltzmannBlowup.Torus
