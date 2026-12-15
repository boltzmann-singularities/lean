module

public import BoltzmannBlowup.Torus.Global.LocalPlane

/-!
# The plane estimate for `W_*` away from the focus (§3.1)

For `0 ≤ t ≤ S < 1` the signed time `s = τ t = 1 - t` lies in `[1 - S, 1]`, and the plane
estimate `eq:plane` (2.4) for `W_* = H + P_*` holds with exponent `7/3 = 1 + 4/3` (`planeStar_plane`).
The lattice part is the argument of `localPlane_plane_late` (anisotropic lattice Gaussian sums
around the image plane), with the ball cutoff weakened by the factor `(1 - S)²` so that
the lattice sum stays uniform as `s` decreases to `1 - S`; the radial part is
`R^{-13/3} · R²`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

private theorem one_le_br_q (u : Vel) : 1 ≤ bracket u :=
  Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖u‖])

private theorem one_le_log_br_q (u : Vel) : 1 ≤ Real.log (Real.exp 1 + bracket u) := by
  have := one_le_br_q u
  rw [Real.le_log_iff_exp_le (by positivity)]
  linarith

private theorem B_le_br_q (u : Vel) : B u ≤ 1 / bracket u ^ 3 := by
  have hb := one_le_br_q u
  have hdeg : degree κ = ((3 : ℕ) : ℝ) := by simp [degree, κ, Kernel.constant]
  unfold B profile
  rw [hdeg, Real.rpow_natCast]
  apply one_div_le_one_div_of_le (by positivity)
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (one_le_log_br_q u) (by norm_num))

private theorem br_le_D_q (u : Vel) : bracket u ^ ((2 : ℝ) / 3) ≤ D u := by
  have hw : widthExponent κ = 2 / 3 := by simp [widthExponent, κ, Kernel.constant]
  unfold D width
  rw [hw]
  exact le_mul_of_one_le_right (by have := one_le_br_q u; positivity)
    (Real.one_le_rpow (one_le_log_br_q u) (by norm_num))

/-- On the shell `Σ_R`, `W_* ≤ R^{-3} θ(R^{4/3}/4, x + τ u) + R^{-13/3}`. -/
theorem planeStar_shell_Wstar {R : ℝ} (hR : 0 < R) (t : ℝ) (x : Vel) {u : Vel} (hu : u ∈ shell R) :
    ENNReal.ofReal (Wstar t x u) ≤
      ENNReal.ofReal (1 / R ^ 3) * gaussSum (R ^ ((4 : ℝ) / 3) / 4) (x + τ t • u) +
        ENNReal.ofReal (R ^ (-(13 / 3 : ℝ))) := by
  have hB : B u ≤ 1 / R ^ 3 := (B_le_br_q u).trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ hR.le hu.1 3))
  have hD : R ^ ((4 : ℝ) / 3) / 4 ≤ D u ^ 2 / 4 := by
    have h1 : R ^ ((2 : ℝ) / 3) ≤ D u :=
      (Real.rpow_le_rpow hR.le hu.1 (by norm_num)).trans (br_le_D_q u)
    have h2 : R ^ ((4 : ℝ) / 3) = (R ^ ((2 : ℝ) / 3)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]; norm_num
    rw [h2]
    gcongr
  have hP : Pstar u ≤ R ^ (-(13 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hR hu.1 (by norm_num)
  have hP0 : 0 ≤ Pstar u := Real.rpow_nonneg (bracket_pos u).le _
  rw [Wstar, ENNReal.ofReal_add (H_pos t x u).le hP0]
  refine add_le_add ?_ (ENNReal.ofReal_le_ofReal hP)
  rw [H_eq_theta, ENNReal.ofReal_mul (B_pos u).le, ofReal_theta (D_sq_div_pos u)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hB) (gaussSum_anti hD _)

/-- Pythagoras across a unit normal: `|v + λn|² - ⟨n, v + λn⟩² = |v|² - ⟨n,v⟩²`. -/
private theorem tangential_shift_q {n : Vel} (hn : ‖n‖ = 1) (v : Vel) (l : ℝ) :
    ‖v + l • n‖ ^ 2 - ⟪n, v + l • n⟫ ^ 2 = ‖v‖ ^ 2 - ⟪n, v⟫ ^ 2 := by
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  rw [norm_add_sq_real, inner_add_right, inner_smul_right, inner_smul_right, hnn, norm_smul,
    Real.norm_eq_abs, hn, real_inner_comm v n, mul_one, mul_one, sq_abs]
  ring

private theorem star_arith {s σ R : ℝ} (hs : 0 < s) (hσ : 0 < σ) (hR : 1 ≤ R) :
    1 / R ^ 3 * (Real.exp 1 * (2 * π / (R ^ ((4 : ℝ) / 3) / 4 * s ^ 2) *
      (Real.exp 3 * (π * (2 / (σ ^ 2 / (4 * R ^ 2) / (4 * s ^ 2))) *
        (16 * π) ^ ((1 : ℝ) / 2))))) =
      256 * π ^ 2 * Real.exp 1 * Real.exp 3 * (16 * π) ^ ((1 : ℝ) / 2) / σ ^ 2 *
        R ^ (-(7 / 3 : ℝ)) := by
  have hR0 : 0 < R := by linarith
  have h43 : 0 < R ^ ((4 : ℝ) / 3) := by positivity
  have hsplit : R ^ (-(7 / 3 : ℝ)) = (R ^ ((4 : ℝ) / 3))⁻¹ * R⁻¹ := by
    rw [show (-(7 / 3 : ℝ)) = -(4 / 3 : ℝ) + -1 by norm_num, Real.rpow_add hR0,
      Real.rpow_neg hR0.le, Real.rpow_neg hR0.le, Real.rpow_one]
  rw [hsplit]
  field_simp
  ring

/-- The plane estimate (2.4) for `W_*` with `δ = 4/3`, away from the focus. -/
theorem planeStar_plane : ∀ S < 1, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) S, ∀ (x p : Vel) (R : ℝ),
    1 ≤ R → ∀ L : Submodule ℝ Vel, Module.finrank ℝ L = 2 →
      ∫⁻ y : L, (shell R).indicator (fun u => ENNReal.ofReal (Wstar t x u)) (p + y) ≤
        ENNReal.ofReal (C * R ^ (-(7 / 3 : ℝ))) := by
  intro S hS1
  set σ := 1 - S with hσ_def
  have hσ : 0 < σ := by rw [hσ_def]; linarith
  set CL := 256 * π ^ 2 * Real.exp 1 * Real.exp 3 * (16 * π) ^ ((1 : ℝ) / 2) / σ ^ 2
  have hCL : 0 < CL := by positivity
  refine ⟨CL + 4 * π * Real.exp 1, by positivity, ?_⟩
  intro t ht x p R hR S' hS
  have hR0 : 0 < R := by linarith
  set s := τ t with hs_def
  have hσs : σ ≤ s := by simp only [hs_def, τ, hσ_def]; linarith [ht.2]
  have hs1 : s ≤ 1 := by simp only [hs_def, τ]; linarith [ht.1]
  have hs : 0 < s := hσ.trans_le hσs
  have hs0 : s ≠ 0 := hs.ne'
  have hσ1 : σ ^ 2 ≤ 1 := by nlinarith
  have hσs2 : σ ^ 2 ≤ s ^ 2 := by nlinarith
  set ι := S'.subtypeₗᵢ
  set c := R ^ ((4 : ℝ) / 3) / 4 with hc_def
  have hR43 : 1 ≤ R ^ ((4 : ℝ) / 3) := Real.one_le_rpow hR (by norm_num)
  have hc4 : 1 / 4 ≤ c := by rw [hc_def]; linarith
  set G : Vel → ℝ≥0∞ := fun u => gaussSum c (x + s • u)
  have hG : Measurable G := (gaussSum_measurable c).comp (by fun_prop)
  set bl := Metric.ball (0 : Vel) (2 * R)
  have hdim : ((Module.finrank ℝ S' : ℕ) : ℝ) / 2 = 1 := by rw [hS]; norm_num
  -- reduction to a ball
  have hstep : ∫⁻ y : S', (shell R).indicator (fun u => ENNReal.ofReal (Wstar t x u)) (p + y) ≤
      ENNReal.ofReal (1 / R ^ 3) * (∫⁻ y : S', bl.indicator G (p + ι y)) +
      ENNReal.ofReal (R ^ (-(13 / 3 : ℝ))) *
        (∫⁻ y : S', bl.indicator (fun _ => (1 : ℝ≥0∞)) (p + ι y)) := by
    calc _ ≤ ∫⁻ y : S', (ENNReal.ofReal (1 / R ^ 3) * bl.indicator G (p + ι y) +
          ENNReal.ofReal (R ^ (-(13 / 3 : ℝ))) *
            bl.indicator (fun _ => (1 : ℝ≥0∞)) (p + ι y)) := by
          refine lintegral_mono fun y => ?_
          by_cases hy : p + (y : Vel) ∈ shell R
          · have hb : p + ι y ∈ bl := shell_subset_ball R hy
            rw [indicator_of_mem hy, indicator_of_mem hb, indicator_of_mem hb, mul_one]
            exact planeStar_shell_Wstar hR0 t x hy
          · rw [indicator_of_notMem hy]; exact bot_le
      _ = _ := by
          have hm : Measurable fun y : S' =>
              ENNReal.ofReal (1 / R ^ 3) * bl.indicator G (p + ι y) :=
            measurable_const.mul ((hG.indicator measurableSet_ball).comp (by fun_prop))
          rw [lintegral_add_left hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- the radial part
  have hP : ENNReal.ofReal (R ^ (-(13 / 3 : ℝ))) *
      (∫⁻ y : S', bl.indicator (fun _ => (1 : ℝ≥0∞)) (p + ι y)) ≤
      ENNReal.ofReal (4 * π * Real.exp 1 * R ^ (-(7 / 3 : ℝ))) := by
    calc _ ≤ ENNReal.ofReal (R ^ (-(13 / 3 : ℝ))) *
          ENNReal.ofReal (Real.exp 1 * (4 * π * R ^ 2) ^ ((Module.finrank ℝ S' : ℝ) / 2)) := by
          gcongr; exact counting_lintegral_ball_le ι p hR0
      _ = ENNReal.ofReal (4 * π * Real.exp 1 * R ^ (-(7 / 3 : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity), hdim, Real.rpow_one]
          congr 1
          have : R ^ (-(7 / 3 : ℝ)) = R ^ (-(13 / 3 : ℝ)) * R ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hR0]; congr 1; push_cast; ring
          rw [this]; ring
  -- a unit normal of the plane
  have hfin : Module.finrank ℝ S'ᗮ = 1 := by
    have := S'.finrank_add_finrank_orthogonal
    rw [hS, finrank_euclideanSpace, Fintype.card_fin] at this
    omega
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ S'ᗮ, v ≠ 0 :=
    (Submodule.ne_bot_iff _).mp fun h => by rw [h, finrank_bot] at hfin; exact zero_ne_one hfin
  set n : Vel := (‖v‖⁻¹ : ℝ) • v
  have hn : ‖n‖ = 1 := norm_smul_inv_norm hv0
  have hnS : ∀ y ∈ S', ⟪n, y⟫ = 0 := fun y hy => by
    simp only [n, inner_smul_left, Submodule.inner_left_of_mem_orthogonal hy hv, mul_zero]
  -- the lattice part
  set a := σ ^ 2 / (4 * R ^ 2) with ha_def
  have ha : 0 < a := by positivity
  have haσ : a ≤ σ ^ 2 / 4 := by
    rw [ha_def]; apply div_le_div_of_nonneg_left (by positivity) (by norm_num); nlinarith
  have ha1 : a ≤ 1 / (4 * R ^ 2) := by
    rw [ha_def]; exact div_le_div_of_nonneg_right hσ1 (by positivity)
  have hab : a ≤ c * s ^ 2 := by nlinarith
  set Bk : Lattice → Vel := fun k => s⁻¹ • (lat k - x - s • p)
  have hvec : ∀ (k : Lattice) (y : S'), x + s • (p + ι y) - lat k = s • (ι y - Bk k) := by
    intro k y
    simp only [Bk, smul_sub, smul_inv_smul₀ hs0, smul_add]
    abel
  have hnorm : ∀ (k : Lattice) (y : S'),
      c * ‖x + s • (p + ι y) - lat k‖ ^ 2 = c * s ^ 2 * ‖ι y - Bk k‖ ^ 2 := by
    intro k y
    rw [hvec, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  set β := a / (4 * s ^ 2) with hβ_def
  have hβ : 0 < β := by positivity
  have hβ1 : β ≤ 1 / 16 := by
    rw [hβ_def, div_le_iff₀ (by positivity)]; nlinarith
  set q : Vel := x + (s * ⟪n, p⟫) • n
  have hexp : ∀ k : Lattice, β * ‖q - lat k‖ ^ 2 + 1 / 8 * ⟪n, q - lat k⟫ ^ 2 ≤
      a / 4 * (‖-p - Bk k‖ ^ 2 - ⟪n, -p - Bk k⟫ ^ 2) + c * s ^ 2 * ⟪n, Bk k⟫ ^ 2 := by
    intro k
    set u := x - lat k
    have h1 : -p - Bk k = s⁻¹ • u := by
      simp only [Bk, u, smul_sub, smul_smul, inv_mul_cancel₀ hs0, one_smul]
      abel
    have h2 : Bk k = -p - s⁻¹ • u := by rw [← h1]; abel
    have h3 : q - lat k = u + (s * ⟪n, p⟫) • n := by simp only [q, u]; abel
    have h4 := tangential_shift_q hn u (s * ⟪n, p⟫)
    rw [← h3] at h4
    have h5 : ⟪n, q - lat k⟫ = ⟪n, u⟫ + s * ⟪n, p⟫ := by
      rw [h3, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]; ring
    have h6 : ‖-p - Bk k‖ ^ 2 - ⟪n, -p - Bk k⟫ ^ 2 = (s⁻¹) ^ 2 * (‖u‖ ^ 2 - ⟪n, u⟫ ^ 2) := by
      rw [h1, norm_smul, inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]; ring
    have h7 : s ^ 2 * ⟪n, Bk k⟫ ^ 2 = (⟪n, u⟫ + s * ⟪n, p⟫) ^ 2 := by
      rw [h2, inner_sub_right, inner_neg_right, inner_smul_right]
      field_simp
      ring
    have h8 : a / 4 * ((s⁻¹) ^ 2 * (‖u‖ ^ 2 - ⟪n, u⟫ ^ 2)) = β * (‖u‖ ^ 2 - ⟪n, u⟫ ^ 2) := by
      rw [hβ_def]; field_simp
    rw [h6, h8, mul_assoc, h7, ← h5]
    have h9 : ‖q - lat k‖ ^ 2 = (‖u‖ ^ 2 - ⟪n, u⟫ ^ 2) + ⟪n, q - lat k⟫ ^ 2 := by linarith
    rw [h9]
    have hc8 : 1 / 8 ≤ c := by linarith
    nlinarith [sq_nonneg ⟪n, q - lat k⟫]
  set F : Lattice → S' → ℝ≥0∞ := fun k y => ENNReal.ofReal
    (Real.exp (-(a * ‖(y : Vel) - (-p)‖ ^ 2)) * Real.exp (-(c * s ^ 2 * ‖(y : Vel) - Bk k‖ ^ 2)))
  have hF : ∀ k, AEMeasurable (F k) := fun k =>
    (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable
  have hlat : ∫⁻ y : S', bl.indicator G (p + ι y) ≤ ENNReal.ofReal (Real.exp 1) *
      (ENNReal.ofReal (2 * π / (c * s ^ 2)) *
        ENNReal.ofReal (Real.exp 3 * (π * (2 / β) * (16 * π) ^ ((1 : ℝ) / 2)))) := by
    calc _ ≤ ∫⁻ y : S', ENNReal.ofReal (Real.exp 1) * ∑' k : Lattice, F k y := by
          refine lintegral_mono fun y => ?_
          by_cases hy : p + ι y ∈ bl
          · rw [indicator_of_mem hy]
            rw [mem_ball_zero_iff] at hy
            have h1 : 1 ≤ Real.exp 1 * Real.exp (-(a * ‖p + ι y‖ ^ 2)) := by
              rw [← Real.exp_add]
              have h1 : ‖p + ι y‖ ^ 2 < (2 * R) ^ 2 :=
                pow_lt_pow_left₀ hy (norm_nonneg _) two_ne_zero
              have h2 : 1 / (4 * R ^ 2) * ‖p + ι y‖ ^ 2 ≤ 1 := by
                rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; nlinarith
              have h3 : a * ‖p + ι y‖ ^ 2 ≤ 1 / (4 * R ^ 2) * ‖p + ι y‖ ^ 2 :=
                mul_le_mul_of_nonneg_right ha1 (sq_nonneg _)
              exact Real.one_le_exp_iff.mpr (by linarith)
            calc G (p + ι y)
                ≤ ENNReal.ofReal (Real.exp 1 * Real.exp (-(a * ‖p + ι y‖ ^ 2))) *
                    G (p + ι y) := by
                  conv_lhs => rw [← one_mul (G _)]
                  gcongr
                  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1
              _ = _ := by
                  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
                  simp only [G, gaussSum]
                  rw [← ENNReal.tsum_mul_left]
                  congr 2; funext k
                  simp only [F]
                  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hnorm, sub_neg_eq_add,
                    add_comm p (ι y)]
                  rfl
          · simp [indicator_of_notMem hy]
      _ = ENNReal.ofReal (Real.exp 1) * ∑' k : Lattice, ∫⁻ y : S', F k y := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum hF]
      _ ≤ ENNReal.ofReal (Real.exp 1) * ∑' k : Lattice, ENNReal.ofReal (2 * π / (c * s ^ 2)) *
          ENNReal.ofReal (Real.exp (-(β * ‖q - lat k‖ ^ 2 + 1 / 8 * ⟪n, q - lat k⟫ ^ 2))) := by
          gcongr with k
          refine (localPlane_two_gauss S' hS hn hnS ha hab (-p) (Bk k)).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr ?_) (by positivity))
          linarith [hexp k]
      _ = ENNReal.ofReal (Real.exp 1) * (ENNReal.ofReal (2 * π / (c * s ^ 2)) *
          ∑' k : Lattice, ENNReal.ofReal
            (Real.exp (-(β * ‖q - lat k‖ ^ 2 + 1 / 8 * ⟪n, q - lat k⟫ ^ 2)))) := by
          rw [ENNReal.tsum_mul_left]
      _ ≤ _ := by
          gcongr
          exact localPlane_aniso_sum hn hβ (by linarith) q
  have hH : ENNReal.ofReal (1 / R ^ 3) * (∫⁻ y : S', bl.indicator G (p + ι y)) ≤
      ENNReal.ofReal (CL * R ^ (-(7 / 3 : ℝ))) := by
    refine le_trans (mul_le_mul' le_rfl hlat) ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    rw [hc_def, hβ_def, ha_def]
    exact star_arith hs hσ hR
  calc _ ≤ _ := hstep
    _ ≤ _ := add_le_add hH hP
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end BoltzmannBlowup.Torus
