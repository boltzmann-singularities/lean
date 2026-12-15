module

public import BoltzmannBlowup.Torus.Regularity.PlaneStar
public import BoltzmannBlowup.Torus.Regularity.OrderZero

/-!
# Weighted shell sums for the counting tail (§3.2, `eq:dergain`)

Auxiliary bounds for `carleman_count_tail`:

* `countTail_weight`: `(2D(u)+1)⁸ ≲ ⟨u⟩^{65/12}` (`D⁸ = ⟨u⟩^{16/3} L^{1/3}`);
* `countTail_dyadic`: a dyadic summation of shell bounds `≲ R^{-a}` against the
  weight `⟨u⟩^β`, `β < a`;
* `countTail_shell_mass`: `∫_{Σ_R} W_* ≲_S R^{-4/3}` on `[0, S]`;
* `countTail_plane_weight`: `∫_{p + L} W_* ⟨·⟩^{9/4} ≲_S 1` on planes (from `planeStar_plane`);
* `countTail_moment`: `∫_{⟨u⟩ ≥ L} W_* ⟨u⟩^{7/6} ≲_S L^{-1/6}`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- `1 ≤ ⟨u⟩`. -/
theorem countTail_one_le_br (u : Vel) : 1 ≤ bracket u :=
  Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖u‖])

/-- `‖u‖ ≤ ⟨u⟩`. -/
theorem countTail_norm_le_br (u : Vel) : ‖u‖ ≤ bracket u :=
  Real.le_sqrt_of_sq_le (by linarith)

/-- `⟨u⟩ ≤ 1 + ‖u‖`. -/
theorem countTail_br_le (u : Vel) : bracket u ≤ 1 + ‖u‖ :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg u]⟩

/-- `W_* ≥ 0`. -/
theorem countTail_Wstar_nonneg (t : ℝ) (x u : Vel) : 0 ≤ Wstar t x u :=
  add_nonneg (H_pos t x u).le (Real.rpow_nonneg (bracket_pos u).le _)

/-- The weight bound `(2D(u)+1)⁸ ≤ c ⟨u⟩^{65/12}`. -/
theorem countTail_weight : ∃ c : ℝ, 0 < c ∧ ∀ u : Vel,
    (2 * D u + 1) ^ 8 ≤ c * bracket u ^ (65 / 12 : ℝ) := by
  set c := 4 * (Real.exp 1 + 1) ^ (1 / 4 : ℝ) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨(3 * c ^ (1 / 24 : ℝ)) ^ 8, by positivity, fun u => ?_⟩
  set b := bracket u with hb_def
  have hb : 1 ≤ b := countTail_one_le_br u
  have hb0 : 0 < b := by linarith
  have hlog : Real.log (Real.exp 1 + b) ≤ c * b ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_rpow_div (x := Real.exp 1 + b) (by positivity)
      (by norm_num : (0 : ℝ) < 1 / 4)
    have h2 : Real.exp 1 + b ≤ (Real.exp 1 + 1) * b := by nlinarith [Real.exp_pos 1]
    have h3 : (Real.exp 1 + b) ^ (1 / 4 : ℝ) ≤ ((Real.exp 1 + 1) * b) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    rw [Real.mul_rpow (by positivity) hb0.le] at h3
    calc _ ≤ _ := h1
      _ ≤ ((Real.exp 1 + 1) ^ (1 / 4 : ℝ) * b ^ (1 / 4 : ℝ)) / (1 / 4) := by gcongr
      _ = _ := by rw [hc]; ring
  have hlog1 : 0 ≤ Real.log (Real.exp 1 + b) :=
    Real.log_nonneg (by linarith [Real.add_one_le_exp 1])
  have hD : D u ≤ c ^ (1 / 24 : ℝ) * b ^ (65 / 96 : ℝ) := by
    have hw : widthExponent κ = 2 / 3 := by simp [widthExponent, κ, Kernel.constant]
    have hDe : D u = b ^ (2 / 3 : ℝ) * Real.log (Real.exp 1 + b) ^ (1 / 24 : ℝ) := by
      unfold D width; rw [hw]
    rw [hDe]
    have h4 : Real.log (Real.exp 1 + b) ^ (1 / 24 : ℝ) ≤ (c * b ^ (1 / 4 : ℝ)) ^ (1 / 24 : ℝ) :=
      Real.rpow_le_rpow hlog1 hlog (by norm_num)
    rw [Real.mul_rpow hc0.le (by positivity), ← Real.rpow_mul hb0.le] at h4
    calc _ ≤ b ^ (2 / 3 : ℝ) * (c ^ (1 / 24 : ℝ) * b ^ (1 / 4 * (1 / 24) : ℝ)) := by gcongr
      _ = _ := by
        rw [mul_left_comm, ← Real.rpow_add hb0]; norm_num
  have hD1 := one_le_D u
  have h5 : 2 * D u + 1 ≤ 3 * (c ^ (1 / 24 : ℝ) * b ^ (65 / 96 : ℝ)) := by linarith
  calc (2 * D u + 1) ^ 8 ≤ (3 * (c ^ (1 / 24 : ℝ) * b ^ (65 / 96 : ℝ))) ^ 8 := by
        gcongr
    _ = (3 * c ^ (1 / 24 : ℝ)) ^ 8 * b ^ (65 / 12 : ℝ) := by
        rw [← mul_assoc, mul_pow, ← Real.rpow_natCast (b ^ (65 / 96 : ℝ)) 8,
          ← Real.rpow_mul hb0.le]
        norm_num

/-- Dyadic summation: shell bounds `∫_{Σ_R} f ≤ C R^{-a}` for `R ≥ R₀` give
`∫_{⟨u⟩ ≥ R₀} f ⟨u⟩^β ≤ C 2^β R₀^{-(a-β)} / (1 - 2^{-(a-β)})` when `0 ≤ β < a`. -/
theorem countTail_dyadic {α : Type*} [MeasurableSpace α] {ν : Measure α} {φ : α → Vel}
    (hφ : Measurable φ) {f : Vel → ℝ} (hf : Measurable f) (hf0 : ∀ u, 0 ≤ f u)
    {C a β R₀ : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β) (hβa : β < a) (hR₀ : 1 ≤ R₀)
    (h : ∀ R, R₀ ≤ R → ∫⁻ y, (shell R).indicator (fun u => ENNReal.ofReal (f u)) (φ y) ∂ν ≤
      ENNReal.ofReal (C * R ^ (-a))) :
    ∫⁻ y, {u | R₀ ≤ bracket u}.indicator
        (fun u => ENNReal.ofReal (f u * bracket u ^ β)) (φ y) ∂ν ≤
      ENNReal.ofReal (C * 2 ^ β * (R₀ ^ (-(a - β)) / (1 - (2 : ℝ) ^ (-(a - β))))) := by
  have hR₀pos : 0 < R₀ := by linarith
  have hab : 0 < a - β := by linarith
  set g : Vel → ℝ≥0∞ := fun u => ENNReal.ofReal (f u * bracket u ^ β) with hg_def
  have hb : Continuous bracket := by unfold bracket; fun_prop
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp (hf.mul (hb.measurable.pow_const β))
  have hpt (u : Vel) : {u | R₀ ≤ bracket u}.indicator g u ≤
      ∑' n : ℕ, (shell ((2 : ℝ) ^ n * R₀)).indicator g u := by
    by_cases hu : R₀ ≤ bracket u
    · have hx : 1 ≤ bracket u / R₀ := by rw [one_le_div hR₀pos]; exact hu
      obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
      have hmem : u ∈ shell ((2 : ℝ) ^ n * R₀) := by
        constructor
        · rwa [le_div_iff₀ hR₀pos] at hn1
        · rw [div_lt_iff₀ hR₀pos, pow_succ] at hn2
          linarith
      rw [indicator_of_mem (show u ∈ {u : Vel | R₀ ≤ bracket u} from hu)]
      refine le_trans (le_of_eq ?_) (le_tsum _ n)
      rw [indicator_of_mem hmem]
    · rw [indicator_of_notMem (show u ∉ {u : Vel | R₀ ≤ bracket u} from hu)]
      exact bot_le
  have hshell (R : ℝ) (hR : R₀ ≤ R) : ∫⁻ y, (shell R).indicator g (φ y) ∂ν ≤
      ENNReal.ofReal (C * 2 ^ β * R ^ (-(a - β))) := by
    have hR0 : 0 < R := by linarith
    calc _ ≤ ∫⁻ y, ENNReal.ofReal ((2 * R) ^ β) *
          (shell R).indicator (fun u => ENNReal.ofReal (f u)) (φ y) ∂ν := by
          refine lintegral_mono fun y => ?_
          by_cases hy : φ y ∈ shell R
          · rw [indicator_of_mem hy, indicator_of_mem hy, ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (bracket_pos _).le hy.2.le hβ) (hf0 _)
          · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
      _ = ENNReal.ofReal ((2 * R) ^ β) *
          ∫⁻ y, (shell R).indicator (fun u => ENNReal.ofReal (f u)) (φ y) ∂ν :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((2 * R) ^ β) * ENNReal.ofReal (C * R ^ (-a)) := by
          gcongr; exact h R hR
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.mul_rpow (by norm_num) hR0.le, show -(a - β) = β + -a by ring,
            Real.rpow_add hR0]
          ring
  have hmeas (n : ℕ) : AEMeasurable (fun y => (shell ((2 : ℝ) ^ n * R₀)).indicator g (φ y)) ν :=
    ((hgm.indicator (shell_measurable _)).comp hφ).aemeasurable
  have hsum := dyadic_tail hab hR₀pos
  have hterm (n : ℕ) : 0 ≤ C * 2 ^ β * ((2 : ℝ) ^ n * R₀) ^ (-(a - β)) := by positivity
  calc _ ≤ ∫⁻ y, ∑' n : ℕ, (shell ((2 : ℝ) ^ n * R₀)).indicator g (φ y) ∂ν :=
        lintegral_mono fun y => hpt _
    _ = ∑' n : ℕ, ∫⁻ y, (shell ((2 : ℝ) ^ n * R₀)).indicator g (φ y) ∂ν := lintegral_tsum hmeas
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (C * 2 ^ β * ((2 : ℝ) ^ n * R₀) ^ (-(a - β))) :=
        CompleteLattice.summable.tsum_le_tsum (fun n =>
          hshell _ (le_mul_of_one_le_left hR₀pos.le (one_le_pow₀ (by norm_num))))
          CompleteLattice.summable
    _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hterm ((hsum.mul_left (C * 2 ^ β)).summable),
          (hsum.mul_left (C * 2 ^ β)).tsum_eq]

private theorem countTail_mass_arith {σ s R : ℝ} (hσ : 0 < σ) (hs : 0 < s) (hR : 0 < R) :
    1 / R ^ 3 * (Real.exp 1 * (2 * π / (R ^ ((4 : ℝ) / 3) / 4 * s ^ 2)) ^ ((3 : ℝ) / 2) *
      (Real.exp 3 * (2 * π / (σ ^ 2 / (4 * R ^ 2) / (4 * s ^ 2))) ^ ((3 : ℝ) / 2))) =
      Real.exp 1 * Real.exp 3 * (256 * π ^ 2 / σ ^ 2) ^ ((3 : ℝ) / 2) * R ^ (-(2 : ℝ)) := by
  have h43 : 0 < R ^ ((4 : ℝ) / 3) := by positivity
  have h23 : 0 < R ^ ((2 : ℝ) / 3) := by positivity
  have hprod : 2 * π / (R ^ ((4 : ℝ) / 3) / 4 * s ^ 2) * (2 * π / (σ ^ 2 / (4 * R ^ 2) / (4 * s ^ 2)))
      = 256 * π ^ 2 / σ ^ 2 * R ^ ((2 : ℝ) / 3) := by
    have : R ^ ((2 : ℝ) / 3) * R ^ ((4 : ℝ) / 3) = R ^ 2 := by
      rw [← Real.rpow_add hR, ← Real.rpow_natCast]; norm_num
    rw [← this]
    field_simp
    ring
  have hR23 : (R ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) = R := by
    rw [← Real.rpow_mul hR.le]; norm_num
  have hR2 : R ^ (-(2 : ℝ)) = 1 / R ^ 2 := by
    rw [Real.rpow_neg hR.le, one_div]; norm_cast
  calc _ = 1 / R ^ 3 * (Real.exp 1 * Real.exp 3 *
        ((2 * π / (R ^ ((4 : ℝ) / 3) / 4 * s ^ 2)) *
          (2 * π / (σ ^ 2 / (4 * R ^ 2) / (4 * s ^ 2)))) ^ ((3 : ℝ) / 2)) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]; ring
    _ = _ := by
        rw [hprod, Real.mul_rpow (by positivity) (by positivity), hR23, hR2]
        field_simp

/-- The `W_*`-mass of the shell `Σ_R` is `≲_S R^{-4/3}` on `[0, S]`. -/
theorem countTail_shell_mass : ∀ S < 1, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) S, ∀ (x : Vel) (R : ℝ),
    1 ≤ R → ∫⁻ u, (shell R).indicator (fun u => ENNReal.ofReal (Wstar t x u)) u ≤
      ENNReal.ofReal (C * R ^ (-(4 / 3 : ℝ))) := by
  intro S hS1
  set σ := 1 - S with hσ_def
  have hσ : 0 < σ := by rw [hσ_def]; linarith
  set CH := Real.exp 1 * Real.exp 3 * (256 * π ^ 2 / σ ^ 2) ^ ((3 : ℝ) / 2)
  set CP := Real.exp 1 * (4 * π) ^ ((3 : ℝ) / 2)
  have hCH : 0 < CH := by positivity
  have hCP : 0 < CP := by positivity
  refine ⟨CH + CP, by positivity, ?_⟩
  intro t ht x R hR
  have hR0 : 0 < R := by linarith
  set s := τ t with hs_def
  have hσs : σ ≤ s := by simp only [hs_def, τ, hσ_def]; linarith [ht.2]
  have hs : 0 < s := hσ.trans_le hσs
  set ι : Vel →ₗᵢ[ℝ] Vel := LinearIsometry.id
  have hι : ∀ w : Vel, (0 : Vel) + ι w = w := fun w => by simp [ι]
  set c := R ^ ((4 : ℝ) / 3) / 4 with hc_def
  have hR43 : 1 ≤ R ^ ((4 : ℝ) / 3) := Real.one_le_rpow hR (by norm_num)
  have hc4 : 1 / 4 ≤ c := by rw [hc_def]; linarith
  set G : Vel → ℝ≥0∞ := fun u => gaussSum c (x + s • u)
  have hG : Measurable G := (gaussSum_measurable c).comp (by fun_prop)
  set bl := Metric.ball (0 : Vel) (2 * R)
  have hdim : ((Module.finrank ℝ Vel : ℕ) : ℝ) / 2 = 3 / 2 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num
  have hstep : ∫⁻ u, (shell R).indicator (fun u => ENNReal.ofReal (Wstar t x u)) u ≤
      ENNReal.ofReal (1 / R ^ 3) * (∫⁻ u, bl.indicator G ((0 : Vel) + ι u)) +
      ENNReal.ofReal (R ^ (-(13 / 3 : ℝ))) *
        (∫⁻ u, bl.indicator (fun _ => (1 : ℝ≥0∞)) ((0 : Vel) + ι u)) := by
    calc _ ≤ ∫⁻ u, (ENNReal.ofReal (1 / R ^ 3) * bl.indicator G ((0 : Vel) + ι u) +
          ENNReal.ofReal (R ^ (-(13 / 3 : ℝ))) *
            bl.indicator (fun _ => (1 : ℝ≥0∞)) ((0 : Vel) + ι u)) := by
          refine lintegral_mono fun u => ?_
          rw [hι]
          by_cases hu : u ∈ shell R
          · have hb : u ∈ bl := shell_subset_ball R hu
            rw [indicator_of_mem hu, indicator_of_mem hb, indicator_of_mem hb, mul_one]
            exact planeStar_shell_Wstar hR0 t x hu
          · rw [indicator_of_notMem hu]; exact bot_le
      _ = _ := by
          have hm : Measurable fun u : Vel =>
              ENNReal.ofReal (1 / R ^ 3) * bl.indicator G ((0 : Vel) + ι u) :=
            measurable_const.mul ((hG.indicator measurableSet_ball).comp (by fun_prop))
          rw [lintegral_add_left hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  set m := σ ^ 2 / (4 * R ^ 2) with hm_def
  have hm : 0 < m := by positivity
  have hσ1 : σ ^ 2 ≤ 1 := by
    have : σ ≤ 1 := by rw [hσ_def]; linarith [ht.1, ht.2]
    nlinarith
  have hmσ : m ≤ σ ^ 2 / 4 := by
    rw [hm_def]; apply div_le_div_of_nonneg_left (by positivity) (by norm_num); nlinarith
  have hm1 : m ≤ 1 / (4 * R ^ 2) := by
    rw [hm_def]; exact div_le_div_of_nonneg_right hσ1 (by positivity)
  have hσs2 : σ ^ 2 ≤ s ^ 2 := by nlinarith
  have hm2 : m ≤ c * s ^ 2 := by nlinarith
  have hβ1 : m / (4 * s ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hlat : ∫⁻ u, bl.indicator G ((0 : Vel) + ι u) ≤
      ENNReal.ofReal (Real.exp 1 * (2 * π / (c * s ^ 2)) ^ ((3 : ℝ) / 2)) *
        ENNReal.ofReal (Real.exp 3 * (2 * π / (m / (4 * s ^ 2))) ^ ((3 : ℝ) / 2)) := by
    refine (counting_lintegral_ball_gaussSum ι 0 x hR0 (by positivity) hs.ne' hm hm1 hm2).trans ?_
    rw [hdim]
    gcongr
    exact gaussSum_le_small (by positivity) hβ1 x
  have hball : ∫⁻ u, bl.indicator (fun _ => (1 : ℝ≥0∞)) ((0 : Vel) + ι u) ≤
      ENNReal.ofReal (Real.exp 1 * (4 * π * R ^ 2) ^ ((3 : ℝ) / 2)) := by
    have := counting_lintegral_ball_le ι 0 hR0
    rwa [hdim] at this
  have hHpart : ENNReal.ofReal (1 / R ^ 3) * (∫⁻ u, bl.indicator G ((0 : Vel) + ι u)) ≤
      ENNReal.ofReal (CH * R ^ (-(2 : ℝ))) := by
    refine (mul_le_mul_right hlat _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hc_def, hm_def, ← countTail_mass_arith hσ hs hR0]
  have hPpart : ENNReal.ofReal (R ^ (-(13 / 3 : ℝ))) *
      (∫⁻ u, bl.indicator (fun _ => (1 : ℝ≥0∞)) ((0 : Vel) + ι u)) ≤
      ENNReal.ofReal (CP * R ^ (-(4 / 3 : ℝ))) := by
    refine (mul_le_mul_right hball _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h1 : (4 * π * R ^ 2) ^ ((3 : ℝ) / 2) = (4 * π) ^ ((3 : ℝ) / 2) * R ^ (3 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]; norm_num
    have h2 : R ^ (-(13 / 3 : ℝ)) * R ^ (3 : ℝ) = R ^ (-(4 / 3 : ℝ)) := by
      rw [← Real.rpow_add hR0]; norm_num
    rw [h1, ← h2]
    simp only [CP]
    ring
  have hRle : R ^ (-(2 : ℝ)) ≤ R ^ (-(4 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  calc _ ≤ _ := hstep
    _ ≤ ENNReal.ofReal (CH * R ^ (-(2 : ℝ))) + ENNReal.ofReal (CP * R ^ (-(4 / 3 : ℝ))) :=
        add_le_add hHpart hPpart
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_le_mul_of_nonneg_left hRle hCH.le]

/-- The plane integral of `W_* ⟨·⟩^{9/4}` is bounded on `[0, S]`, `S < 1`. -/
theorem countTail_plane_weight : ∀ S < 1, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) S, ∀ (x p : Vel)
    (L : Submodule ℝ Vel), Module.finrank ℝ L = 2 →
      ∫⁻ y : L, ENNReal.ofReal (Wstar t x (p + y) * bracket (p + y) ^ (9 / 4 : ℝ)) ≤
        ENNReal.ofReal C := by
  intro S hS
  obtain ⟨C, hC, hpl⟩ := planeStar_plane S hS
  have hq : 0 < 1 - (2 : ℝ) ^ (-(7 / 3 - 9 / 4 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  refine ⟨C * 2 ^ (9 / 4 : ℝ) * ((1 : ℝ) ^ (-(7 / 3 - 9 / 4 : ℝ)) /
    (1 - (2 : ℝ) ^ (-(7 / 3 - 9 / 4 : ℝ)))), by positivity, ?_⟩
  intro t ht x p L hL
  have key := countTail_dyadic (ν := volume) (φ := fun y : L => p + (y : Vel)) (by fun_prop)
    (jetEst_Wstar_slice_measurable t x) (countTail_Wstar_nonneg t x) hC.le
    (by norm_num : (0 : ℝ) ≤ 9 / 4) (by norm_num : (9 / 4 : ℝ) < 7 / 3) le_rfl
    (fun R hR => hpl t ht x p R hR L hL)
  refine le_trans (le_of_eq ?_) key
  refine lintegral_congr fun y => ?_
  rw [indicator_of_mem (show p + (y : Vel) ∈ {u : Vel | 1 ≤ bracket u} from countTail_one_le_br _)]

/-- The tail moment `∫_{⟨u⟩ ≥ L} W_* ⟨u⟩^{7/6} ≲_S L^{-1/6}` on `[0, S]`, `S < 1`. -/
theorem countTail_moment : ∀ S < 1, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) S, ∀ (x : Vel) (L : ℝ),
    1 ≤ L → ∫⁻ u, {u : Vel | L ≤ bracket u}.indicator
        (fun u => ENNReal.ofReal (Wstar t x u * bracket u ^ (7 / 6 : ℝ))) u ≤
      ENNReal.ofReal (C * L ^ (-(1 / 6 : ℝ))) := by
  intro S hS
  obtain ⟨C, hC, hm⟩ := countTail_shell_mass S hS
  have hq : 0 < 1 - (2 : ℝ) ^ (-(4 / 3 - 7 / 6 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  refine ⟨C * 2 ^ (7 / 6 : ℝ) / (1 - (2 : ℝ) ^ (-(4 / 3 - 7 / 6 : ℝ))), by positivity, ?_⟩
  intro t ht x L hL
  have key := countTail_dyadic (ν := volume) (φ := fun u : Vel => u) measurable_id
    (jetEst_Wstar_slice_measurable t x) (countTail_Wstar_nonneg t x) hC.le
    (by norm_num : (0 : ℝ) ≤ 7 / 6) (by norm_num : (7 / 6 : ℝ) < 4 / 3) hL
    (fun R hR => hm t ht x R (hL.trans hR))
  refine key.trans (le_of_eq ?_)
  congr 1
  rw [show (-(4 / 3 - 7 / 6 : ℝ)) = -(1 / 6) by norm_num]
  ring

end BoltzmannBlowup.Torus
