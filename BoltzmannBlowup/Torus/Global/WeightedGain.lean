module

public import BoltzmannBlowup.Torus.Construction.GainBound

/-!
# Gain bounds for the weighted Gronwall bounds

The case analysis in Carleman's representation `eq:carl` (2.5) for §5.1
(`sec:global`). For `t ≥ 2`, up to a final time `T₁`, the plane estimate
`eq:plane` (2.4) holds with a constant depending on `T₁`
(`gronwall_plane_late`, the counting `eq:count` (2.3) with `1 ≤ |τ| ≤ T₁`).
For a non-negative velocity slice `g` with `g ≤ α ⟨u⟩⁻³` and `∫ g ≤ ρ`:

* `gronwall_gain_b`: `Q⁺(g,g)(v) ≲ α ρ ⟨v⟩⁻³`, by restricting by symmetry to
  `|z| ≥ |y|` and exchanging the two offsets;
* `gronwall_gain_W`: if moreover `g ≤ β W(t,x,·)` with `2 ≤ t ≤ T₁`, then
  `Q⁺(g,g)(v) ≲_{T₁} β (α + ρ) P(v)`, by ordering by speed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-! ### Elementary bracket facts -/

/-- `1 ≤ ⟨u⟩`. -/
theorem gronwall_one_le_br (u : Vel) : 1 ≤ bracket u :=
  Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖u‖])

/-- `0 < ⟨u⟩`. -/
theorem gronwall_br_pos (u : Vel) : 0 < bracket u := lt_of_lt_of_le one_pos (gronwall_one_le_br u)

/-- The bracket is `1`-Lipschitz: `⟨v⟩ ≤ ⟨v+z⟩ + |z|`. -/
private theorem gronwall_br_le_add (v z : Vel) : bracket v ≤ bracket (v + z) + ‖z‖ := by
  have h1 := bracket_sq v
  have h2 := bracket_sq (v + z)
  have hp : 0 ≤ bracket (v + z) := (gronwall_br_pos _).le
  have hn : ‖v + z‖ ≤ bracket (v + z) := Real.le_sqrt_of_sq_le (by linarith)
  have htri : ‖v‖ ≤ ‖v + z‖ + ‖z‖ := by
    have := norm_sub_le (v + z) z
    simpa using this
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  rw [h1]
  nlinarith [norm_nonneg z, norm_nonneg v, norm_nonneg (v + z), mul_le_mul_of_nonneg_left hn
    (norm_nonneg z)]

/-- `B(u) ≤ ⟨u⟩⁻³`. -/
theorem gronwall_B_le_br (u : Vel) : B u ≤ 1 / bracket u ^ 3 := by
  have hb := gronwall_one_le_br u
  have hl : 1 ≤ Real.log (Real.exp 1 + bracket u) := by
    rw [Real.le_log_iff_exp_le (by positivity)]; linarith
  have hdeg : degree κ = ((3 : ℕ) : ℝ) := by simp [degree, κ, Kernel.constant]
  unfold B profile
  rw [hdeg, Real.rpow_natCast]
  apply one_div_le_one_div_of_le (by positivity)
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hl (by norm_num))

/-- `⟨u⟩^{2/3} ≤ D(u)`. -/
private theorem gronwall_br_le_D (u : Vel) : bracket u ^ ((2 : ℝ) / 3) ≤ D u := by
  have hl : 1 ≤ Real.log (Real.exp 1 + bracket u) := by
    have := gronwall_one_le_br u
    rw [Real.le_log_iff_exp_le (by positivity)]; linarith
  have hw : widthExponent κ = 2 / 3 := by simp [widthExponent, κ, Kernel.constant]
  unfold D width
  rw [hw]
  exact le_mul_of_one_le_right (by have := gronwall_one_le_br u; positivity)
    (Real.one_le_rpow hl (by norm_num))

/-- `P(u) ≤ ⟨u⟩⁻³`. -/
private theorem gronwall_P_le_br (u : Vel) : P u ≤ 1 / bracket u ^ 3 := by
  unfold P
  calc bracket u ^ (-(3 + δ)) ≤ bracket u ^ (-(3 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (gronwall_one_le_br u) (by norm_num [δ])
    _ = 1 / bracket u ^ 3 := by rw [Real.rpow_neg (gronwall_br_pos u).le, one_div]; norm_cast

/-! ### Summing over dyadic shells -/

/-- A plane bound on every dyadic shell `Σ_R`, `R ≥ 1`, gives the bound on the
part above any threshold `r`. -/
private theorem gronwall_dyadic (S : Submodule ℝ Vel) (p : Vel) {w : Vel → ℝ≥0∞} (hw : Measurable w)
    {C e : ℝ} (hC : 0 ≤ C) (he : 0 < e)
    (hshell : ∀ R : ℝ, 1 ≤ R → ∫⁻ y : S, (shell R).indicator w (p + y) ≤ ENNReal.ofReal (C * R ^ (-e)))
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ y : S, {u : Vel | r ≤ bracket u}.indicator w (p + y) ≤
      ENNReal.ofReal (C / (1 - (2 : ℝ) ^ (-e)) * r ^ (-e)) := by
  have hq : 0 < 1 - (2 : ℝ) ^ (-e) := by
    rw [sub_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set R₀ := max 1 r with hR₀
  have hR₀1 : 1 ≤ R₀ := le_max_left _ _
  have hR₀pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀1
  have hpt (u : Vel) : {u : Vel | r ≤ bracket u}.indicator w u ≤
      ∑' n : ℕ, (shell ((2 : ℝ) ^ n * R₀)).indicator w u := by
    by_cases hu : r ≤ bracket u
    · have hb1 : 1 ≤ bracket u := gronwall_one_le_br u
      have hx : 1 ≤ bracket u / R₀ := by
        rw [one_le_div hR₀pos]; exact max_le hb1 hu
      obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
      have hmem : u ∈ shell ((2 : ℝ) ^ n * R₀) := by
        constructor
        · rwa [le_div_iff₀ hR₀pos] at hn1
        · rw [div_lt_iff₀ hR₀pos, pow_succ] at hn2
          linarith
      rw [indicator_of_mem (show u ∈ {u : Vel | r ≤ bracket u} from hu)]
      refine le_trans (le_of_eq ?_) (le_tsum _ n)
      rw [indicator_of_mem hmem]
    · rw [indicator_of_notMem (show u ∉ {u : Vel | r ≤ bracket u} from hu)]
      exact bot_le
  have hmeas (n : ℕ) : AEMeasurable (fun y : S =>
      (shell ((2 : ℝ) ^ n * R₀)).indicator w (p + y)) :=
    ((hw.indicator (shell_measurable _)).comp
      (measurable_const.add measurable_subtype_coe)).aemeasurable
  have hsum := dyadic_tail he hR₀pos
  have hterm (n : ℕ) : 0 ≤ C * ((2 : ℝ) ^ n * R₀) ^ (-e) := by positivity
  calc ∫⁻ y : S, {u : Vel | r ≤ bracket u}.indicator w (p + y)
      ≤ ∫⁻ y : S, ∑' n : ℕ, (shell ((2 : ℝ) ^ n * R₀)).indicator w (p + y) :=
        lintegral_mono fun y => hpt _
    _ = ∑' n : ℕ, ∫⁻ y : S, (shell ((2 : ℝ) ^ n * R₀)).indicator w (p + y) :=
        lintegral_tsum hmeas
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (C * ((2 : ℝ) ^ n * R₀) ^ (-e)) :=
        tsum_le_tsum (fun n => hshell _
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hR₀1))
    _ = ENNReal.ofReal (C * (R₀ ^ (-e) / (1 - (2 : ℝ) ^ (-e)))) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hterm ((hsum.mul_left C).summable),
          (hsum.mul_left C).tsum_eq]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hle : R₀ ^ (-e) ≤ r ^ (-e) :=
          Real.rpow_le_rpow_of_nonpos hr (le_max_right _ _) (by linarith)
        rw [show C / (1 - (2 : ℝ) ^ (-e)) * r ^ (-e) = C * (r ^ (-e) / (1 - (2 : ℝ) ^ (-e))) by ring]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle hq.le) hC

/-! ### Plane bound for `⟨u⟩⁻³` -/

/-- The weight `⟨u⟩⁻³` in `ℝ≥0∞`. -/
private def gronwall_bw (u : Vel) : ℝ≥0∞ := ENNReal.ofReal (1 / bracket u ^ 3)

/-- Measurability of `⟨u⟩⁻³`. -/
private theorem gronwall_bw_measurable : Measurable gronwall_bw := by
  unfold gronwall_bw bracket; fun_prop

/-- Plane bound for `⟨u⟩⁻³` above the threshold `r`: `≲ r⁻¹`. -/
private theorem gronwall_plane_bw : ∃ C : ℝ, 0 < C ∧ ∀ (p : Vel) (r : ℝ), 0 < r →
    ∀ S : Submodule ℝ Vel, Module.finrank ℝ S = 2 →
      ∫⁻ y : S, {u : Vel | r ≤ bracket u}.indicator gronwall_bw (p + y) ≤ ENNReal.ofReal (C / r) := by
  refine ⟨4 * π * Real.exp 1 / (1 - (2 : ℝ) ^ (-(1 : ℝ))), ?_, ?_⟩
  · have : (2 : ℝ) ^ (-(1 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    exact div_pos (by positivity) (by linarith)
  intro p r hr S hS
  have hdim : ((Module.finrank ℝ S : ℕ) : ℝ) / 2 = 1 := by rw [hS]; norm_num
  have h := gronwall_dyadic S p gronwall_bw_measurable (C := 4 * π * Real.exp 1) (e := 1) (by positivity)
    one_pos ?_ hr
  · refine h.trans (le_of_eq ?_)
    simp only [Real.rpow_neg_one, div_eq_mul_inv]
  intro R hR
  have hR0 : 0 < R := by linarith
  set ι := S.subtypeₗᵢ
  calc ∫⁻ y : S, (shell R).indicator gronwall_bw (p + y)
      ≤ ∫⁻ y : S, ENNReal.ofReal (1 / R ^ 3) *
          (Metric.ball (0 : Vel) (2 * R)).indicator (fun _ => (1 : ℝ≥0∞)) (p + ι y) := by
        refine lintegral_mono fun y => ?_
        by_cases hy : p + (y : Vel) ∈ shell R
        · have hb : p + ι y ∈ Metric.ball (0 : Vel) (2 * R) := shell_subset_ball R hy
          rw [indicator_of_mem hy, indicator_of_mem hb, mul_one]
          refine ENNReal.ofReal_le_ofReal ?_
          exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hR0.le hy.1 3)
        · rw [indicator_of_notMem hy]; exact bot_le
    _ ≤ ENNReal.ofReal (1 / R ^ 3) *
          ENNReal.ofReal (Real.exp 1 * (4 * π * R ^ 2) ^ ((Module.finrank ℝ S : ℝ) / 2)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact counting_lintegral_ball_le ι p hR0
    _ = ENNReal.ofReal (4 * π * Real.exp 1 * R ^ (-(1 : ℝ))) := by
        rw [← ENNReal.ofReal_mul (by positivity), hdim, Real.rpow_one, Real.rpow_neg_one]
        congr 1; field_simp

/-! ### The plane estimate after time two -/

private theorem late_arith {a R : ℝ} (ha : 0 < a) (hR : 1 ≤ R) :
    1 / R ^ 3 * ((Real.exp 1 * (2 * π / (R ^ ((4 : ℝ) / 3) / 4 * a ^ 2))) *
      (Real.exp 3 * (2 * π / (1 / (4 * R ^ 2) / (4 * a ^ 2))) ^ ((3 : ℝ) / 2))) =
      (8 * π * Real.exp 1 * (Real.exp 3 * (32 * π) ^ ((3 : ℝ) / 2))) * a *
        R ^ (-(4 / 3 : ℝ)) := by
  have hR0 : 0 < R := by linarith
  have h43 : 0 < R ^ ((4 : ℝ) / 3) := by positivity
  have h1 : 2 * π / (1 / (4 * R ^ 2) / (4 * a ^ 2)) = 32 * π * (a * R) ^ 2 := by
    field_simp; ring
  have h2 : (32 * π * (a * R) ^ 2) ^ ((3 : ℝ) / 2) = (32 * π) ^ ((3 : ℝ) / 2) * (a * R) ^ 3 := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [h1, h2, Real.rpow_neg hR0.le]
  field_simp; ring

/-- (2.4) for `d = 2` on `[2, T₁]`: `∫_{Π ∩ Σ_R} W ≲_{T₁} R^{-1-δ}`. -/
private theorem gronwall_plane_late (T₁ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (2 : ℝ) T₁, ∀ (x p : Vel) (R : ℝ),
    1 ≤ R → ∀ S : Submodule ℝ Vel, Module.finrank ℝ S = 2 →
      ∫⁻ y : S, (shell R).indicator (fun u => ENNReal.ofReal (W t x u)) (p + y) ≤
        ENNReal.ofReal (C * R ^ (-(1 + δ))) := by
  set C₁ := 8 * π * Real.exp 1 * (Real.exp 3 * (32 * π) ^ ((3 : ℝ) / 2))
  have hC₁ : 0 < C₁ := by positivity
  set amax := max 1 T₁
  refine ⟨C₁ * amax + 4 * π * Real.exp 1, by positivity, ?_⟩
  intro t ht x p R hR S hS
  have hR0 : 0 < R := by linarith
  set s := τ t with hs_def
  set a := |s| with ha_def
  have ha1 : 1 ≤ a := by
    rw [ha_def, hs_def, τ, abs_of_nonpos (by linarith [ht.1])]; linarith [ht.1]
  have hamax : a ≤ amax := by
    rw [ha_def, hs_def, τ, abs_of_nonpos (by linarith [ht.1])]
    exact (by linarith [ht.2] : -(1 - t) ≤ T₁).trans (le_max_right _ _)
  have ha0 : 0 < a := by linarith
  have hs0 : s ≠ 0 := abs_pos.mp ha0
  have hs2 : s ^ 2 = a ^ 2 := (sq_abs s).symm
  set ι := S.subtypeₗᵢ
  set c := R ^ ((4 : ℝ) / 3) / 4 with hc_def
  have hR43 : 1 ≤ R ^ ((4 : ℝ) / 3) := Real.one_le_rpow hR (by norm_num)
  set G : Vel → ℝ≥0∞ := fun u => gaussSum c (x + s • u)
  have hG : Measurable G := (gaussSum_measurable c).comp (by fun_prop)
  set bl := Metric.ball (0 : Vel) (2 * R)
  have hdim : ((Module.finrank ℝ S : ℕ) : ℝ) / 2 = 1 := by rw [hS]; norm_num
  have hstep : ∫⁻ y : S, (shell R).indicator (fun u => ENNReal.ofReal (W t x u)) (p + y) ≤
      ENNReal.ofReal (1 / R ^ 3) * (∫⁻ y : S, bl.indicator G (p + ι y)) +
      ENNReal.ofReal (R ^ (-(3 + δ))) *
        (∫⁻ y : S, bl.indicator (fun _ => (1 : ℝ≥0∞)) (p + ι y)) := by
    calc _ ≤ ∫⁻ y : S, (ENNReal.ofReal (1 / R ^ 3) * bl.indicator G (p + ι y) +
          ENNReal.ofReal (R ^ (-(3 + δ))) * bl.indicator (fun _ => (1 : ℝ≥0∞)) (p + ι y)) := by
          refine lintegral_mono fun y => ?_
          by_cases hy : p + (y : Vel) ∈ shell R
          · have hb : p + ι y ∈ bl := shell_subset_ball R hy
            rw [indicator_of_mem hy, indicator_of_mem hb, indicator_of_mem hb, mul_one]
            have hu := hy
            set u := p + (y : Vel)
            rw [W, ENNReal.ofReal_add (H_pos t x u).le (P_pos u).le]
            refine add_le_add ?_ ?_
            · rw [H_eq_theta, ENNReal.ofReal_mul (B_pos u).le, ofReal_theta (D_sq_div_pos u)]
              refine mul_le_mul' (ENNReal.ofReal_le_ofReal ((gronwall_B_le_br u).trans
                (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hR0.le hu.1 3))))
                (gaussSum_anti ?_ _)
              have h1 : R ^ ((2 : ℝ) / 3) ≤ D u :=
                (Real.rpow_le_rpow hR0.le hu.1 (by norm_num)).trans (gronwall_br_le_D u)
              have h2 : R ^ ((4 : ℝ) / 3) = (R ^ ((2 : ℝ) / 3)) ^ 2 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]; norm_num
              rw [hc_def, h2]
              gcongr
            · exact ENNReal.ofReal_le_ofReal
                (Real.rpow_le_rpow_of_nonpos hR0 hu.1 (by norm_num [δ]))
          · rw [indicator_of_notMem hy]; exact bot_le
      _ = _ := by
          have hm : Measurable fun y : S => ENNReal.ofReal (1 / R ^ 3) * bl.indicator G (p + ι y) :=
            measurable_const.mul ((hG.indicator measurableSet_ball).comp (by fun_prop))
          rw [lintegral_add_left hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hP : ENNReal.ofReal (R ^ (-(3 + δ))) *
      (∫⁻ y : S, bl.indicator (fun _ => (1 : ℝ≥0∞)) (p + ι y)) ≤
      ENNReal.ofReal (4 * π * Real.exp 1 * R ^ (-(1 + δ))) := by
    calc _ ≤ ENNReal.ofReal (R ^ (-(3 + δ))) *
          ENNReal.ofReal (Real.exp 1 * (4 * π * R ^ 2) ^ ((Module.finrank ℝ S : ℝ) / 2)) := by
          gcongr; exact counting_lintegral_ball_le ι p hR0
      _ = ENNReal.ofReal (4 * π * Real.exp 1 * R ^ (-(1 + δ))) := by
          rw [← ENNReal.ofReal_mul (by positivity), hdim, Real.rpow_one]
          congr 1
          have : R ^ (-(1 + δ)) = R ^ (-(3 + δ)) * R ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hR0]; congr 1; push_cast; ring
          rw [this]; ring
  have hm₂ : 1 / (4 * R ^ 2) ≤ c * s ^ 2 := by
    rw [hs2, hc_def]
    have hRR : 1 / (4 * R ^ 2) ≤ 1 / 4 := by
      apply one_div_le_one_div_of_le (by norm_num); nlinarith
    have : 1 ≤ a ^ 2 := by nlinarith
    nlinarith
  have hβ : 1 / (4 * R ^ 2) / (4 * s ^ 2) ≤ 1 := by
    rw [hs2, div_div, div_le_one (by positivity)]
    have : 1 ≤ a ^ 2 := by nlinarith
    nlinarith
  have hH : ENNReal.ofReal (1 / R ^ 3) * (∫⁻ y : S, bl.indicator G (p + ι y)) ≤
      ENNReal.ofReal (C₁ * amax * R ^ (-(1 + δ))) := by
    calc _ ≤ ENNReal.ofReal (1 / R ^ 3) *
          (ENNReal.ofReal (Real.exp 1 * (2 * π / (c * s ^ 2)) ^ ((Module.finrank ℝ S : ℝ) / 2)) *
            gaussSum (1 / (4 * R ^ 2) / (4 * s ^ 2)) x) := by
          gcongr
          exact counting_lintegral_ball_gaussSum ι p x hR0 (by positivity) hs0 (by positivity)
            le_rfl hm₂
      _ ≤ ENNReal.ofReal (1 / R ^ 3) *
          (ENNReal.ofReal (Real.exp 1 * (2 * π / (c * s ^ 2)) ^ ((Module.finrank ℝ S : ℝ) / 2)) *
            ENNReal.ofReal (Real.exp 3 * (2 * π / (1 / (4 * R ^ 2) / (4 * s ^ 2))) ^
              ((3 : ℝ) / 2))) := by
          gcongr; exact gaussSum_le_small (by positivity) hβ x
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hdim,
            Real.rpow_one, hs2]
          apply ENNReal.ofReal_le_ofReal
          rw [late_arith ha0 hR]
          have h1 : R ^ (-(4 / 3 : ℝ)) ≤ R ^ (-(1 + δ)) :=
            Real.rpow_le_rpow_of_exponent_le hR (by norm_num [δ])
          have h2 : 0 ≤ R ^ (-(4 / 3 : ℝ)) := by positivity
          calc C₁ * a * R ^ (-(4 / 3 : ℝ)) ≤ C₁ * amax * R ^ (-(4 / 3 : ℝ)) := by gcongr
            _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  calc _ ≤ _ := hstep
    _ ≤ _ := add_le_add hH hP
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- Summing `gronwall_plane_late` over dyadic shells above `r`. -/
private theorem gronwall_fast_late (T₁ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (2 : ℝ) T₁, ∀ (x p : Vel) (r : ℝ),
    0 < r → ∀ S : Submodule ℝ Vel, Module.finrank ℝ S = 2 →
      ∫⁻ y : S, {u : Vel | r ≤ bracket u}.indicator (fun u => ENNReal.ofReal (W t x u)) (p + y) ≤
        ENNReal.ofReal (C * r ^ (-(1 + δ))) := by
  obtain ⟨C, hC, hpl⟩ := gronwall_plane_late T₁
  have he : 0 < 1 + δ := by unfold δ; norm_num
  have hq : 0 < 1 - (2 : ℝ) ^ (-(1 + δ)) := by
    rw [sub_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨C / (1 - (2 : ℝ) ^ (-(1 + δ))), div_pos hC hq, ?_⟩
  intro t ht x p r hr S hS
  exact gronwall_dyadic S p (ENNReal.measurable_ofReal.comp (W_slice_measurable t x)) hC.le he
    (fun R hR => hpl t ht x p R hR S hS) hr

/-! ### Carleman bookkeeping -/

private theorem div_sqrt_le' {X : ℝ≥0∞} {z : ℝ} (hz : 0 < z) {s : ℝ} (hs : z ≤ s) :
    X / ENNReal.ofReal s ≤ X * ENNReal.ofReal (1 / z) := by
  rw [div_eq_mul_inv, one_div, ENNReal.ofReal_inv_of_pos hz]
  gcongr

private theorem sqrt_ge (z y : Vel) : ‖z‖ ≤ Real.sqrt (‖z‖ ^ 2 + ‖y‖ ^ 2) :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

/-- Integrating a bound `Φ z ≤ K g(v+z)` against the density bound. -/
private theorem gronwall_outer {g : Vel → ℝ} {ρ K : ℝ} (hK : 0 ≤ K)
    (hρ : ∫⁻ u, ENNReal.ofReal (g u) ≤ ENNReal.ofReal ρ) (v : Vel) {Φ : Vel → ℝ≥0∞}
    (h : ∀ z, Φ z ≤ ENNReal.ofReal K * ENNReal.ofReal (g (v + z))) :
    ∫⁻ z, Φ z ≤ ENNReal.ofReal (K * ρ) := by
  calc ∫⁻ z, Φ z ≤ ∫⁻ z, ENNReal.ofReal K * ENNReal.ofReal (g (v + z)) := lintegral_mono h
    _ = ENNReal.ofReal K * ∫⁻ z, ENNReal.ofReal (g z) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left_eq_self (fun z => ENNReal.ofReal (g z)) v]
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal ρ := by gcongr
    _ = _ := (ENNReal.ofReal_mul hK).symm

/-- Restricting the gain of identical inputs to a set of pairs and its mirror image. -/
private theorem gronwall_gain_split (v : Vel) {g : Vel → ℝ} {F : Vel → Vel → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F))
    (hle : ∀ a b, ENNReal.ofReal (g a) * ENNReal.ofReal (g b) ≤ F a b + F b a) (hg : ∀ u, 0 ≤ g u) :
    ∫⁻ p, ENNReal.ofReal (g (postV v p.1 p.2.val) * g (postW v p.1 p.2.val)) ∂collisionMeasure ≤
      2 * ∫⁻ p, F (postV v p.1 p.2.val) (postW v p.1 p.2.val) ∂collisionMeasure := by
  have hm : Measurable (fun p : CollisionSpace => F (postV v p.1 p.2.val) (postW v p.1 p.2.val)) := by
    refine hF.comp (show Measurable (fun p : CollisionSpace =>
      (postV v p.1 p.2.val, postW v p.1 p.2.val)) from ?_)
    unfold postW postV
    fun_prop
  calc _ ≤ ∫⁻ p, F (postV v p.1 p.2.val) (postW v p.1 p.2.val) +
          F (postW v p.1 p.2.val) (postV v p.1 p.2.val) ∂collisionMeasure := by
        refine lintegral_mono fun p => ?_
        rw [ENNReal.ofReal_mul (hg _)]
        exact hle _ _
    _ = _ := by
        have hs := lintegral_collision_swap v (fun a b => F b a)
        rw [lintegral_add_left hm, ← hs, two_mul]

/-! ### `Q⁺(g,g) ≲ α ρ ⟨v⟩⁻³` -/

/-- §5.1: for `0 ≤ g ≤ α⟨u⟩⁻³` with `∫ g ≤ ρ`, `Q⁺(g,g)(v) ≲ α ρ ⟨v⟩⁻³`. -/
theorem gronwall_gain_b : ∃ C : ℝ, 0 < C ∧ ∀ g : Vel → ℝ, Measurable g → (∀ u, 0 ≤ g u) →
    ∀ α ρ : ℝ, 0 ≤ α → 0 ≤ ρ → (∀ u, g u ≤ α / bracket u ^ 3) →
      (∫⁻ u, ENNReal.ofReal (g u) ≤ ENNReal.ofReal ρ) → ∀ v : Vel,
      ∫⁻ p, ENNReal.ofReal (g (postV v p.1 p.2.val) * g (postW v p.1 p.2.val))
        ∂collisionMeasure ≤ ENNReal.ofReal (C * α * ρ / bracket v ^ 3) := by
  obtain ⟨Cb, hCb, hpl⟩ := gronwall_plane_bw
  refine ⟨2 * (32 * Real.exp 1 + 8 * Cb / π), by positivity, ?_⟩
  intro g hgm hg α ρ hα hρ0 hgb hρ v
  have : Fact (Module.finrank ℝ Vel = 2 + 1) := ⟨by simp⟩
  set V := bracket v with hVdef
  have hV : 0 < V := gronwall_br_pos v
  have hbr : Continuous bracket := by unfold bracket; fun_prop
  set gg : Vel → Vel → ℝ≥0∞ := fun a b => ENNReal.ofReal (g a) * ENNReal.ofReal (g b)
  have hgg : Measurable (Function.uncurry gg) :=
    (ENNReal.measurable_ofReal.comp (hgm.comp measurable_fst)).mul
      (ENNReal.measurable_ofReal.comp (hgm.comp measurable_snd))
  set F₁ : Vel → Vel → ℝ≥0∞ := fun a b =>
    if V / 2 ≤ bracket b ∧ ‖b - v‖ ≤ ‖a - v‖ then gg a b else 0
  set F₂ : Vel → Vel → ℝ≥0∞ := fun a b => if bracket a < V / 2 then gg a b else 0
  have hF₁ : Measurable (Function.uncurry F₁) := by
    change Measurable (fun p : Vel × Vel =>
      if V / 2 ≤ bracket p.2 ∧ ‖p.2 - v‖ ≤ ‖p.1 - v‖ then gg p.1 p.2 else 0)
    refine Measurable.ite ?_ hgg measurable_const
    exact (measurableSet_le measurable_const (hbr.measurable.comp measurable_snd)).inter
      (measurableSet_le (f := fun p : Vel × Vel => ‖p.2 - v‖) (g := fun p : Vel × Vel => ‖p.1 - v‖)
        (by fun_prop) (by fun_prop))
  have hF₂ : Measurable (Function.uncurry F₂) := by
    change Measurable (fun p : Vel × Vel => if bracket p.1 < V / 2 then gg p.1 p.2 else 0)
    exact Measurable.ite (measurableSet_lt (hbr.measurable.comp measurable_fst) measurable_const)
      hgg measurable_const
  have hF : Measurable (Function.uncurry (fun a b => F₁ a b + F₂ a b)) := hF₁.add hF₂
  have hle : ∀ a b, gg a b ≤ (F₁ a b + F₂ a b) + (F₁ b a + F₂ b a) := by
    intro a b
    have hsym : gg b a = gg a b := mul_comm _ _
    by_cases ha : bracket a < V / 2
    · have e : F₂ a b = gg a b := ite_eq_left ha
      rw [e]; exact le_add_right (le_add_left le_rfl)
    by_cases hb : bracket b < V / 2
    · have e : F₂ b a = gg a b := (ite_eq_left hb).trans hsym
      rw [e]; exact le_add_left (le_add_left le_rfl)
    rw [not_lt] at ha hb
    by_cases hab : ‖b - v‖ ≤ ‖a - v‖
    · have e : F₁ a b = gg a b := ite_eq_left ⟨hb, hab⟩
      rw [e]; exact le_add_right (le_add_right le_rfl)
    · have e : F₁ b a = gg a b := (ite_eq_left ⟨ha, (not_le.mp hab).le⟩).trans hsym
      rw [e]; exact le_add_left (le_add_right le_rfl)
  have hdisc : ∀ z : Vel, z ≠ 0 → ∫⁻ y : (Submodule.span ℝ {z})ᗮ,
      (Metric.ball (0 : Vel) (2 * ‖z‖)).indicator (fun _ => (1 : ℝ≥0∞)) (0 + (y : Vel)) ≤
        ENNReal.ofReal (Real.exp 1 * (4 * π * ‖z‖ ^ 2)) := by
    intro z hz
    have h := counting_lintegral_ball_le ((Submodule.span ℝ {z})ᗮ).subtypeₗᵢ 0
      (norm_pos_iff.mpr hz)
    have hf : Module.finrank ℝ (Submodule.span ℝ {z})ᗮ = 2 :=
      Submodule.finrank_orthogonal_span_singleton hz
    rw [hf] at h
    simpa using h
  -- first part
  have h₁ : ∫⁻ p, F₁ (postV v p.1 p.2.val) (postW v p.1 p.2.val) ∂collisionMeasure ≤
      ENNReal.ofReal (32 * Real.exp 1 * α / V ^ 3 * ρ) := by
    rw [carleman v hF₁]
    refine gronwall_outer (by positivity) hρ v fun z => ?_
    by_cases hz : z = 0
    · simp [hz]
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
    calc _ ≤ ENNReal.ofReal (1 / (π * ‖z‖)) * ∫⁻ y : (Submodule.span ℝ {z})ᗮ,
          ENNReal.ofReal (g (v + z)) * ENNReal.ofReal (8 * α / V ^ 3) * ENNReal.ofReal (1 / ‖z‖) *
            (Metric.ball (0 : Vel) (2 * ‖z‖)).indicator (fun _ => (1 : ℝ≥0∞)) (0 + (y : Vel)) := by
          gcongr with y
          refine (div_sqrt_le' hz0 (sqrt_ge z y)).trans ?_
          simp only [F₁]
          split_ifs with hc
          · obtain ⟨hc1, hc2⟩ := hc
            simp only [add_sub_cancel_left] at hc2
            have hb : (0 : Vel) + (y : Vel) ∈ Metric.ball (0 : Vel) (2 * ‖z‖) := by
              rw [zero_add, mem_ball_zero_iff]; linarith
            rw [indicator_of_mem hb, mul_one]
            simp only [gg]
            gcongr
            refine (hgb _).trans ?_
            rw [div_le_div_iff₀ (pow_pos (gronwall_br_pos _) 3) (by positivity)]
            have h3 : (V / 2) ^ 3 ≤ bracket (v + y) ^ 3 := pow_le_pow_left₀ (by positivity) hc1 3
            nlinarith
          · rw [zero_mul]; exact bot_le
      _ ≤ ENNReal.ofReal (1 / (π * ‖z‖)) * (ENNReal.ofReal (g (v + z)) *
            ENNReal.ofReal (8 * α / V ^ 3) * ENNReal.ofReal (1 / ‖z‖) *
            ENNReal.ofReal (Real.exp 1 * (4 * π * ‖z‖ ^ 2))) := by
          rw [lintegral_const_mul' _ _ (by simp [ENNReal.mul_eq_top])]
          gcongr
          exact hdisc z hz
      _ = ENNReal.ofReal (g (v + z)) * (ENNReal.ofReal (1 / (π * ‖z‖)) *
            ENNReal.ofReal (8 * α / V ^ 3) * ENNReal.ofReal (1 / ‖z‖) *
            ENNReal.ofReal (Real.exp 1 * (4 * π * ‖z‖ ^ 2))) := by ring
      _ = ENNReal.ofReal (g (v + z)) * ENNReal.ofReal (1 / (π * ‖z‖) * (8 * α / V ^ 3) *
            (1 / ‖z‖) * (Real.exp 1 * (4 * π * ‖z‖ ^ 2))) := by
          rw [ENNReal.ofReal_mul (show 0 ≤ 1 / (π * ‖z‖) * (8 * α / V ^ 3) * (1 / ‖z‖) by
              positivity),
            ENNReal.ofReal_mul (show 0 ≤ 1 / (π * ‖z‖) * (8 * α / V ^ 3) by positivity),
            ENNReal.ofReal_mul (show 0 ≤ 1 / (π * ‖z‖) by positivity)]
      _ = _ := by
          rw [mul_comm]
          congr 2
          field_simp
          ring
  -- second part
  have h₂ : ∫⁻ p, F₂ (postV v p.1 p.2.val) (postW v p.1 p.2.val) ∂collisionMeasure ≤
      ENNReal.ofReal (8 * Cb * α / (π * V ^ 3) * ρ) := by
    rw [carleman v hF₂]
    refine gronwall_outer (by positivity) hρ v fun z => ?_
    by_cases hz : z = 0
    · simp [hz]
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
    by_cases hs : bracket (v + z) < V / 2
    · have hzV : V / 2 ≤ ‖z‖ := by have := gronwall_br_le_add v z; linarith
      set S := (Submodule.span ℝ {z})ᗮ
      calc _ ≤ ENNReal.ofReal (1 / (π * ‖z‖)) * ∫⁻ y : S,
            ENNReal.ofReal (g (v + z)) * ENNReal.ofReal (1 / ‖z‖) * ENNReal.ofReal α *
              {u : Vel | V / 2 ≤ bracket u}.indicator gronwall_bw (v + y) := by
            gcongr with y
            refine (div_sqrt_le' hz0 (sqrt_ge z y)).trans ?_
            simp only [F₂, ite_eq_left hs]
            have hy : ⟪z, (y : Vel)⟫ = 0 :=
              Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
            have hc := bracket_carleman v z y hy
            have hfast : V / 2 ≤ bracket (v + y) := by
              have h0 := (gronwall_br_pos (v + y)).le
              have h0' := (gronwall_br_pos (v + z)).le
              nlinarith
            rw [indicator_of_mem (show v + (y : Vel) ∈ {u : Vel | V / 2 ≤ bracket u} from hfast)]
            rw [mul_right_comm (ENNReal.ofReal (g (v + z))), mul_assoc _ (ENNReal.ofReal α)]
            gcongr
            rw [gronwall_bw, ← ENNReal.ofReal_mul hα]
            exact ENNReal.ofReal_le_ofReal ((hgb _).trans (le_of_eq (by ring)))
        _ ≤ ENNReal.ofReal (1 / (π * ‖z‖)) * (ENNReal.ofReal (g (v + z)) *
              ENNReal.ofReal (1 / ‖z‖) * ENNReal.ofReal α * ENNReal.ofReal (Cb / (V / 2))) := by
            rw [lintegral_const_mul' _ _ (by simp [ENNReal.mul_eq_top])]
            gcongr
            exact hpl v (V / 2) (by positivity) S (Submodule.finrank_orthogonal_span_singleton hz)
        _ = ENNReal.ofReal (g (v + z)) * (ENNReal.ofReal (1 / (π * ‖z‖)) *
              ENNReal.ofReal (1 / ‖z‖) * ENNReal.ofReal α * ENNReal.ofReal (Cb / (V / 2))) := by
            ring
        _ = ENNReal.ofReal (g (v + z)) * ENNReal.ofReal (1 / (π * ‖z‖) * (1 / ‖z‖) * α *
              (Cb / (V / 2))) := by
            rw [ENNReal.ofReal_mul (show 0 ≤ 1 / (π * ‖z‖) * (1 / ‖z‖) * α by positivity),
              ENNReal.ofReal_mul (show 0 ≤ 1 / (π * ‖z‖) * (1 / ‖z‖) by positivity),
              ENNReal.ofReal_mul (show 0 ≤ 1 / (π * ‖z‖) by positivity)]
        _ ≤ ENNReal.ofReal (g (v + z)) * ENNReal.ofReal (8 * Cb * α / (π * V ^ 3)) := by
            gcongr
            have hzz : 1 / ‖z‖ ^ 2 ≤ 4 / V ^ 2 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            have e1 : 1 / (π * ‖z‖) * (1 / ‖z‖) * α * (Cb / (V / 2)) =
                (1 / ‖z‖ ^ 2) * (2 * α * Cb / (π * V)) := by
              field_simp
            have e2 : 8 * Cb * α / (π * V ^ 3) = (4 / V ^ 2) * (2 * α * Cb / (π * V)) := by
              field_simp; ring
            rw [e1, e2]
            exact mul_le_mul_of_nonneg_right hzz (by positivity)
        _ = _ := mul_comm _ _
    · have h0 : ∀ y : (Submodule.span ℝ {z})ᗮ,
          F₂ (v + z) (v + y) / ENNReal.ofReal (Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2)) = 0 := by
        intro y; simp only [F₂, ite_eq_right hs, ENNReal.zero_div]
      simp only [h0, lintegral_zero, mul_zero]
      exact bot_le
  calc _ ≤ 2 * ∫⁻ p, (F₁ (postV v p.1 p.2.val) (postW v p.1 p.2.val) +
        F₂ (postV v p.1 p.2.val) (postW v p.1 p.2.val)) ∂collisionMeasure :=
        gronwall_gain_split v hF hle hg
    _ = 2 * (∫⁻ p, F₁ (postV v p.1 p.2.val) (postW v p.1 p.2.val) ∂collisionMeasure +
          ∫⁻ p, F₂ (postV v p.1 p.2.val) (postW v p.1 p.2.val) ∂collisionMeasure) := by
        congr 1
        refine lintegral_add_left (hF₁.comp (show Measurable (fun p : CollisionSpace =>
          (postV v p.1 p.2.val, postW v p.1 p.2.val)) from ?_)) _
        unfold postW postV
        fun_prop
    _ ≤ 2 * (ENNReal.ofReal (32 * Real.exp 1 * α / V ^ 3 * ρ) +
          ENNReal.ofReal (8 * Cb * α / (π * V ^ 3) * ρ)) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        field_simp

/-! ### The potential bound for `g` -/

private theorem inv_sq_measurable :
    Measurable fun z : Vel => ENNReal.ofReal (1 / ‖z‖ ^ 2) :=
  ENNReal.measurable_ofReal.comp (by fun_prop)

private theorem lintegral_ball_inv_sq {r : ℝ} (hr : 0 < r) :
    ∫⁻ z : Vel, (Metric.ball (0 : Vel) r).indicator (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)) z =
      ENNReal.ofReal r *
        ∫⁻ z : Vel, (Metric.ball (0 : Vel) 1).indicator (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)) z := by
  set f : Vel → ℝ≥0∞ := (Metric.ball (0 : Vel) 1).indicator fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)
  have hf : Measurable f := inv_sq_measurable.indicator measurableSet_ball
  have hpt : ∀ z : Vel, (Metric.ball (0 : Vel) r).indicator
      (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)) z = ENNReal.ofReal (r⁻¹ ^ 2) * f (r⁻¹ • z) := by
    intro z
    have hn : ‖r⁻¹ • z‖ = r⁻¹ * ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    have hiff : z ∈ Metric.ball (0 : Vel) r ↔ r⁻¹ • z ∈ Metric.ball (0 : Vel) 1 := by
      rw [mem_ball_zero_iff, mem_ball_zero_iff, hn, inv_mul_lt_one₀ hr]
    by_cases hz : z ∈ Metric.ball (0 : Vel) r
    · simp only [f]
      rw [indicator_of_mem hz, indicator_of_mem (hiff.mp hz), ← ENNReal.ofReal_mul (by positivity),
        hn]
      congr 1
      rw [mul_pow, one_div, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity),
        one_mul]
    · simp only [f]
      rw [indicator_of_notMem hz, indicator_of_notMem (fun h => hz (hiff.mpr h)), mul_zero]
  have hmap := Measure.map_addHaar_smul (volume : Measure Vel) (inv_ne_zero hr.ne')
  have hscale : ∫⁻ z : Vel, f (r⁻¹ • z) = ENNReal.ofReal |((r⁻¹) ^ 3)⁻¹| * ∫⁻ z, f z := by
    rw [← lintegral_map hf (measurable_const_smul _), hmap, lintegral_smul_measure,
      finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hscale, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  simp only [inv_pow, inv_inv]
  rw [abs_of_pos (by positivity)]
  field_simp

private theorem lintegral_ball_one_inv_sq_lt_top :
    ∫⁻ z : Vel, (Metric.ball (0 : Vel) 1).indicator (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)) z
      < ∞ := by
  have hint : IntegrableOn (fun z : Vel => 1 / ‖z‖ ^ 2) (Metric.ball (0 : Vel) 1) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := 2)
      (by rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num)
      (by rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num)
      (ae_of_all _ fun z => le_of_eq ?_)
      (by fun_prop : Measurable fun z : Vel => 1 / ‖z‖ ^ 2).aestronglyMeasurable
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul, Real.rpow_neg (norm_nonneg _),
      one_div]
    norm_cast
  rw [lintegral_indicator measurableSet_ball]
  exact hint.lintegral_lt_top

/-- `∫ g(v+z)|z|⁻² dz ≲ (α + ρ) ⟨v⟩⁻²` for `0 ≤ g ≤ α⟨u⟩⁻³`, `∫ g ≤ ρ`. -/
private theorem gronwall_potential : ∃ C : ℝ, 0 < C ∧ ∀ g : Vel → ℝ, Measurable g → (∀ u, 0 ≤ g u) →
    ∀ α ρ : ℝ, 0 ≤ α → 0 ≤ ρ → (∀ u, g u ≤ α / bracket u ^ 3) →
      (∫⁻ u, ENNReal.ofReal (g u) ≤ ENNReal.ofReal ρ) → ∀ v : Vel,
      ∫⁻ z, ENNReal.ofReal (g (v + z) / ‖z‖ ^ 2) ≤
        ENNReal.ofReal (C * (α + ρ) / bracket v ^ 2) := by
  set I₁ := (∫⁻ z : Vel, (Metric.ball (0 : Vel) 1).indicator
    (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)) z).toReal
  have hI₁ : 0 ≤ I₁ := ENNReal.toReal_nonneg
  have hI₁' : ENNReal.ofReal I₁ = ∫⁻ z : Vel, (Metric.ball (0 : Vel) 1).indicator
      (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)) z :=
    ENNReal.ofReal_toReal lintegral_ball_one_inv_sq_lt_top.ne
  refine ⟨4 * (I₁ + 1), by positivity, ?_⟩
  intro g hgm hg α ρ hα hρ0 hgb hρ v
  set V := bracket v
  have hV : 0 < V := gronwall_br_pos v
  set bl := Metric.ball (0 : Vel) (V / 2)
  have hpt : ∀ z : Vel, ENNReal.ofReal (g (v + z) / ‖z‖ ^ 2) ≤
      ENNReal.ofReal (4 / V ^ 2) * ENNReal.ofReal (g (v + z)) +
        ENNReal.ofReal (8 * α / V ^ 3) * bl.indicator (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)) z := by
    intro z
    have hg0 := hg (v + z)
    by_cases hz : z ∈ bl
    · rw [indicator_of_mem hz]
      refine le_add_left ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mem_ball_zero_iff] at hz
      rw [mul_one_div]
      refine div_le_div_of_nonneg_right ((hgb _).trans ?_) (by positivity)
      have hge : V / 2 ≤ bracket (v + z) := by have := gronwall_br_le_add v z; linarith
      rw [div_le_div_iff₀ (pow_pos (gronwall_br_pos _) 3) (by positivity)]
      have h3 : (V / 2) ^ 3 ≤ bracket (v + z) ^ 3 := pow_le_pow_left₀ (by positivity) hge 3
      nlinarith
    · rw [indicator_of_notMem hz, mul_zero, add_zero, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mem_ball_zero_iff, not_lt] at hz
      have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : V ^ 2 ≤ 4 * ‖z‖ ^ 2 := by nlinarith
      nlinarith
  have hm1 : Measurable fun z : Vel => ENNReal.ofReal (g (v + z)) :=
    ENNReal.measurable_ofReal.comp (hgm.comp (measurable_const_add v))
  calc ∫⁻ z, ENNReal.ofReal (g (v + z) / ‖z‖ ^ 2)
      ≤ ∫⁻ z, (ENNReal.ofReal (4 / V ^ 2) * ENNReal.ofReal (g (v + z)) +
          ENNReal.ofReal (8 * α / V ^ 3) * bl.indicator (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)) z) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (4 / V ^ 2) * (∫⁻ z, ENNReal.ofReal (g z)) +
          ENNReal.ofReal (8 * α / V ^ 3) * (ENNReal.ofReal (V / 2) * ENNReal.ofReal I₁) := by
        rw [lintegral_add_left (hm1.const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_ball_inv_sq (by positivity),
          ← hI₁', lintegral_add_left_eq_self (fun z => ENNReal.ofReal (g z)) v]
    _ ≤ ENNReal.ofReal (4 / V ^ 2) * ENNReal.ofReal ρ +
          ENNReal.ofReal (8 * α / V ^ 3) * (ENNReal.ofReal (V / 2) * ENNReal.ofReal I₁) := by
        gcongr
    _ = ENNReal.ofReal (4 / V ^ 2 * ρ + 8 * α / V ^ 3 * (V / 2 * I₁)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : 4 / V ^ 2 * ρ + 8 * α / V ^ 3 * (V / 2 * I₁) = (4 * ρ + 4 * α * I₁) / V ^ 2 := by
          field_simp; ring
        rw [e]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith [mul_nonneg hα hI₁, mul_nonneg hρ0 hI₁]

/-! ### `Q⁺(g,g) ≲ β (α + ρ) P` -/

private theorem gain_arith {V : ℝ} (hV : 0 < V) :
    (V / Real.sqrt 2) ^ (-(1 + δ)) / V ^ 2 = Real.sqrt 2 ^ (1 + δ) * V ^ (-(3 + δ)) := by
  have hs : 0 < Real.sqrt 2 := by positivity
  rw [show -(3 + δ) = -(1 + δ) - 2 by ring, Real.rpow_sub hV, Real.rpow_two,
    Real.div_rpow hV.le hs.le, Real.rpow_neg hs.le]
  have h1 : 0 < Real.sqrt 2 ^ (1 + δ) := by positivity
  field_simp

/-- §5.1: for `0 ≤ g ≤ min(α⟨u⟩⁻³, β W(t,x,u))` with `∫ g ≤ ρ` and `2 ≤ t ≤ T₁`,
`Q⁺(g,g)(v) ≲_{T₁} β (α + ρ) P(v)` (ordering by speed in Carleman's representation). -/
theorem gronwall_gain_W (T₁ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (2 : ℝ) T₁, ∀ x : Vel,
    ∀ g : Vel → ℝ, Measurable g → (∀ u, 0 ≤ g u) →
    ∀ α β ρ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ ρ → (∀ u, g u ≤ α / bracket u ^ 3) →
      (∀ u, g u ≤ β * W t x u) →
      (∫⁻ u, ENNReal.ofReal (g u) ≤ ENNReal.ofReal ρ) → ∀ v : Vel,
      ∫⁻ p, ENNReal.ofReal (g (postV v p.1 p.2.val) * g (postW v p.1 p.2.val))
        ∂collisionMeasure ≤ ENNReal.ofReal (C * β * (α + ρ) * P v) := by
  obtain ⟨C1, hC1, hfast⟩ := gronwall_fast_late T₁
  obtain ⟨C2, hC2, hpot⟩ := gronwall_potential
  have hs2 : 0 < Real.sqrt 2 := by positivity
  refine ⟨2 * (C1 * Real.sqrt 2 ^ (1 + δ) / π * C2), by positivity, ?_⟩
  intro t ht x g hgm hg α β ρ hα hβ hρ0 hgb hgW hρ v
  have : Fact (Module.finrank ℝ Vel = 2 + 1) := ⟨by simp⟩
  set V := bracket v with hVdef
  have hV : 0 < V := gronwall_br_pos v
  have hbr : Continuous bracket := by unfold bracket; fun_prop
  set gg : Vel → Vel → ℝ≥0∞ := fun a b => ENNReal.ofReal (g a) * ENNReal.ofReal (g b)
  have hgg : Measurable (Function.uncurry gg) :=
    (ENNReal.measurable_ofReal.comp (hgm.comp measurable_fst)).mul
      (ENNReal.measurable_ofReal.comp (hgm.comp measurable_snd))
  set F : Vel → Vel → ℝ≥0∞ := fun a b => if bracket a ≤ bracket b then gg a b else 0
  have hF : Measurable (Function.uncurry F) := by
    change Measurable (fun p : Vel × Vel => if bracket p.1 ≤ bracket p.2 then gg p.1 p.2 else 0)
    exact Measurable.ite (measurableSet_le (hbr.measurable.comp measurable_fst)
      (hbr.measurable.comp measurable_snd)) hgg measurable_const
  have hle : ∀ a b, gg a b ≤ F a b + F b a := by
    intro a b
    by_cases h : bracket a ≤ bracket b
    · have e : F a b = gg a b := ite_eq_left h
      rw [e]; exact le_self_add
    · have e : F b a = gg a b := (ite_eq_left (not_le.mp h).le).trans (mul_comm _ _)
      rw [e]; exact le_add_self
  set c := C1 * (V / Real.sqrt 2) ^ (-(1 + δ)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hWm : Measurable (fun u => ENNReal.ofReal (W t x u)) :=
    ENNReal.measurable_ofReal.comp (W_slice_measurable t x)
  have hper : ∀ z, ENNReal.ofReal (1 / (π * ‖z‖)) *
      (∫⁻ y : (Submodule.span ℝ {z})ᗮ, F (v + z) (v + y) /
        ENNReal.ofReal (Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2))) ≤
      ENNReal.ofReal (β * c / π) * ENNReal.ofReal (g (v + z) / ‖z‖ ^ 2) := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set S := (Submodule.span ℝ {z})ᗮ
    calc _ ≤ ENNReal.ofReal (1 / (π * ‖z‖)) * ∫⁻ y : S,
          ENNReal.ofReal (g (v + z)) * ENNReal.ofReal (1 / ‖z‖) * ENNReal.ofReal β *
            {u : Vel | V / Real.sqrt 2 ≤ bracket u}.indicator
              (fun u => ENNReal.ofReal (W t x u)) (v + y) := by
          gcongr with y
          refine (div_sqrt_le' hz0 (sqrt_ge z y)).trans ?_
          simp only [F]
          split_ifs with hle'
          · have hy : ⟪z, (y : Vel)⟫ = 0 :=
              Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
            have hf : V / Real.sqrt 2 ≤ bracket (v + (y : Vel)) := bracket_fast v z y hy hle'
            rw [indicator_of_mem (show v + (y : Vel) ∈ {u : Vel | V / Real.sqrt 2 ≤ bracket u}
              from hf)]
            simp only [gg]
            rw [mul_right_comm (ENNReal.ofReal (g (v + z))), mul_assoc _ (ENNReal.ofReal β),
              ← ENNReal.ofReal_mul hβ]
            gcongr
            exact hgW _
          · rw [zero_mul]; exact bot_le
      _ ≤ ENNReal.ofReal (1 / (π * ‖z‖)) * (ENNReal.ofReal (g (v + z)) *
            ENNReal.ofReal (1 / ‖z‖) * ENNReal.ofReal β * ENNReal.ofReal c) := by
          rw [lintegral_const_mul' _ _ (by simp [ENNReal.mul_eq_top])]
          gcongr
          exact hfast t ht x v _ (div_pos hV hs2) S (Submodule.finrank_orthogonal_span_singleton hz)
      _ = ENNReal.ofReal (g (v + z)) * (ENNReal.ofReal (1 / (π * ‖z‖)) *
            ENNReal.ofReal (1 / ‖z‖) * ENNReal.ofReal β * ENNReal.ofReal c) := by ring
      _ = ENNReal.ofReal (g (v + z)) * ENNReal.ofReal (1 / (π * ‖z‖) * (1 / ‖z‖) * β * c) := by
          rw [ENNReal.ofReal_mul (show 0 ≤ 1 / (π * ‖z‖) * (1 / ‖z‖) * β by positivity),
            ENNReal.ofReal_mul (show 0 ≤ 1 / (π * ‖z‖) * (1 / ‖z‖) by positivity),
            ENNReal.ofReal_mul (show 0 ≤ 1 / (π * ‖z‖) by positivity)]
      _ = _ := by
          rw [← ENNReal.ofReal_mul (hg _), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
  calc _ ≤ 2 * ∫⁻ p, F (postV v p.1 p.2.val) (postW v p.1 p.2.val) ∂collisionMeasure :=
        gronwall_gain_split v hF hle hg
    _ = 2 * ∫⁻ z, ENNReal.ofReal (1 / (π * ‖z‖)) *
          ∫⁻ y : (Submodule.span ℝ {z})ᗮ, F (v + z) (v + y) /
            ENNReal.ofReal (Real.sqrt (‖z‖ ^ 2 + ‖(y : Vel)‖ ^ 2)) := by
        rw [carleman v hF]
    _ ≤ 2 * ∫⁻ z, ENNReal.ofReal (β * c / π) * ENNReal.ofReal (g (v + z) / ‖z‖ ^ 2) := by
        gcongr 2 * ?_
        exact lintegral_mono hper
    _ = 2 * (ENNReal.ofReal (β * c / π) * ∫⁻ z, ENNReal.ofReal (g (v + z) / ‖z‖ ^ 2)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ 2 * (ENNReal.ofReal (β * c / π) * ENNReal.ofReal (C2 * (α + ρ) / V ^ 2)) := by
        gcongr; exact hpot g hgm hg α ρ hα hρ0 hgb hρ v
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        have h := gain_arith hV
        have h1 : 0 < Real.sqrt 2 ^ (1 + δ) := by positivity
        have h' : V ^ (-(3 + δ)) = (V / Real.sqrt 2) ^ (-(1 + δ)) / V ^ 2 /
            Real.sqrt 2 ^ (1 + δ) := by
          rw [h]; field_simp
        unfold P
        rw [← hVdef, h', hc]
        field_simp

end BoltzmannBlowup.Torus
