module

public import BoltzmannBlowup.Torus.Global.Bobylev
public import BoltzmannBlowup.Torus.Fourier.WeightedSup

/-!
# The bilinear estimate on the whole time line

The estimate for the non-zero spatial modes in §5.3 (`sec:global`).
`bobylev_halfline`: for `k ≠ 0` and inputs `b_p ⟨ζ⟩^{-6}` in the moving
frame, the time integral over any interval of the majorant of `eq:bob` (4.1),
without the damping term `p = k` of the loss, is at most `C b_k ⟨ζ⟩^{-6}`.
The pointwise bounds on the gain and the loss (Peetre's inequality and the
spherical average) are those of the weighted supremum in §4.2. The time
integrals over the whole line are `O(1/|k|)` and `O(1/|k-p|)`
(`fourierBobylev_line_w`), and the convolution bound `eq:conv` (4.5) is
`fourierBobylev_conv`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus


/-- The weight `(1+|y|²)^{-1}`. -/
private def wt (y : Vel) : ℝ := (1 + ‖y‖ ^ 2)⁻¹

private theorem wt_nonneg (y : Vel) : 0 ≤ wt y := by unfold wt; positivity

private theorem br6_measurable : Measurable (fun y : Vel => bracket y ^ (-6 : ℝ)) := by
  have : (fun y : Vel => bracket y ^ (-6 : ℝ)) = fun y => ((1 + ‖y‖ ^ 2) ^ 3)⁻¹ :=
    funext fourierBobylev_br6_eq_inv
  rw [this]; fun_prop

private theorem br6_nonneg (y : Vel) : 0 ≤ bracket y ^ (-6 : ℝ) :=
  Real.rpow_nonneg (bracket_pos y).le _

private theorem Kf_sub (k p : Lattice) : Kf (k - p) = Kf k - Kf p := by
  rw [Kf, Kf, Kf, fourierBobylev_lat_sub, smul_sub]

/-- Product of two weights with frequencies adding up to `ζ`. -/
private theorem prod_le {p j : Lattice} {a b ζ : Vel} (h : a + b = ζ) :
    ENNReal.ofReal (bk p * bracket a ^ (-6 : ℝ)) * ENNReal.ofReal (bk j * bracket b ^ (-6 : ℝ)) ≤
      ENNReal.ofReal (64 * (bk p * bk j * bracket ζ ^ (-6 : ℝ))) *
        (ENNReal.ofReal (bracket a ^ (-6 : ℝ)) + ENNReal.ofReal (bracket b ^ (-6 : ℝ))) := by
  have hp := bk_pos p
  have hj := bk_pos j
  have ha := br6_nonneg a
  have hb := br6_nonneg b
  have hz := br6_nonneg ζ
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add ha hb,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := fourierBobylev_peetre a b
  rw [h] at this
  calc bk p * bracket a ^ (-6 : ℝ) * (bk j * bracket b ^ (-6 : ℝ))
      = bk p * bk j * (bracket a ^ (-6 : ℝ) * bracket b ^ (-6 : ℝ)) := by ring
    _ ≤ bk p * bk j * (64 * bracket ζ ^ (-6 : ℝ) * (bracket a ^ (-6 : ℝ) +
          bracket b ^ (-6 : ℝ))) := by gcongr
    _ = _ := by ring

private theorem sphere_half_le (c η : Vel) :
    ∫⁻ σ, ENNReal.ofReal (bracket (c + (‖η‖ / 2) • σ.val) ^ (-6 : ℝ)) ∂scattering ≤
      ENNReal.ofReal (4 * wt η) := by
  refine (fourierBobylev_sphere_le c (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
  unfold wt
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [sq_nonneg ‖η‖]

/-- The gain part of the majorant at one time. -/
private theorem gain_le (k p : Lattice) (s : ℝ) (ζ : Vel) :
    ∫⁻ σ, ENNReal.ofReal (bk p * bracket (postV (ζ + τ s • Kf k) 0 σ.val - τ s • Kf p) ^
        (-6 : ℝ)) * ENNReal.ofReal (bk (k - p) *
        bracket (postW (ζ + τ s • Kf k) 0 σ.val - τ s • Kf (k - p)) ^ (-6 : ℝ)) ∂scattering ≤
      ENNReal.ofReal (512 * (bk p * bk (k - p) * bracket ζ ^ (-6 : ℝ)) *
        wt (ζ + τ s • Kf k)) := by
  set η := ζ + τ s • Kf k
  set c := ENNReal.ofReal (64 * (bk p * bk (k - p) * bracket ζ ^ (-6 : ℝ)))
  have hA : ∀ σ : Metric.sphere (0 : Vel) 1, postV η 0 σ.val - τ s • Kf p =
      ((1 / 2 : ℝ) • η - τ s • Kf p) + (‖η‖ / 2) • σ.val := by
    intro σ; simp only [postV, add_zero, sub_zero]; module
  have hB : ∀ σ : Metric.sphere (0 : Vel) 1, postW η 0 σ.val - τ s • Kf (k - p) =
      ((1 / 2 : ℝ) • η - τ s • Kf (k - p)) + (‖η‖ / 2) • (-σ).val := by
    intro σ; simp only [postW, add_zero, sub_zero, coe_neg_sphere]; module
  have hsum : ∀ σ : Metric.sphere (0 : Vel) 1, (postV η 0 σ.val - τ s • Kf p) +
      (postW η 0 σ.val - τ s • Kf (k - p)) = ζ := by
    intro σ
    simp only [postV, postW, add_zero, sub_zero, η, Kf_sub]
    module
  have hG : ∀ c' : Vel, Measurable (fun σ : Metric.sphere (0 : Vel) 1 =>
      ENNReal.ofReal (bracket (c' + (‖η‖ / 2) • σ.val) ^ (-6 : ℝ))) := fun c' =>
    ENNReal.measurable_ofReal.comp (br6_measurable.comp (by fun_prop))
  have h1 : ∫⁻ σ, ENNReal.ofReal (bracket (postV η 0 σ.val - τ s • Kf p) ^ (-6 : ℝ))
      ∂scattering ≤ ENNReal.ofReal (4 * wt η) := by
    simp_rw [hA]; exact sphere_half_le _ η
  have h2 : ∫⁻ σ, ENNReal.ofReal (bracket (postW η 0 σ.val - τ s • Kf (k - p)) ^ (-6 : ℝ))
      ∂scattering ≤ ENNReal.ofReal (4 * wt η) := by
    simp_rw [hB]
    rw [measurePreserving_scattering_neg.lintegral_comp (hG _)
      (f := fun σ => ENNReal.ofReal (bracket (((1 / 2 : ℝ) • η - τ s • Kf (k - p)) +
        (‖η‖ / 2) • σ.val) ^ (-6 : ℝ)))]
    exact sphere_half_le _ η
  have hmA : Measurable (fun σ : Metric.sphere (0 : Vel) 1 =>
      ENNReal.ofReal (bracket (postV η 0 σ.val - τ s • Kf p) ^ (-6 : ℝ))) :=
    ENNReal.measurable_ofReal.comp (br6_measurable.comp (by unfold postV; fun_prop))
  have hw := wt_nonneg η
  calc _ ≤ ∫⁻ σ, c * (ENNReal.ofReal (bracket (postV η 0 σ.val - τ s • Kf p) ^ (-6 : ℝ)) +
          ENNReal.ofReal (bracket (postW η 0 σ.val - τ s • Kf (k - p)) ^ (-6 : ℝ)))
          ∂scattering := lintegral_mono fun σ => prod_le (hsum σ)
    _ = c * ((∫⁻ σ, ENNReal.ofReal (bracket (postV η 0 σ.val - τ s • Kf p) ^ (-6 : ℝ))
          ∂scattering) + ∫⁻ σ, ENNReal.ofReal (bracket (postW η 0 σ.val - τ s • Kf (k - p)) ^
          (-6 : ℝ)) ∂scattering) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hmA]
    _ ≤ c * (ENNReal.ofReal (4 * wt η) + ENNReal.ofReal (4 * wt η)) := by gcongr
    _ = _ := by
        have hb := bk_pos p; have hb' := bk_pos (k - p); have hz := br6_nonneg ζ
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul
          (by positivity)]
        congr 1; ring

/-- The loss part of the majorant at one time. -/
private theorem loss_le (k p : Lattice) (s : ℝ) (ζ : Vel) :
    ENNReal.ofReal (bk p * bracket (ζ + τ s • Kf k - τ s • Kf p) ^ (-6 : ℝ)) *
        ENNReal.ofReal (bk (k - p) * bracket (-(τ s • Kf (k - p))) ^ (-6 : ℝ)) ≤
      ENNReal.ofReal (64 * (bk p * bk (k - p) * bracket ζ ^ (-6 : ℝ)) *
          wt (ζ + τ s • Kf (k - p))) +
        ENNReal.ofReal (64 * (bk p * bk (k - p) * bracket ζ ^ (-6 : ℝ)) *
          wt (0 + τ s • Kf (k - p))) := by
  have ha : ζ + τ s • Kf k - τ s • Kf p = ζ + τ s • Kf (k - p) := by
    rw [Kf_sub]; module
  have hsum : (ζ + τ s • Kf k - τ s • Kf p) + -(τ s • Kf (k - p)) = ζ := by
    rw [ha]; abel
  refine (prod_le hsum).trans ?_
  have hb := bk_pos p; have hb' := bk_pos (k - p); have hz := br6_nonneg ζ
  rw [← ENNReal.ofReal_add (br6_nonneg _) (br6_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by have := wt_nonneg (ζ + τ s • Kf (k - p)); positivity)
      (by have := wt_nonneg (0 + τ s • Kf (k - p)); positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · rw [ha]; exact fourierBobylev_br6_le_w _
  · rw [zero_add, wt, ← norm_neg]; exact fourierBobylev_br6_le_w _

private theorem wt_time_measurable (a : Vel) (m : Lattice) (c : ℝ) :
    Measurable (fun s : ℝ => ENNReal.ofReal (c * wt (a + τ s • Kf m))) := by
  unfold wt τ; fun_prop

/-- On the whole time line, `∫ (1 + |a + τ(s) K_m|²)^{-1} ds ≤ 2 n_m^{-1/2}` for `m ≠ 0`. -/
private theorem bobylev_time_le (a : Vel) {m : Lattice} (hm : m ≠ 0) (t₀ t : ℝ) :
    ∫⁻ s in Icc t₀ t, ENNReal.ofReal (wt (a + τ s • Kf m)) ≤
      ENNReal.ofReal (2 * (Real.sqrt (nk m))⁻¹) := by
  have hL : 1 ≤ ‖lat m‖ := fourierBobylev_one_le_norm_lat hm
  have hL0 : 0 < ‖lat m‖ := lt_of_lt_of_le one_pos hL
  set R : ℝ := 2 * Real.pi * ‖lat m‖ with hR
  have hR0 : 0 < R := by positivity
  set u : Vel := -(‖lat m‖⁻¹ • lat m) with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hL0.ne']
  set b : Vel := R⁻¹ • (a + Kf m) with hb
  have hrw : ∀ s : ℝ, a + τ s • Kf m = R • (b + s • u) := fun s => by
    have hcoef : R * (s * ‖lat m‖⁻¹) = 2 * Real.pi * s := by rw [hR]; field_simp
    calc a + τ s • Kf m = a + Kf m - (2 * Real.pi * s) • lat m := by rw [τ, Kf]; module
      _ = R • (b + s • u) := by
          rw [hb, hu, smul_add, smul_smul R R⁻¹, mul_inv_cancel₀ hR0.ne', one_smul,
            smul_neg, smul_neg, smul_smul s, smul_smul R, hcoef, sub_eq_add_neg]
  calc ∫⁻ s in Icc t₀ t, ENNReal.ofReal (wt (a + τ s • Kf m))
      ≤ ∫⁻ s : ℝ, ENNReal.ofReal (wt (a + τ s • Kf m)) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ s : ℝ, ENNReal.ofReal ((1 + ‖R • (b + s • u)‖ ^ 2)⁻¹) := by
        congr 1; funext s; rw [wt, hrw]
    _ ≤ ENNReal.ofReal (Real.pi / R) := fourierBobylev_line_w hR0 b u hu1
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hn := one_le_nk m
        have hsq : Real.sqrt (nk m) ≤ nk m := by
          rw [Real.sqrt_le_left (by linarith)]; nlinarith
        have hnk : nk m ≤ 1 + ‖lat m‖ := by
          rw [nk, bracket, Real.sqrt_le_left (by positivity)]
          nlinarith [norm_nonneg (lat m)]
        have hs0 : 0 < Real.sqrt (nk m) := Real.sqrt_pos.mpr (by linarith)
        have hπ : Real.pi / R = 1 / (2 * ‖lat m‖) := by rw [hR]; field_simp
        rw [hπ, div_le_iff₀ (by positivity)]
        have h4 : Real.sqrt (nk m) ≤ 4 * ‖lat m‖ := by linarith
        calc (1 : ℝ) = (Real.sqrt (nk m))⁻¹ * Real.sqrt (nk m) :=
              (inv_mul_cancel₀ hs0.ne').symm
          _ ≤ (Real.sqrt (nk m))⁻¹ * (4 * ‖lat m‖) := by gcongr
          _ = 2 * (Real.sqrt (nk m))⁻¹ * (2 * ‖lat m‖) := by ring

/-- The bilinear estimate of §5.3 on the whole time line. -/
theorem bobylev_halfline : ∃ C : ℝ, 0 ≤ C ∧ ∀ (t₀ t : ℝ) (k : Lattice), k ≠ 0 → ∀ ζ : Vel,
    ∫⁻ s in Icc t₀ t, bobylevMajorantND supWeight k s (ζ + τ s • Kf k) ≤
      ENNReal.ofReal (C * bk k * bracket ζ ^ (-6 : ℝ)) := by
  obtain ⟨C₄, hC₄, hconv⟩ := fourierBobylev_conv
  refine ⟨1024 * C₄, by positivity, fun t₀ t k hk ζ => ?_⟩
  have hz := br6_nonneg ζ
  set X : Lattice → ℝ := fun p => bk p * bk (k - p) * bracket ζ ^ (-6 : ℝ)
  have hX : ∀ p, 0 ≤ X p := fun p => by
    have := bk_pos p; have := bk_pos (k - p); positivity
  set M : Lattice → ℝ → ℝ≥0∞ := fun p s =>
    ENNReal.ofReal (512 * X p * wt (ζ + τ s • Kf k)) +
      if p = k then 0 else
        (ENNReal.ofReal (64 * X p * wt (ζ + τ s • Kf (k - p))) +
          ENNReal.ofReal (64 * X p * wt (0 + τ s • Kf (k - p))))
  have hpt : ∀ s, bobylevMajorantND supWeight k s (ζ + τ s • Kf k) ≤ ∑' p, M p s := by
    intro s
    unfold bobylevMajorantND supWeight
    refine tsum_le_tsum fun p => add_le_add (gain_le k p s ζ) ?_
    split_ifs
    · exact le_rfl
    · exact loss_le k p s ζ
  set T : Lattice → ℝ := fun p => bk p * bk (k - p) *
    ((Real.sqrt (nk k))⁻¹ + (Real.sqrt (nk (k - p)))⁻¹)
  have hconst : ∀ (c : ℝ) (a : Vel) (m : Lattice), m ≠ 0 → 0 ≤ c →
      ∫⁻ s in Icc t₀ t, ENNReal.ofReal (c * wt (a + τ s • Kf m)) ≤
        ENNReal.ofReal (c * (2 * (Real.sqrt (nk m))⁻¹)) := by
    intro c a m hm hc
    simp_rw [ENNReal.ofReal_mul hc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl (bobylev_time_le a hm t₀ t)
  have hint : ∀ p, ∫⁻ s in Icc t₀ t, M p s ≤
      ENNReal.ofReal (1024 * bracket ζ ^ (-6 : ℝ)) * ENNReal.ofReal (T p) := by
    intro p
    have hk' := nk_pos k
    have hj := nk_pos (k - p)
    have h1 : 0 ≤ (Real.sqrt (nk k))⁻¹ := by positivity
    have h3 : 0 ≤ (Real.sqrt (nk (k - p)))⁻¹ := by positivity
    have hXp := hX p
    have hb := bk_pos p; have hb' := bk_pos (k - p)
    have hT : ENNReal.ofReal (1024 * bracket ζ ^ (-6 : ℝ)) * ENNReal.ofReal (T p) =
        ENNReal.ofReal (1024 * X p * ((Real.sqrt (nk k))⁻¹ + (Real.sqrt (nk (k - p)))⁻¹)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; simp only [T, X]; ring
    rw [hT]
    by_cases hp : p = k
    · have : ∀ s, M p s = ENNReal.ofReal (512 * X p * wt (ζ + τ s • Kf k)) := fun s => by
        simp only [M, hp, ↓reduceIte, add_zero]
      simp_rw [this]
      refine (hconst _ _ _ hk (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      nlinarith
    · have hkp : k - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
      have : ∀ s, M p s = ENNReal.ofReal (512 * X p * wt (ζ + τ s • Kf k)) +
          (ENNReal.ofReal (64 * X p * wt (ζ + τ s • Kf (k - p))) +
            ENNReal.ofReal (64 * X p * wt (0 + τ s • Kf (k - p)))) := fun s => by
        simp only [M, hp, ↓reduceIte]
      simp_rw [this]
      rw [lintegral_add_left (wt_time_measurable _ _ _),
        lintegral_add_left (wt_time_measurable _ _ _)]
      calc _ ≤ ENNReal.ofReal (512 * X p * (2 * (Real.sqrt (nk k))⁻¹)) +
            (ENNReal.ofReal (64 * X p * (2 * (Real.sqrt (nk (k - p)))⁻¹)) +
              ENNReal.ofReal (64 * X p * (2 * (Real.sqrt (nk (k - p)))⁻¹))) := by
            gcongr
            · exact hconst _ _ _ hk (by positivity)
            · exact hconst _ _ _ hkp (by positivity)
            · exact hconst _ _ _ hkp (by positivity)
        _ ≤ _ := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            nlinarith [mul_nonneg hXp h3]
  have hMm : ∀ p, Measurable (M p) := fun p => by
    by_cases hp : p = k
    · have : M p = fun s => ENNReal.ofReal (512 * X p * wt (ζ + τ s • Kf k)) := by
        funext s; simp only [M, hp, ↓reduceIte, add_zero]
      rw [this]; exact wt_time_measurable _ _ _
    · have : M p = fun s => ENNReal.ofReal (512 * X p * wt (ζ + τ s • Kf k)) +
          (ENNReal.ofReal (64 * X p * wt (ζ + τ s • Kf (k - p))) +
            ENNReal.ofReal (64 * X p * wt (0 + τ s • Kf (k - p)))) := by
        funext s; simp only [M, hp, ↓reduceIte]
      rw [this]
      exact (wt_time_measurable _ _ _).add ((wt_time_measurable _ _ _).add
        (wt_time_measurable _ _ _))
  calc ∫⁻ s in Icc t₀ t, bobylevMajorantND supWeight k s (ζ + τ s • Kf k)
      ≤ ∫⁻ s in Icc t₀ t, ∑' p, M p s := lintegral_mono hpt
    _ = ∑' p, ∫⁻ s in Icc t₀ t, M p s := lintegral_tsum fun p => (hMm p).aemeasurable
    _ ≤ ∑' p, ENNReal.ofReal (1024 * bracket ζ ^ (-6 : ℝ)) * ENNReal.ofReal (T p) :=
        tsum_le_tsum hint
    _ = ENNReal.ofReal (1024 * bracket ζ ^ (-6 : ℝ)) * ∑' p, ENNReal.ofReal (T p) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (1024 * bracket ζ ^ (-6 : ℝ)) * ENNReal.ofReal (C₄ * bk k) :=
        mul_le_mul' le_rfl (hconv k)
    _ = ENNReal.ofReal (1024 * C₄ * bk k * bracket ζ ^ (-6 : ℝ)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end BoltzmannBlowup.Torus
