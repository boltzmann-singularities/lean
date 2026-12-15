module

public import BoltzmannBlowup.Torus.Global.Bobylev

/-!
# Increments of the moving profile

The estimate `apriori_increment` of §5.3 (`sec:global`). By Bobylev's formula
`eq:bob` (4.1) in integrated form and the weighted supremum computation of
§4.2 with `eq:conv` (4.5), the moving-frame coefficients change by at most
`C √h N² ε² b_k ⟨ζ⟩^{-6}` over a time interval of length `h ≤ 2`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- (§4.2 and §5.3, increments of the moving profile). By Bobylev's formula
(4.1) in integrated form, the increment of `φ_k(·, ζ + τK_k)` between `s` and
`t` is the time integral of the bilinear right side, which the weighted
supremum computation of §4.2 and (4.5) bound by `C √(t-s) N² ε² b_k ⟨ζ⟩^{-6}`
on intervals of length at most two. -/
theorem apriori_increment : ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ d : ℝ, 0 < d →
    ∀ (T E : ℝ) (f₂ : Vel → Vel → ℝ) (G : Gas), SolBetween d 2 T E f₂ G →
    ∀ N : ℝ, 0 ≤ N → (∀ t ∈ Icc 2 T, FourierBound (N * d) (G t) t) →
    ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ T → t ≤ s + 2 → ∀ (k : Lattice) (ζ : Vel),
      bracket ζ ^ 6 * ‖fourierSlice (G t) k (ζ + (τ t * (2 * Real.pi)) • lat k) -
        fourierSlice (G s) k (ζ + (τ s * (2 * Real.pi)) • lat k)‖ ≤
        C₃ * Real.sqrt (t - s) * N ^ 2 * d ^ 2 * bB k := by
  obtain ⟨C, hC, hsup⟩ := bilinear_sup
  refine ⟨C, hC, fun d hd T E f₂ G hG N hN hF s t h2s hst htT hts k ζ => ?_⟩
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  simp only [bobylev_smul_lat]
  rw [(bobylev_bobylev hd le_rfl hG k ζ h2s hst htT).2]
  set w : ℝ := bracket ζ ^ (-6 : ℝ) with hwdef
  have hw : 0 ≤ w := by have := bracket_pos ζ; positivity
  have hbk := bk_pos k
  have hNd : 0 ≤ N * d := by positivity
  have key : ‖∫ u in Icc s t, bobylevRhs (bobylevCoef G) k u (ζ + τ u • Kf k)‖ₑ ≤
      ENNReal.ofReal ((N * d) ^ 2 * (C * Real.sqrt (t - s) * bk k * w)) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    calc _ ≤ ∫⁻ u in Icc s t, ENNReal.ofReal (N * d) ^ 2 *
            bobylevMajorant supWeight k u (ζ + τ u • Kf k) := by
          refine setLIntegral_mono' measurableSet_Icc fun u hu => ?_
          rw [← bobylevMajorant_smul _ ENNReal.ofReal_ne_top]
          refine bobylevRhs_enorm_le (fun p ζ' => ?_) k _
          refine bobylev_enorm_le ?_
          have := hF u ⟨h2s.trans hu.1, hu.2.trans htT⟩ p (ζ' + τ u • Kf p)
          rwa [bobylev_smul_lat, add_sub_cancel_right] at this
      _ = ENNReal.ofReal (N * d) ^ 2 * ∫⁻ u in Icc s t,
            bobylevMajorant supWeight k u (ζ + τ u • Kf k) :=
          lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal (N * d) ^ 2 * ENNReal.ofReal (C * Real.sqrt (t - s) * bk k * w) := by
          gcongr
          have := hsup s (t - s) (by linarith) (by linarith) k ζ
          rwa [add_sub_cancel] at this
      _ = _ := by
          rw [← ENNReal.ofReal_pow hNd, ← ENNReal.ofReal_mul (by positivity)]
  have key' := bobylev_le_of_enorm (by positivity) key
  have hb6 : bracket ζ ^ 6 * w = 1 := by
    rw [hwdef, Real.rpow_neg (bracket_pos ζ).le]
    norm_cast
    exact mul_inv_cancel₀ (pow_pos (bracket_pos ζ) 6).ne'
  have hb0 : 0 ≤ bracket ζ ^ 6 := by have := bracket_pos ζ; positivity
  calc bracket ζ ^ 6 * ‖∫ u in Icc s t, bobylevRhs (bobylevCoef G) k u (ζ + τ u • Kf k)‖
      ≤ bracket ζ ^ 6 * ((N * d) ^ 2 * (C * Real.sqrt (t - s) * bk k * w)) :=
        mul_le_mul_of_nonneg_left key' hb0
    _ = C * Real.sqrt (t - s) * N ^ 2 * d ^ 2 * bB k * (bracket ζ ^ 6 * w) := by
        rw [bk_eq_bB]; ring
    _ = _ := by rw [hb6, mul_one]

end BoltzmannBlowup.Torus
