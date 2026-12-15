module

public import BoltzmannBlowup.Torus.Fourier.Free
public import BoltzmannBlowup.Torus.Fourier.LatticeSums

/-!
# Finiteness of the `H^{s*}` norm (§4.4, `eq:four`)

For a gas with the four Fourier estimates (4.3), `eq:four`, the squared `H^{s*}` norm
at every `t ∈ [0,2]` is finite. In the moving frame `η = (ζ + τK_k)/(2π)`
the Sobolev weight is at most `A ((n_k²)^{s*} + (1+|ζ|²)^{s*})`; the first
part is controlled by the `L²` bound and `∑ (n_k²)^{s*} e_k² < ∞`, the second
by the weighted supremum bound and `∑ b_k² < ∞`, since
`(1+|ζ|²)^{s*} ⟨ζ⟩^{-12} = (1+|ζ|²)^{-9/4}` is integrable on `ℝ³`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- The lattice sums of §4.4. `(n_k²)^{s*} e_k² = n_k^{-3} L_k^{-129/80}` and
`b_k² ≤ n_k^{-3} L_k^{-9/5}`; both are summable over `ℤ³` by comparison with
the integrals of `⟨v⟩^{-3} L(⟨v⟩)^{-b}` over unit cells, since the logarithmic
powers exceed one (`fourierSigned_lattice_sums`). -/
theorem lattice_sums_sobolev :
    Summable (fun k : Lattice => (nk k ^ 2) ^ sStar * ek k ^ 2) ∧
      Summable (fun k : Lattice => bk k ^ 2) :=
  fourierSigned_lattice_sums

/-- The weight of the `H^{s*}` norm in the moving frame. -/
theorem sobolev_weight_le (k : Lattice) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (η : Vel) :
    (1 + 4 * Real.pi ^ 2 * (‖lat k‖ ^ 2 + ‖η‖ ^ 2)) ^ sStar ≤
      2 ^ sStar * ((12 * Real.pi ^ 2) ^ sStar * (nk k ^ 2) ^ sStar +
        2 ^ sStar * (1 + ‖(2 * Real.pi) • η - τ t • Kf k‖ ^ 2) ^ sStar) := by
  set ζ := (2 * Real.pi) • η - τ t • Kf k
  have hs : (0 : ℝ) ≤ sStar := by unfold sStar; norm_num
  have hτ : |τ t| ≤ 1 := by
    unfold τ; rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hπ := Real.pi_pos
  have hK : ‖τ t • Kf k‖ ≤ 2 * Real.pi * ‖lat k‖ := by
    have h1 : ‖Kf k‖ = 2 * Real.pi * ‖lat k‖ := by
      rw [Kf, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [norm_smul, h1, Real.norm_eq_abs]
    calc |τ t| * (2 * Real.pi * ‖lat k‖) ≤ 1 * (2 * Real.pi * ‖lat k‖) := by gcongr
      _ = _ := one_mul _
  have hη : 2 * Real.pi * ‖η‖ ≤ ‖ζ‖ + 2 * Real.pi * ‖lat k‖ := by
    have : (2 * Real.pi) • η = ζ + τ t • Kf k := by simp [ζ]
    have h1 : ‖(2 * Real.pi) • η‖ = 2 * Real.pi * ‖η‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [← h1, this]
    exact (norm_add_le _ _).trans (by linarith)
  have hn : nk k ^ 2 = 1 + ‖lat k‖ ^ 2 := by rw [nk, bracket_sq]
  -- the base
  have hbase : 1 + 4 * Real.pi ^ 2 * (‖lat k‖ ^ 2 + ‖η‖ ^ 2) ≤
      12 * Real.pi ^ 2 * nk k ^ 2 + 2 * (1 + ‖ζ‖ ^ 2) := by
    have h1 : 4 * Real.pi ^ 2 * ‖η‖ ^ 2 ≤ 2 * ‖ζ‖ ^ 2 + 8 * Real.pi ^ 2 * ‖lat k‖ ^ 2 := by
      have h2 : (2 * Real.pi * ‖η‖) ^ 2 ≤ (‖ζ‖ + 2 * Real.pi * ‖lat k‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hη 2
      nlinarith [sq_nonneg (‖ζ‖ - 2 * Real.pi * ‖lat k‖)]
    rw [hn]
    have : 1 ≤ 12 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
    nlinarith [sq_nonneg ‖lat k‖, sq_nonneg ‖ζ‖]
  set a := 12 * Real.pi ^ 2 * nk k ^ 2
  set b := 2 * (1 + ‖ζ‖ ^ 2)
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hmax : (a + b) ^ sStar ≤ 2 ^ sStar * (a ^ sStar + b ^ sStar) := by
    rcases le_total a b with hab | hab
    · calc (a + b) ^ sStar ≤ (2 * b) ^ sStar := Real.rpow_le_rpow (by positivity) (by linarith) hs
        _ = 2 ^ sStar * b ^ sStar := Real.mul_rpow (by norm_num) hb
        _ ≤ _ := by
          have : 0 ≤ a ^ sStar := Real.rpow_nonneg ha _
          have : (0 : ℝ) ≤ 2 ^ sStar := Real.rpow_nonneg (by norm_num) _
          nlinarith
    · calc (a + b) ^ sStar ≤ (2 * a) ^ sStar := Real.rpow_le_rpow (by positivity) (by linarith) hs
        _ = 2 ^ sStar * a ^ sStar := Real.mul_rpow (by norm_num) ha
        _ ≤ _ := by
          have : 0 ≤ b ^ sStar := Real.rpow_nonneg hb _
          have : (0 : ℝ) ≤ 2 ^ sStar := Real.rpow_nonneg (by norm_num) _
          nlinarith
  calc (1 + 4 * Real.pi ^ 2 * (‖lat k‖ ^ 2 + ‖η‖ ^ 2)) ^ sStar ≤ (a + b) ^ sStar :=
        Real.rpow_le_rpow (by positivity) hbase hs
    _ ≤ 2 ^ sStar * (a ^ sStar + b ^ sStar) := hmax
    _ = _ := by
        rw [show a ^ sStar = (12 * Real.pi ^ 2) ^ sStar * (nk k ^ 2) ^ sStar from
            Real.mul_rpow (by positivity) (by positivity),
          show b ^ sStar = 2 ^ sStar * (1 + ‖ζ‖ ^ 2) ^ sStar from
            Real.mul_rpow (by norm_num) (by positivity)]

/-- `∫ η, F(2πη - c) dη = (2π)^{-3} ∫ F`. -/
theorem lintegral_comp_two_pi_sub {F : Vel → ℝ≥0∞} (hF : Measurable F) (c : Vel) :
    ∫⁻ η, F ((2 * Real.pi) • η - c) = ENNReal.ofReal (((2 * Real.pi) ^ 3)⁻¹) * ∫⁻ ζ, F ζ := by
  have hr : (2 * Real.pi) ≠ 0 := by positivity
  have hG : Measurable (fun ζ : Vel => F (ζ - c)) := hF.comp (measurable_id.sub_const _)
  have hmap := Measure.map_addHaar_smul (volume : Measure Vel) hr
  rw [show Module.finrank ℝ Vel = 3 by simp, abs_of_nonneg (by positivity)] at hmap
  calc ∫⁻ η, F ((2 * Real.pi) • η - c) = ∫⁻ ζ, F (ζ - c) ∂(Measure.map ((2 * Real.pi) • ·) volume) := by
        rw [lintegral_map hG (measurable_const_smul _)]
    _ = _ := by
        rw [hmap, lintegral_smul_measure, smul_eq_mul, lintegral_sub_right_eq_self (fun ζ => F ζ) c]

/-- `(1+|ζ|²)^{s*} ⟨ζ⟩^{-12} = (1+|ζ|²)^{-9/4}`. -/
theorem weight_mul_sq (ζ : Vel) :
    (1 + ‖ζ‖ ^ 2) ^ sStar * (bracket ζ ^ (-6 : ℝ)) ^ 2 = (1 + ‖ζ‖ ^ 2) ^ (-(9 / 2 : ℝ) / 2) := by
  have hpos : 0 < 1 + ‖ζ‖ ^ 2 := by positivity
  rw [bracket_rpow_neg_six, ← Real.rpow_mul_natCast hpos.le, ← Real.rpow_add hpos]
  unfold sStar
  norm_num

/-- **Finiteness of the `H^{s*}` norm** on `[0,2]` from the four estimates (4.3). -/
theorem sobolev_lt_top_of_fourierBounds {M : ℝ} {g : Gas} (hF : FourierBounds M g) :
    ∀ t ∈ Icc (0 : ℝ) 2, phaseSobolevSq sStar (g t) < ⊤ := by
  intro t ht
  obtain ⟨Ψ, hΨ, hdom⟩ := hF
  obtain ⟨hs1, hs2⟩ := lattice_sums_sobolev
  set M' := max M 0
  have hΨ' := hΨ.mono (le_max_left M 0)
  have hM' : 0 ≤ M' := le_max_right _ _
  set I : ℝ := ∫ ζ : Vel, (1 + ‖ζ‖ ^ 2) ^ (-(9 / 2 : ℝ) / 2)
  have hIint : Integrable (fun ζ : Vel => (1 + ‖ζ‖ ^ 2) ^ (-(9 / 2 : ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by simp; norm_num)
  have hs0 : (0 : ℝ) ≤ sStar := by unfold sStar; norm_num
  set A : ℝ := 2 ^ sStar * ((12 * Real.pi ^ 2) ^ sStar + 2 ^ sStar) with hA
  have hApos : 0 ≤ A := by positivity
  set c : Lattice → ℝ := fun k => ((2 * Real.pi) ^ 3)⁻¹ * (A * M' ^ 2 *
    ((nk k ^ 2) ^ sStar * ek k ^ 2 + I * bk k ^ 2))
  have hI : 0 ≤ I := integral_nonneg fun ζ => by positivity
  have hc0 : ∀ k, 0 ≤ c k := fun k => by
    have := ek_pos k; have := bk_pos k; have := nk_pos k
    positivity
  have hcs : Summable c := by
    refine Summable.mul_left _ (Summable.mul_left _ ?_)
    exact hs1.add (hs2.mul_left I)
  refine lt_of_le_of_lt (b := ∑' k, ENNReal.ofReal (c k)) (tsum_le_tsum fun k => ?_) ?_
  swap
  · rw [← ENNReal.ofReal_tsum_of_nonneg hc0 hcs]; exact ENNReal.ofReal_lt_top
  -- the bound at a fixed mode
  set w : Vel → ℝ≥0∞ := fun ζ => ENNReal.ofReal (2 ^ sStar * (12 * Real.pi ^ 2) ^ sStar *
    (nk k ^ 2) ^ sStar) * Ψ k ζ ^ 2 + ENNReal.ofReal (2 ^ sStar * 2 ^ sStar *
    (1 + ‖ζ‖ ^ 2) ^ sStar) * Ψ k ζ ^ 2 with hw
  have hwm : Measurable w := by
    refine Measurable.add (measurable_const.mul ((hΨ'.measurable k).pow_const 2)) ?_
    exact (ENNReal.measurable_ofReal.comp (by fun_prop)).mul ((hΨ'.measurable k).pow_const 2)
  have hpt : ∀ η : Vel, ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * (‖lat k‖ ^ 2 + ‖η‖ ^ 2)) ^ sStar *
      ‖phaseCoeff (g t) k η‖ ^ 2) ≤ w ((2 * Real.pi) • η - τ t • Kf k) := by
    intro η
    set ζ := (2 * Real.pi) • η - τ t • Kf k
    have hcoef : ‖phaseCoeff (g t) k η‖ₑ ≤ Ψ k ζ := by
      have := hdom k t ht ζ
      rwa [show ζ + τ t • Kf k = (2 * Real.pi) • η by simp [ζ], coef, ← phaseCoeff_eq_phi] at this
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    calc ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * (‖lat k‖ ^ 2 + ‖η‖ ^ 2)) ^ sStar) *
          ‖phaseCoeff (g t) k η‖ₑ ^ 2
        ≤ ENNReal.ofReal (2 ^ sStar * ((12 * Real.pi ^ 2) ^ sStar * (nk k ^ 2) ^ sStar +
            2 ^ sStar * (1 + ‖ζ‖ ^ 2) ^ sStar)) * Ψ k ζ ^ 2 :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (sobolev_weight_le k ht η)) (pow_le_pow_left' hcoef 2)
      _ = w ζ := by
          simp only [hw]
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2
          ring
  have hk := hΨ'.l2 k
  have hsupk := hΨ'.sup k
  calc ∫⁻ η, ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * (‖lat k‖ ^ 2 + ‖η‖ ^ 2)) ^ sStar *
        ‖phaseCoeff (g t) k η‖ ^ 2)
      ≤ ∫⁻ η, w ((2 * Real.pi) • η - τ t • Kf k) := lintegral_mono hpt
    _ = ENNReal.ofReal (((2 * Real.pi) ^ 3)⁻¹) * ∫⁻ ζ, w ζ := lintegral_comp_two_pi_sub hwm _
    _ ≤ ENNReal.ofReal (((2 * Real.pi) ^ 3)⁻¹) *
        (ENNReal.ofReal (A * M' ^ 2 * ((nk k ^ 2) ^ sStar * ek k ^ 2)) +
          ENNReal.ofReal (A * M' ^ 2 * (I * bk k ^ 2))) := by
        refine mul_le_mul' le_rfl ?_
        have hm1 : Measurable (fun ζ => ENNReal.ofReal (2 ^ sStar * (12 * Real.pi ^ 2) ^ sStar *
            (nk k ^ 2) ^ sStar) * Ψ k ζ ^ 2) :=
          measurable_const.mul ((hΨ'.measurable k).pow_const 2)
        simp only [hw]
        rw [lintegral_add_left hm1]
        refine add_le_add ?_ ?_
        · rw [lintegral_const_mul _ ((hΨ'.measurable k).pow_const 2)]
          refine (mul_le_mul' le_rfl hk).trans ?_
          rw [← ENNReal.ofReal_pow (by have := ek_pos k; positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 2 ^ sStar * (12 * Real.pi ^ 2) ^ sStar ≤ A := by
            rw [hA]
            have : (0 : ℝ) ≤ 2 ^ sStar * 2 ^ sStar := by positivity
            nlinarith
          have : 0 ≤ (nk k ^ 2) ^ sStar * (M' * ek k) ^ 2 := by positivity
          calc 2 ^ sStar * (12 * Real.pi ^ 2) ^ sStar * (nk k ^ 2) ^ sStar * (M' * ek k) ^ 2
              = (2 ^ sStar * (12 * Real.pi ^ 2) ^ sStar) * ((nk k ^ 2) ^ sStar * (M' * ek k) ^ 2) :=
                by ring
            _ ≤ A * ((nk k ^ 2) ^ sStar * (M' * ek k) ^ 2) := by gcongr
            _ = _ := by ring
        · have hb := bk_pos k
          calc ∫⁻ ζ, ENNReal.ofReal (2 ^ sStar * 2 ^ sStar * (1 + ‖ζ‖ ^ 2) ^ sStar) * Ψ k ζ ^ 2
              ≤ ∫⁻ ζ, ENNReal.ofReal (A * M' ^ 2 * bk k ^ 2 *
                  (1 + ‖ζ‖ ^ 2) ^ (-(9 / 2 : ℝ) / 2)) := by
                refine lintegral_mono fun ζ => ?_
                have hz : 0 ≤ bracket ζ ^ (-6 : ℝ) := (bracket_rpow_neg_six_pos ζ).le
                refine (mul_le_mul' le_rfl (pow_le_pow_left' (hsupk ζ) 2)).trans ?_
                rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                refine ENNReal.ofReal_le_ofReal ?_
                rw [← weight_mul_sq ζ]
                have h1 : 2 ^ sStar * 2 ^ sStar ≤ A := by
                  rw [hA]
                  have : (0 : ℝ) ≤ 2 ^ sStar * (12 * Real.pi ^ 2) ^ sStar := by positivity
                  nlinarith
                have : 0 ≤ (1 + ‖ζ‖ ^ 2) ^ sStar * (M' * bk k * bracket ζ ^ (-6 : ℝ)) ^ 2 := by
                  positivity
                calc 2 ^ sStar * 2 ^ sStar * (1 + ‖ζ‖ ^ 2) ^ sStar *
                      (M' * bk k * bracket ζ ^ (-6 : ℝ)) ^ 2
                    = (2 ^ sStar * 2 ^ sStar) *
                      ((1 + ‖ζ‖ ^ 2) ^ sStar * (M' * bk k * bracket ζ ^ (-6 : ℝ)) ^ 2) := by ring
                  _ ≤ A * ((1 + ‖ζ‖ ^ 2) ^ sStar * (M' * bk k * bracket ζ ^ (-6 : ℝ)) ^ 2) := by
                    gcongr
                  _ = _ := by ring
            _ = ENNReal.ofReal (A * M' ^ 2 * (I * bk k ^ 2)) := by
                rw [← ofReal_integral_eq_lintegral_ofReal (hIint.const_mul _)
                  (Eventually.of_forall fun ζ => by positivity), integral_const_mul]
                congr 1
                ring
    _ = ENNReal.ofReal (c k) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [c]
        ring

end BoltzmannBlowup.Torus
