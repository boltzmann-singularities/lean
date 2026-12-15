module

public import BoltzmannBlowup.Torus.Fourier.LinesSum

/-!
# The volume estimate for the gain with strict improvement

This is the volume estimate for the gain used in the proof of `eq:leading`
(4.7). If the inputs satisfy the four estimates `eq:four` (4.3) with constant
`M`, the time and volume integral of the gain majorant in Bobylev's formula
`eq:bob` (4.1) is `O(M² d_k n_k^{-3/10})` (`volGain_gain_volume`).

The proof follows `Fourier.LinesPair.freqLines_H_l1` and
`Fourier.LinesSum.freqLines_sum_l1`. The two bounds `b_p` (shifted supremum on
planes) and `d_p / |K_p·ω|` (sweeping of planes) are interpolated with
exponents `1/5, 4/5` instead of `1/4, 3/4`:
`b_p^{1/5} (d_p/|K_p|)^{4/5} |e·ω|^{-4/5} ≤ C d_p n_p^{-3/10} |e·ω|^{-4/5}`,
which is integrable in the angle.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

variable {Ψ : Lattice → Vel → ℝ≥0∞}

/-! ### Elementary inequalities -/

/-- The interpolation `min(D N^{5/2}, D/(K t)) ≤ D N^{-3/10} t^{-4/5}` for `N ≤ K`. -/
private theorem volGain_interp {f : ℝ≥0∞} {D N K t : ℝ} (hD : 0 < D) (hN : 0 < N) (hNK : N ≤ K)
    (ht : 0 < t) (h1 : f ≤ ENNReal.ofReal (D * N ^ (5 / 2 : ℝ)))
    (h2 : f ≤ ENNReal.ofReal (D / (K * t))) :
    f ≤ ENNReal.ofReal (D * N ^ (-(3 / 10 : ℝ))) * (ENNReal.ofReal t) ^ (-(4 / 5 : ℝ)) := by
  have h2' : f ≤ ENNReal.ofReal (D / (N * t)) :=
    h2.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hD.le (by positivity)
      (mul_le_mul_of_nonneg_right hNK ht.le)))
  have hmin : f ≤ ENNReal.ofReal (min (D * N ^ (5 / 2 : ℝ)) (D / (N * t))) := by
    rw [ENNReal.ofReal_min]; exact le_min h1 h2'
  refine hmin.trans ?_
  rw [ENNReal.ofReal_rpow_of_pos ht, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set x := D * N ^ (5 / 2 : ℝ)
  set y := D / (N * t)
  have hx : 0 < x := by positivity
  have hy : 0 < y := by positivity
  have hgm : min x y ≤ x ^ (1 / 5 : ℝ) * y ^ (4 / 5 : ℝ) := by
    rcases le_total x y with h | h
    · rw [min_eq_left h]
      calc x = x ^ (1 / 5 : ℝ) * x ^ (4 / 5 : ℝ) := by
            rw [← Real.rpow_add hx]; norm_num
        _ ≤ _ := by gcongr
    · rw [min_eq_right h]
      calc y = y ^ (1 / 5 : ℝ) * y ^ (4 / 5 : ℝ) := by
            rw [← Real.rpow_add hy]; norm_num
        _ ≤ _ := by gcongr
  refine hgm.trans (le_of_eq ?_)
  simp only [x, y]
  rw [Real.mul_rpow hD.le (by positivity), ← Real.rpow_mul hN.le,
    Real.div_rpow hD.le (by positivity), Real.mul_rpow hN.le ht.le, Real.rpow_neg ht.le]
  have hD1 : D ^ (1 / 5 : ℝ) * D ^ (4 / 5 : ℝ) = D := by
    rw [← Real.rpow_add hD]; norm_num
  have hN1 : N ^ ((5 / 2 : ℝ) * (1 / 5)) = N ^ (-(3 / 10 : ℝ)) * N ^ (4 / 5 : ℝ) := by
    rw [← Real.rpow_add hN]; norm_num
  rw [hN1]
  have hNp : 0 < N ^ (4 / 5 : ℝ) := Real.rpow_pos_of_pos hN _
  have htp : 0 < t ^ (4 / 5 : ℝ) := Real.rpow_pos_of_pos ht _
  rw [div_eq_mul_inv (D ^ (4 / 5 : ℝ)), mul_inv]
  calc D ^ (1 / 5 : ℝ) * (N ^ (-(3 / 10 : ℝ)) * N ^ (4 / 5 : ℝ)) *
        (D ^ (4 / 5 : ℝ) * ((N ^ (4 / 5 : ℝ))⁻¹ * (t ^ (4 / 5 : ℝ))⁻¹))
      = (D ^ (1 / 5 : ℝ) * D ^ (4 / 5 : ℝ)) * N ^ (-(3 / 10 : ℝ)) *
          (N ^ (4 / 5 : ℝ) * (N ^ (4 / 5 : ℝ))⁻¹) * (t ^ (4 / 5 : ℝ))⁻¹ := by ring
    _ = _ := by rw [hD1, mul_inv_cancel₀ hNp.ne', mul_one]

/-- `b_k ≤ d_k n_k^{5/2}`, since `b_k / d_k = n_k R_k ≤ n_k^{5/2}`. -/
private theorem volGain_bk_le (k : Lattice) : bk k ≤ dk k * nk k ^ (5 / 2 : ℝ) := by
  have hn := nk_pos k
  have hL := one_lt_Lk k
  have hR : Rk k ≤ nk k ^ (3 / 2 : ℝ) := by
    unfold Rk
    have h1 : Lk k ^ (-(1 / 16 : ℝ)) ≤ 1 := freqLines_Lk_rpow_le_one k (by norm_num)
    have h2 : 0 < nk k ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
    nlinarith
  have e : dk k * nk k ^ (5 / 2 : ℝ) = bk k * (nk k ^ (5 / 2 : ℝ) / (nk k * Rk k)) := by
    have := Rk_pos k
    unfold dk ck; field_simp
  rw [e]
  have h5 : nk k ^ (5 / 2 : ℝ) = nk k * nk k ^ (3 / 2 : ℝ) := by
    rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hn, Real.rpow_one]
  have hRp := Rk_pos k
  have : 1 ≤ nk k ^ (5 / 2 : ℝ) / (nk k * Rk k) := by
    rw [le_div_iff₀ (by positivity), one_mul, h5]
    exact mul_le_mul_of_nonneg_left hR hn.le
  have hb := bk_pos k
  nlinarith

/-- The improved sequence `x_k = d_k n_k^{-3/10}`. -/
def volGainX (k : Lattice) : ℝ := dk k * nk k ^ (-(3 / 10 : ℝ))

/-- Positivity of `x_k`. -/
private theorem volGainX_pos (k : Lattice) : 0 < volGainX k :=
  mul_pos (dk_pos k) (Real.rpow_pos_of_pos (nk_pos k) _)

/-- Closed form `x_k = n_k^{-29/5} L_k^{-67/80}`. -/
private theorem volGainX_eq (k : Lattice) :
    volGainX k = nk k ^ (-(29 / 5 : ℝ)) * Lk k ^ (-(67 / 80 : ℝ)) := by
  have hn := nk_pos k
  unfold volGainX
  rw [freqLines_dk_eq]
  calc _ = (nk k ^ (-(11 / 2 : ℝ)) * nk k ^ (-(3 / 10 : ℝ))) * Lk k ^ (-(67 / 80 : ℝ)) := by
        ring
    _ = _ := by rw [← Real.rpow_add hn]; norm_num

/-- `x` is quasi-monotone. -/
private theorem volGain_qm : FreqLinesQM volGainX (2 ^ ((29 / 5 : ℝ) + 67 / 80)) := fun a k h => by
  rw [volGainX_eq, volGainX_eq]; exact freqLines_qm (by norm_num) (by norm_num) h

/-! ### The pair estimate -/

/-- Volume estimate for the projected gain of the pair `(a, b)` with the strict
improvement: `C d_a n_a^{-3/10} c_b`. -/
theorem volGain_H_l1 : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {Ψ : Lattice → Vel → ℝ≥0∞},
    MajorantBounds 1 Ψ → ∀ (a b : Lattice) (V : Vel),
    ∫⁻ ζ, ∫⁻ s in Icc (0 : ℝ) 2, freqLinesH Ψ a b V s ζ ≤
      C * ENNReal.ofReal (volGainX a * ck b) := by
  set c := 2 * freqLinesCp + 1 with hc
  have hc1 : 1 ≤ c := by have := freqLinesCp_nonneg; linarith
  refine ⟨ENNReal.ofReal (5 * c + 2 * freqLinesCp * (bk 0 / volGainX 0)), ENNReal.ofReal_ne_top, ?_⟩
  intro Ψ hΨ a b V
  have hda := dk_pos a
  have hxa := volGainX_pos a
  have hcb := ck_pos b
  have hCp := freqLinesCp_nonneg
  unfold freqLinesH
  rw [freqLines_swap3 (μ := volume) (ν := volume.restrict (Icc (0 : ℝ) 2)) (ρ := scattering)
    (G := fun ζ s ω => freqLinesG Ψ a b V ζ s ω) (freqLinesG_measurable hΨ a b V)]
  -- the inner volume integral
  have hin : ∀ ω (s : ℝ), ∫⁻ ζ, freqLinesG Ψ a b V ζ s ω ≤
      (∫⁻ p : (Submodule.span ℝ {ω.val})ᗮ, Ψ a ((p : Vel) + -(τ s • Kf a))) *
        ENNReal.ofReal (ck b) := by
    intro ω s
    have h := freqLinesG_volume hΨ a b V s ω 1
    simp only [pow_one] at h
    rw [h]
    exact mul_le_mul' le_rfl (freqLines_line hΨ b _ _ (freqLines_sphere_norm ω))
  have hJ : ∀ ω : sphere (0 : Vel) 1,
      ∫⁻ s in Icc (0 : ℝ) 2, ∫⁻ ζ, freqLinesG Ψ a b V ζ s ω ≤
        (∫⁻ s in Icc (0 : ℝ) 2, ∫⁻ p : (Submodule.span ℝ {ω.val})ᗮ,
          Ψ a ((p : Vel) + -(τ s • Kf a))) * ENNReal.ofReal (ck b) := by
    intro ω
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun s => hin ω s
  refine (lintegral_mono hJ).trans ?_
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  by_cases ha : a = 0
  · calc (∫⁻ (ω : sphere (0 : Vel) 1), (∫⁻ s in Icc (0 : ℝ) 2, ∫⁻ p : (Submodule.span ℝ {ω.val})ᗮ,
          Ψ a ((p : Vel) + -(τ s • Kf a))) ∂scattering) * ENNReal.ofReal (ck b)
        ≤ (∫⁻ _ω : sphere (0 : Vel) 1, ENNReal.ofReal (2 * bk a * freqLinesCp) ∂scattering) *
            ENNReal.ofReal (ck b) :=
          mul_le_mul' (lintegral_mono fun ω =>
            freqLines_time_plane hΨ a (freqLines_sphere_norm ω)) le_rfl
      _ = ENNReal.ofReal (2 * bk a * freqLinesCp) * ENNReal.ofReal (ck b) := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by have := bk_pos a; positivity),
            ← ENNReal.ofReal_mul (by have := bk_pos 0; have := volGainX_pos 0; positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          subst ha
          have hx0 := volGainX_pos 0
          have h1 : 0 ≤ 5 * c * (volGainX 0 * ck b) := by positivity
          have h2 : 2 * bk 0 * freqLinesCp * ck b =
              2 * freqLinesCp * (bk 0 / volGainX 0) * (volGainX 0 * ck b) := by
            field_simp
          nlinarith
  · have hK1 : 1 ≤ ‖Kf a‖ := freqLines_one_le_norm_Kf ha
    have hK0 : Kf a ≠ 0 := by
      intro h; rw [h, norm_zero] at hK1; linarith
    obtain ⟨e, he, hKe⟩ : ∃ e : Vel, ‖e‖ = 1 ∧ ∀ ω : Vel, |⟪Kf a, ω⟫| = ‖Kf a‖ * |⟪e, ω⟫| :=
      ⟨_, freqLines_unit_norm hK0, freqLines_inner_unit hK0⟩
    have hbd : ∀ ω : sphere (0 : Vel) 1,
        ∫⁻ s in Icc (0 : ℝ) 2, ∫⁻ p : (Submodule.span ℝ {ω.val})ᗮ,
          Ψ a ((p : Vel) + -(τ s • Kf a)) ≤
        ENNReal.ofReal (c * dk a * nk a ^ (-(3 / 10 : ℝ))) *
          (ENNReal.ofReal |⟪e, ω.val⟫|) ^ (-(4 / 5 : ℝ)) := by
      intro ω
      have hω := freqLines_sphere_norm ω
      by_cases ht : ⟪e, ω.val⟫ = 0
      · rw [ht, abs_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by norm_num),
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by
            have := Real.rpow_pos_of_pos (nk_pos a) (-(3 / 10 : ℝ)); positivity)).ne']
        exact le_top
      have htp : 0 < |⟪e, ω.val⟫| := abs_pos.mpr ht
      refine volGain_interp (K := ‖Kf a‖) (by positivity) (nk_pos a) (freqLines_nk_le_norm_Kf ha)
        htp ?_ ?_
      · refine (freqLines_time_plane hΨ a hω).trans (ENNReal.ofReal_le_ofReal ?_)
        have h3 := volGain_bk_le a
        have h4 : 0 ≤ bk a := (bk_pos a).le
        have h5 : 0 ≤ dk a * nk a ^ (5 / 2 : ℝ) := by
          have := Real.rpow_pos_of_pos (nk_pos a) (5 / 2 : ℝ); positivity
        nlinarith
      · have hKw : ⟪Kf a, ω.val⟫ ≠ 0 := by
          intro h
          have := hKe ω.val
          rw [h, abs_zero] at this
          have h5 : |⟪e, ω.val⟫| = 0 := by
            rcases mul_eq_zero.mp this.symm with h6 | h6
            · rw [h6] at hK1; linarith
            · exact h6
          exact ht (abs_eq_zero.mp h5)
        refine (freqLines_time_sweep (hΨ.measurable a) a hω hKw).trans ?_
        rw [hKe]
        calc (ENNReal.ofReal (‖Kf a‖ * |⟪e, ω.val⟫|))⁻¹ * ∫⁻ x, Ψ a x
            ≤ (ENNReal.ofReal (‖Kf a‖ * |⟪e, ω.val⟫|))⁻¹ * ENNReal.ofReal (dk a) :=
              mul_le_mul' le_rfl (freqLines_l1 hΨ a)
          _ = ENNReal.ofReal (dk a / (‖Kf a‖ * |⟪e, ω.val⟫|)) := by
              rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
                div_eq_mul_inv, mul_comm]
          _ ≤ _ := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
              (by nlinarith) (by positivity))
    have hxe : c * dk a * nk a ^ (-(3 / 10 : ℝ)) = c * volGainX a := by unfold volGainX; ring
    calc (∫⁻ (ω : sphere (0 : Vel) 1), (∫⁻ s in Icc (0 : ℝ) 2, ∫⁻ p : (Submodule.span ℝ {ω.val})ᗮ,
          Ψ a ((p : Vel) + -(τ s • Kf a))) ∂scattering) * ENNReal.ofReal (ck b)
        ≤ (∫⁻ ω, ENNReal.ofReal (c * dk a * nk a ^ (-(3 / 10 : ℝ))) *
            (ENNReal.ofReal |⟪e, ω.val⟫|) ^ (-(4 / 5 : ℝ)) ∂scattering) *
            ENNReal.ofReal (ck b) := mul_le_mul' (lintegral_mono hbd) le_rfl
      _ ≤ (ENNReal.ofReal (c * volGainX a) * ENNReal.ofReal (1 / (1 - 4 / 5))) *
            ENNReal.ofReal (ck b) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hxe]
          exact mul_le_mul' (mul_le_mul' le_rfl
            (freqLines_angular_inner he (by norm_num) (by norm_num))) le_rfl
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by have := bk_pos 0; have := volGainX_pos 0; positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h0 : 0 ≤ 2 * freqLinesCp * (bk 0 / volGainX 0) * (volGainX a * ck b) := by
            have := bk_pos 0; have := volGainX_pos 0; positivity
          norm_num
          nlinarith [mul_pos hxa hcb]

/-! ### Summation over the pairs -/

/-- The gain half of `bobylevMajorant` (the same expression as `leadSignGainMaj`). -/
def volGainGainMaj (Ψ : Lattice → Vel → ℝ≥0∞) (k : Lattice) (s : ℝ) (η : Vel) : ℝ≥0∞ :=
  ∑' p : Lattice, ∫⁻ σ, Ψ p (postV η 0 σ.val - τ s • Kf p) *
      Ψ (k - p) (postW η 0 σ.val - τ s • Kf (k - p)) ∂scattering

/-- The gain majorant at `η = ζ + τ K_k` is dominated by the ordered projected
gains. -/
private theorem volGain_gain_le (hΨ : MajorantBounds 1 Ψ) (k : Lattice) (s : ℝ) (ζ : Vel) :
    volGainGainMaj Ψ k s (ζ + τ s • Kf k) ≤ ∑' p, freqLinesGain Ψ k p s ζ := by
  unfold volGainGainMaj
  refine tsum_le_tsum fun p => ?_
  unfold freqLinesGain freqLinesOrd
  split_ifs
  · exact freqLines_gain_le₁ hΨ k p s ζ
  · exact freqLines_gain_le₂ hΨ k p s ζ

/-- The volume estimate for `M = 1`. -/
private theorem volGain_sum_one : ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ψ : Lattice → Vel → ℝ≥0∞},
    MajorantBounds 1 Ψ → ∀ k,
    ∫⁻ ζ, ∫⁻ s in Icc (0 : ℝ) 2, volGainGainMaj Ψ k s (ζ + τ s • Kf k) ≤
      ENNReal.ofReal (B * volGainX k) := by
  obtain ⟨C, hC, hpair⟩ := volGain_H_l1
  set A := C.toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  set B := 2 ^ ((29 / 5 : ℝ) + 67 / 80) * (2 * ∑' p, (2 * A * ck p))
  have hB : 0 ≤ B := by
    have : 0 ≤ ∑' p, (2 * A * ck p) := tsum_nonneg fun p => by have := ck_pos p; positivity
    positivity
  refine ⟨B, hB, fun {Ψ} hΨ k => ?_⟩
  have hg : ∀ p, Measurable fun q : ℝ × Vel => freqLinesGain Ψ k p q.1 q.2 :=
    freqLinesGain_measurable hΨ k
  have key : ∀ a b : Lattice, 2 * ∫⁻ ζ, ∫⁻ s in Icc (0 : ℝ) 2, freqLinesH Ψ a b (Kf k) s ζ ≤
      ENNReal.ofReal (volGainX a * (2 * A * ck b)) := by
    intro a b
    refine (mul_le_mul' le_rfl ((hpair hΨ a b (Kf k)).trans
      (freqLines_const_le hC le_rfl (mul_pos (volGainX_pos a) (ck_pos b)).le))).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  calc ∫⁻ ζ, ∫⁻ s in Icc (0 : ℝ) 2, volGainGainMaj Ψ k s (ζ + τ s • Kf k)
      ≤ ∫⁻ ζ, ∫⁻ s in Icc (0 : ℝ) 2, ∑' p, freqLinesGain Ψ k p s ζ :=
        lintegral_mono fun ζ => lintegral_mono fun s => volGain_gain_le hΨ k s ζ
    _ = ∫⁻ ζ, ∑' p, ∫⁻ s in Icc (0 : ℝ) 2, freqLinesGain Ψ k p s ζ :=
        lintegral_congr fun ζ => lintegral_tsum fun p =>
          ((hg p).comp (measurable_id.prodMk measurable_const)).aemeasurable
    _ = ∑' p, ∫⁻ ζ, ∫⁻ s in Icc (0 : ℝ) 2, freqLinesGain Ψ k p s ζ :=
        lintegral_tsum fun p => (freqLines_int_measurable (hg p) measurable_id).aemeasurable
    _ ≤ ENNReal.ofReal (2 ^ ((29 / 5 : ℝ) + 67 / 80) * volGainX k * (2 * ∑' p, (2 * A * ck p))) := by
      refine freqLines_conv_e k (by positivity) volGain_qm (fun p => (volGainX_pos p).le)
        (fun p => by have := ck_pos p; positivity)
        (freqLines_ck_summable.mul_left (2 * A)) fun p => ?_
      have he : ∫⁻ ζ, ∫⁻ s in Icc (0 : ℝ) 2, freqLinesGain Ψ k p s ζ =
          2 * ∫⁻ ζ, ∫⁻ s in Icc (0 : ℝ) 2,
            freqLinesH Ψ (freqLinesOrd k p).1 (freqLinesOrd k p).2 (Kf k) s ζ := by
        unfold freqLinesGain
        simp_rw [lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
      rw [he]
      by_cases h : ‖lat (k - p)‖ ≤ ‖lat p‖
      · have ho : freqLinesOrd k p = (p, k - p) := by unfold freqLinesOrd; simp [h]
        rw [ho]
        exact Or.inl ⟨h, key _ _⟩
      · have ho : freqLinesOrd k p = (k - p, p) := by unfold freqLinesOrd; simp [h]
        rw [ho]
        exact Or.inr ⟨(not_le.mp h).le, key _ _⟩
    _ = ENNReal.ofReal (B * volGainX k) := by congr 1; simp only [B]; ring

/-- The gain majorant is quadratic. -/
private theorem volGain_gainMaj_smul (c : ℝ≥0∞) (hc : c ≠ ⊤) (Ψ : Lattice → Vel → ℝ≥0∞) (k : Lattice)
    (s : ℝ) (η : Vel) :
    volGainGainMaj (fun p ζ => c * Ψ p ζ) k s η = c ^ 2 * volGainGainMaj Ψ k s η := by
  unfold volGainGainMaj
  rw [← ENNReal.tsum_mul_left]
  congr 1
  funext p
  have : ∀ a b : ℝ≥0∞, c * a * (c * b) = c ^ 2 * (a * b) := fun a b => by ring
  simp_rw [this]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc)]

/-- The volume estimate of §4.3 for the gain with the strict improvement
`n_k^{-3/10}` over `d_k`, for general `M`. -/
theorem volGain_gain_volume : ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℝ) (Ψ : Lattice → Vel → ℝ≥0∞),
    0 ≤ M → MajorantBounds M Ψ → ∀ k : Lattice,
    ∫⁻ ζ, ∫⁻ s in Icc (0 : ℝ) 2, volGainGainMaj Ψ k s (ζ + τ s • Kf k) ≤
      ENNReal.ofReal (C * M ^ 2 * dk k * nk k ^ (-(3 / 10 : ℝ))) := by
  obtain ⟨B, hB, hmain⟩ := volGain_sum_one
  refine ⟨B, hB, fun M Ψ hM hΨ k => ?_⟩
  rcases hM.eq_or_lt with hM0 | hMpos
  · subst hM0
    have h0 : ∀ p x, Ψ p x = 0 := fun p x =>
      le_antisymm ((hΨ.sup p x).trans (by simp)) bot_le
    have hs : ∀ s η, volGainGainMaj Ψ k s η = 0 := by
      intro s η
      unfold volGainGainMaj
      simp [h0]
    simp [hs]
  · set Ψ' : Lattice → Vel → ℝ≥0∞ := fun p ζ => ENNReal.ofReal M⁻¹ * Ψ p ζ
    have hΨ' : MajorantBounds 1 Ψ' := by
      have := freqLines_bounds_smul hΨ (inv_nonneg.mpr hM)
      rwa [inv_mul_cancel₀ hMpos.ne'] at this
    have hΨe : Ψ = fun p ζ => ENNReal.ofReal M * Ψ' p ζ := by
      funext p ζ
      simp only [Ψ']
      rw [← mul_assoc, ← ENNReal.ofReal_mul hM, mul_inv_cancel₀ hMpos.ne', ENNReal.ofReal_one,
        one_mul]
    have hsc : ∀ s η, volGainGainMaj Ψ k s η = ENNReal.ofReal (M ^ 2) * volGainGainMaj Ψ' k s η := by
      intro s η
      rw [hΨe, volGain_gainMaj_smul _ ENNReal.ofReal_ne_top, ENNReal.ofReal_pow hM]
    simp_rw [hsc]
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl (hmain hΨ' k)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (sq_nonneg M)]
    congr 1
    unfold volGainX
    ring

end BoltzmannBlowup.Torus
