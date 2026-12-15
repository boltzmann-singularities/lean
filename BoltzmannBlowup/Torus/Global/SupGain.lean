module

public import BoltzmannBlowup.Torus.Global.GainCoefficients

/-!
# The gain bound of §5.3

A step of the uniform supremum bound at the end of §5.3 (`sec:global`).
`bobylevSup_gain_bound`: for a solution on `[2,T]` with the Fourier bound
`eq:four` (4.3) with constant `M`, `Q⁺(f,f)(t) ≤ ε²(C + H(t))` with
`∫_2^T H ≤ C`, where `H(t) = 1024 I₄ M² ∑_{k≠0} (b*b)_k (1 + |τ(t) K_k|²)⁻¹`.
The pointwise bound is the Fourier inversion `bobylevSup_gain_inversion` with
the coefficient bound `gain_coef_L1`. The time integral of `(1+|τ K_k|²)⁻¹`
is `O(1/⟨k⟩)`, and `∑ (b*b)_k/⟨k⟩ < ∞` by the convolution bound `eq:conv`
(4.5) (`fourierBobylev_conv`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- The convolution `(b*b)_k = ∑_p b_p b_{k-p}`. -/
private def bobylevSup_bb (k : Lattice) : ℝ := ∑' p, bk p * bk (k - p)

private theorem bobylevSup_bb_nonneg (k : Lattice) : 0 ≤ bobylevSup_bb k :=
  tsum_nonneg fun p => (mul_pos (bk_pos p) (bk_pos (k - p))).le

/-- The convolution bound (4.5): `(b*b)_k ⟨k⟩^{-1/2} ≤ C b_k`. -/
private theorem bobylevSup_bb_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Lattice,
    bobylevSup_bb k * (Real.sqrt (nk k))⁻¹ ≤ C * bk k := by
  obtain ⟨C, hC, hconv⟩ := fourierBobylev_conv
  refine ⟨C, hC, fun k => ?_⟩
  have hs0 : 0 ≤ (Real.sqrt (nk k))⁻¹ := by positivity
  have hnn : ∀ p, 0 ≤ bk p * bk (k - p) * (Real.sqrt (nk k))⁻¹ := fun p => by
    have := bk_pos p; have := bk_pos (k - p); positivity
  have hsum : Summable (fun p => bk p * bk (k - p) * (Real.sqrt (nk k))⁻¹) :=
    (bobylev_summable_conv k).mul_right _
  have h1 : ENNReal.ofReal (bobylevSup_bb k * (Real.sqrt (nk k))⁻¹) ≤ ENNReal.ofReal (C * bk k) := by
    rw [bobylevSup_bb, ← tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg hnn hsum]
    refine le_trans (tsum_le_tsum fun p => ENNReal.ofReal_le_ofReal ?_) (hconv k)
    have := bk_pos p; have := bk_pos (k - p)
    have h0 : 0 ≤ (Real.sqrt (nk (k - p)))⁻¹ := by positivity
    rw [mul_add]
    have := mul_nonneg (mul_pos (bk_pos p) (bk_pos (k - p))).le h0
    linarith
  exact (ENNReal.ofReal_le_ofReal_iff (by have := bk_pos k; positivity)).mp h1

/-- `b_k ⟨k⟩^{-1/2} ≤ (1+|k|²)^{-7/4}`. -/
private theorem bobylevSup_bk_sqrt_le (k : Lattice) :
    bk k * (Real.sqrt (nk k))⁻¹ ≤ (1 + ‖lat k‖ ^ 2) ^ (-(7 / 4 : ℝ)) := by
  have hn := nk_pos k
  have hL : Lk k ^ (-(9 / 10 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_lt_Lk k).le (by norm_num)
  have hnk : nk k = (1 + ‖lat k‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [nk, bracket, Real.sqrt_eq_rpow]
  have h1 : bk k ≤ nk k ^ (-3 : ℝ) := by
    rw [bk]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hn.le _) hL
  have h2 : (Real.sqrt (nk k))⁻¹ = nk k ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hn.le]
  calc bk k * (Real.sqrt (nk k))⁻¹ ≤ nk k ^ (-3 : ℝ) * nk k ^ (-(1 / 2 : ℝ)) := by
        rw [h2]; exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn.le _)
    _ = (1 + ‖lat k‖ ^ 2) ^ (-(7 / 4 : ℝ)) := by
        rw [← Real.rpow_add hn, hnk, ← Real.rpow_mul (by positivity)]
        norm_num

private theorem bobylevSup_bk_sqrt_summable : Summable (fun k : Lattice => bk k * (Real.sqrt (nk k))⁻¹) :=
  (loss_summable (p := 7 / 4) (by norm_num)).of_nonneg_of_le
    (fun k => by have := bk_pos k; have := nk_pos k; positivity) bobylevSup_bk_sqrt_le

/-- For `|τ| ≥ 1`: `(1 + |τ K_k|²)⁻¹ ≤ ⟨k⟩⁻¹`. -/
private theorem bobylevSup_wt_le {t : ℝ} (ht : 1 ≤ |τ t|) (k : Lattice) :
    bobylevSupWt (τ t • Kf k) ≤ (nk k)⁻¹ := by
  have hn := one_le_nk k
  have hnk2 : nk k ^ 2 = 1 + ‖lat k‖ ^ 2 := by rw [nk, bracket_sq]
  have hnorm : ‖lat k‖ ≤ ‖τ t • Kf k‖ := by
    rw [Kf, smul_smul, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have : 1 ≤ |τ t| * (2 * Real.pi) := by nlinarith [Real.two_le_pi]
    exact le_mul_of_one_le_left (norm_nonneg _) this
  unfold bobylevSupWt
  refine inv_anti₀ (by linarith) ?_
  have h1 : ‖lat k‖ ^ 2 ≤ ‖τ t • Kf k‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  nlinarith

/-- On the whole time line, `∫ (1 + |τ(s) K_m|²)^{-1} ds ≤ ⟨m⟩⁻¹` for `m ≠ 0`. -/
private theorem bobylevSup_time_le {m : Lattice} (hm : m ≠ 0) (t₀ t₁ : ℝ) :
    ∫⁻ s in Icc t₀ t₁, ENNReal.ofReal (bobylevSupWt (τ s • Kf m)) ≤
      ENNReal.ofReal ((nk m)⁻¹) := by
  have hL : 1 ≤ ‖lat m‖ := fourierBobylev_one_le_norm_lat hm
  have hL0 : 0 < ‖lat m‖ := lt_of_lt_of_le one_pos hL
  set R : ℝ := 2 * Real.pi * ‖lat m‖ with hR
  have hR0 : 0 < R := by positivity
  set u : Vel := -(‖lat m‖⁻¹ • lat m) with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hL0.ne']
  set b : Vel := R⁻¹ • Kf m with hb
  have hrw : ∀ s : ℝ, τ s • Kf m = R • (b + s • u) := fun s => by
    have hcoef : R * (s * ‖lat m‖⁻¹) = 2 * Real.pi * s := by rw [hR]; field_simp
    calc τ s • Kf m = Kf m - (2 * Real.pi * s) • lat m := by rw [τ, Kf]; module
      _ = R • (b + s • u) := by
          rw [hb, hu, smul_add, smul_smul R R⁻¹, mul_inv_cancel₀ hR0.ne', one_smul,
            smul_neg, smul_neg, smul_smul s, smul_smul R, hcoef, sub_eq_add_neg]
  calc ∫⁻ s in Icc t₀ t₁, ENNReal.ofReal (bobylevSupWt (τ s • Kf m))
      ≤ ∫⁻ s : ℝ, ENNReal.ofReal (bobylevSupWt (τ s • Kf m)) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ s : ℝ, ENNReal.ofReal ((1 + ‖R • (b + s • u)‖ ^ 2)⁻¹) := by
        congr 1; funext s; rw [bobylevSupWt, hrw]
    _ ≤ ENNReal.ofReal (Real.pi / R) := fourierBobylev_line_w hR0 b u hu1
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hnk : nk m ≤ 1 + ‖lat m‖ := by
          rw [nk, bracket, Real.sqrt_le_left (by positivity)]
          nlinarith [norm_nonneg (lat m)]
        have hπ : Real.pi / R = 1 / (2 * ‖lat m‖) := by rw [hR]; field_simp
        rw [hπ, one_div]
        exact inv_anti₀ (nk_pos m) (by linarith)

/-- §5.3, the gain bound by Fourier inversion of the gain (`bobylev_gain_bound`). -/
theorem bobylevSup_gain_bound (M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (d T E : ℝ) (f₀ : Vel → Vel → ℝ) (G : Gas),
    0 < d → SolBetween d 2 T E f₀ G → (∀ t ∈ Icc 2 T, FourierBound (M * d) (G t) t) →
    ∃ Hf : ℝ → ℝ, (∀ t, 0 ≤ Hf t) ∧ IntegrableOn Hf (Icc 2 T) ∧ (∫ t in Icc 2 T, Hf t) ≤ C ∧
      ∀ t ∈ Icc 2 T, ∀ x v, gain κ G G t x v ≤ d ^ 2 * (C + Hf t) := by
  classical
  obtain ⟨C₄, hC₄, hbb⟩ := bobylevSup_bb_le
  set c : ℝ := 1024 * bobylevSupI4 * M ^ 2 with hc
  have hc0 : 0 ≤ c := by have := bobylevSup_I4_nonneg; positivity
  set Z : ℝ := ∑' k, bk k * (Real.sqrt (nk k))⁻¹ with hZ
  have hZ0 : 0 ≤ Z := tsum_nonneg fun k => by have := bk_pos k; have := nk_pos k; positivity
  set C₂ : ℝ := c * C₄ * Z with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨c * bobylevSup_bb 0 + C₂, by have := bobylevSup_bb_nonneg 0; positivity,
    fun d T E f₀ G hd hG hF => ?_⟩
  -- the time weight
  set a : ℝ → Lattice → ℝ := fun t k => if k = 0 then 0 else
    c * bobylevSup_bb k * bobylevSupWt (τ t • Kf k) with ha
  have ha0 : ∀ t k, 0 ≤ a t k := fun t k => by
    by_cases hk : k = 0
    · simp [ha, hk]
    · simp only [ha, hk, ite_false]
      have := bobylevSup_bb_nonneg k; have := bobylevSup_wt_nonneg (τ t • Kf k); positivity
  set Hf : ℝ → ℝ := fun t => (∑' k, ENNReal.ofReal (a t k)).toReal with hHf
  have hHm : Measurable Hf := by
    refine Measurable.ennreal_toReal (Measurable.tsum fun k => ?_)
    refine ENNReal.measurable_ofReal.comp ?_
    by_cases hk : k = 0
    · simp only [ha, hk, ite_true]; exact measurable_const
    · simp only [ha, hk, ite_false]; unfold bobylevSupWt τ; fun_prop
  -- the lower time integral
  have hlint : ∫⁻ t in Icc 2 T, ENNReal.ofReal (Hf t) ≤ ENNReal.ofReal C₂ := by
    have hterm : ∀ k : Lattice, ∫⁻ t in Icc 2 T, ENNReal.ofReal (a t k) ≤
        ENNReal.ofReal (c * C₄ * (bk k * (Real.sqrt (nk k))⁻¹)) := by
      intro k
      by_cases hk : k = 0
      · simp only [ha, hk, ite_true, ENNReal.ofReal_zero, lintegral_zero]; exact bot_le
      · simp only [ha, hk, ite_false]
        have hbk := bobylevSup_bb_nonneg k
        have hnk := nk_pos k
        calc ∫⁻ t in Icc 2 T, ENNReal.ofReal (c * bobylevSup_bb k * bobylevSupWt (τ t • Kf k))
            = ∫⁻ t in Icc 2 T, ENNReal.ofReal (c * bobylevSup_bb k) *
                ENNReal.ofReal (bobylevSupWt (τ t • Kf k)) := by
              refine lintegral_congr fun t => ?_
              rw [← ENNReal.ofReal_mul (by positivity)]
          _ = ENNReal.ofReal (c * bobylevSup_bb k) * ∫⁻ t in Icc 2 T,
                ENNReal.ofReal (bobylevSupWt (τ t • Kf k)) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (c * bobylevSup_bb k) * ENNReal.ofReal ((nk k)⁻¹) :=
              mul_le_mul' le_rfl (bobylevSup_time_le hk 2 T)
          _ ≤ _ := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have h1 := hbb k
              have hs : 0 < Real.sqrt (nk k) := Real.sqrt_pos.mpr hnk
              have hsq : (nk k)⁻¹ = (Real.sqrt (nk k))⁻¹ * (Real.sqrt (nk k))⁻¹ := by
                rw [← mul_inv, Real.mul_self_sqrt hnk.le]
              have hs' : 0 ≤ (Real.sqrt (nk k))⁻¹ := by positivity
              calc c * bobylevSup_bb k * (nk k)⁻¹
                  = c * (bobylevSup_bb k * (Real.sqrt (nk k))⁻¹) * (Real.sqrt (nk k))⁻¹ := by
                    rw [hsq]; ring
                _ ≤ c * (C₄ * bk k) * (Real.sqrt (nk k))⁻¹ :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hc0) hs'
                _ = _ := by ring
    have hmk : ∀ k : Lattice, Measurable (fun t => ENNReal.ofReal (a t k)) := fun k => by
      refine ENNReal.measurable_ofReal.comp ?_
      by_cases hk : k = 0
      · simp only [ha, hk, ite_true]; exact measurable_const
      · simp only [ha, hk, ite_false]; unfold bobylevSupWt τ; fun_prop
    calc ∫⁻ t in Icc 2 T, ENNReal.ofReal (Hf t)
        ≤ ∫⁻ t in Icc 2 T, ∑' k, ENNReal.ofReal (a t k) :=
          lintegral_mono fun t => ENNReal.ofReal_toReal_le
      _ = ∑' k, ∫⁻ t in Icc 2 T, ENNReal.ofReal (a t k) :=
          lintegral_tsum fun k => (hmk k).aemeasurable
      _ ≤ ∑' k, ENNReal.ofReal (c * C₄ * (bk k * (Real.sqrt (nk k))⁻¹)) := tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' k, c * C₄ * (bk k * (Real.sqrt (nk k))⁻¹)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k => by
            have := bk_pos k; have := nk_pos k; positivity)
            (bobylevSup_bk_sqrt_summable.mul_left _)).symm
      _ = ENNReal.ofReal C₂ := by rw [tsum_mul_left]
  have hHi : IntegrableOn Hf (Icc 2 T) := by
    refine ⟨hHm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun t => ?_)) (lt_of_le_of_lt hlint
      ENNReal.ofReal_lt_top)
    exact Real.eNorm_of_nonneg ENNReal.toReal_nonneg
  refine ⟨Hf, fun t => ENNReal.toReal_nonneg, hHi, ?_, ?_⟩
  · -- the time integral
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t => ENNReal.toReal_nonneg)
      hHm.aestronglyMeasurable]
    refine (ENNReal.toReal_le_of_le_ofReal hC₂0 hlint).trans ?_
    have := bobylevSup_bb_nonneg 0
    nlinarith
  · -- the pointwise bound
    intro t ht x v
    obtain ⟨C', hC'⟩ := hG.profile
    obtain ⟨Mρ, hMρ⟩ := hG.density
    have hslice : BobylevSupSlice (G t) := by
      refine ⟨hG.continuous.comp_continuous (continuous_const.prodMk continuous_id)
        (fun z => ⟨ht, mem_univ _⟩), fun x v => (hG.pos t ht x v).le,
        ⟨Mρ, fun x => (hMρ t ht x).2⟩, ⟨|C' * d|, fun x v => ?_⟩⟩
      have hB1 : B v ≤ 1 := (gronwall_B_le_br v).trans
        (div_le_one_of_le₀ (one_le_pow₀ (gronwall_one_le_br _)) (pow_pos (gronwall_br_pos _) 3).le)
      calc G t x v ≤ C' * d * B v := hC' t ht x v
        _ ≤ |C' * d| * B v := mul_le_mul_of_nonneg_right (le_abs_self _) (B_pos v).le
        _ ≤ |C' * d| * 1 := mul_le_mul_of_nonneg_left hB1 (abs_nonneg _)
        _ = |C' * d| := mul_one _
    have hper : ∀ x v (k : Lattice), G t (x + lat k) v = G t x v :=
      fun x v k => hG.periodic t x v k
    have hN := bobylevSup_N_nonneg (hF t ht)
    have hτ : 1 ≤ |τ t| := by
      rw [τ, abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]
    set A : Lattice → ℝ := fun k => 1024 * bobylevSupI4 * (M * d) ^ 2 * bobylevSup_bb k *
      bobylevSupWt (τ t • Kf k) with hAdef
    have hA0 : ∀ k, 0 ≤ A k := fun k => by
      have := bobylevSup_I4_nonneg; have := bobylevSup_bb_nonneg k
      have := bobylevSup_wt_nonneg (τ t • Kf k); positivity
    have hAle : ∀ k, A k ≤ 1024 * bobylevSupI4 * (M * d) ^ 2 * C₄ *
        (bk k * (Real.sqrt (nk k))⁻¹) := fun k => by
      have hw := bobylevSup_wt_le hτ k
      have hnk := nk_pos k
      have hs : 0 < Real.sqrt (nk k) := Real.sqrt_pos.mpr hnk
      have hsq : (nk k)⁻¹ = (Real.sqrt (nk k))⁻¹ * (Real.sqrt (nk k))⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hnk.le]
      have hs' : 0 ≤ (Real.sqrt (nk k))⁻¹ := by positivity
      have hK : 0 ≤ 1024 * bobylevSupI4 * (M * d) ^ 2 := by have := bobylevSup_I4_nonneg; positivity
      have hbk := bobylevSup_bb_nonneg k
      calc A k ≤ 1024 * bobylevSupI4 * (M * d) ^ 2 * bobylevSup_bb k * (nk k)⁻¹ :=
            mul_le_mul_of_nonneg_left hw (by positivity)
        _ = 1024 * bobylevSupI4 * (M * d) ^ 2 * (bobylevSup_bb k * (Real.sqrt (nk k))⁻¹) *
              (Real.sqrt (nk k))⁻¹ := by rw [hsq]; ring
        _ ≤ 1024 * bobylevSupI4 * (M * d) ^ 2 * (C₄ * bk k) * (Real.sqrt (nk k))⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbb k) hK) hs'
        _ = _ := by ring
    have hAs : Summable A :=
      (bobylevSup_bk_sqrt_summable.mul_left _).of_nonneg_of_le hA0 hAle
    have hinv := hslice.gain_inversion hper hA0 hAs (fun k => hslice.gain_coef_L1 hN (hF t ht) k) x v
    rw [bobylevSup_gain_eq_Q hslice]
    refine hinv.trans ?_
    -- `∑ A = d² (c (b*b)_0 + H(t))`, with `H(t) ≥ 0`
    have hHf : Hf t = ∑' k, a t k := by
      rw [hHf]
      dsimp only
      rw [← ENNReal.ofReal_tsum_of_nonneg (ha0 t) ?_, ENNReal.toReal_ofReal (tsum_nonneg (ha0 t))]
      refine (hAs.div_const (d ^ 2)).of_nonneg_of_le (ha0 t) fun k => ?_
      by_cases hk : k = 0
      · simp only [ha, hk, ite_true]; exact div_nonneg (hA0 0) (by positivity)
      · simp only [ha, hk, ite_false, hAdef]
        rw [le_div_iff₀ (by positivity)]
        apply le_of_eq
        rw [hc]; ring
    have hAz : A 0 = d ^ 2 * (c * bobylevSup_bb 0) := by
      simp only [hAdef, bobylev_Kf_zero, smul_zero, bobylevSupWt, norm_zero, hc]
      ring
    have hrest : ∑' k, (if k = 0 then 0 else A k) = d ^ 2 * ∑' k, a t k := by
      rw [← tsum_mul_left]
      congr 1; funext k
      by_cases hk : k = 0
      · simp [hk, ha]
      · simp only [hk, ha, ite_false, hAdef, hc]; ring
    rw [hAs.tsum_eq_add_tsum_ite 0, hAz, hrest, ← hHf]
    nlinarith [mul_nonneg (sq_nonneg d) hC₂0]

end BoltzmannBlowup.Torus
