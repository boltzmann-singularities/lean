module

public import BoltzmannBlowup.Torus.Losses.Leading
public import BoltzmannBlowup.Torus.Losses.SignSequence

/-!
# The sign of the leading coefficient

This file proves `eq:sign` (4.9) in the form `loss_sign`:
`Re(e^{-iτK_k·v} f_k(t,v)) ≤ -c₁ d² d_k` for `|k| ≥ K₀`, `|v| ≤ 1` and
`0 ≤ 1-t ≤ c₀ |k|^{-5/2} L(|k|)^{1/16}`.

The proof combines the expansion `eq:leading` (4.7) (`leadSign_expansion`),
the slice bound `eq:slice` (4.8) (`leadSign_slice`) and the elementary
estimates of `Losses.SignSequence`. In
`e^{-iτK·v} f_k = d F_k(v) - d² ∑_p F_p(v) J_{k-p}(t,v) + O(d²(d + n_k^{-3/10}) d_k)`
the datum term `F_k(v)` is Gaussian in `|k|`, and so are the terms with
`|p| ≥ |k|/2`. The terms with `0 < |p| < |k|/2` have non-negative real part.
The term `p = 0` is at least `c_F c_S d_k / 2`, since `τ b_k ≤ 36 c₀ d_k`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

private theorem leadSign_loss_d_eq_dk (k : Lattice) : lossD k = dk k := by
  have hn : 0 < nk k := nk_pos k
  have hL : 0 < Lk k := Real.log_pos (by
    have := Real.add_one_le_exp 1; have := nk_pos k; linarith)
  simp only [dk, ck, bk, Rk]
  rw [show lossD k = nk k ^ (-(11 / 2 : ℝ)) * Lk k ^ (-(67 / 80 : ℝ)) from rfl, div_div]
  rw [show nk k ^ (-(11 / 2 : ℝ)) = nk k ^ (-3 : ℝ) * nk k ^ (-(3 / 2 : ℝ)) * nk k ^ (-1 : ℝ) by
      rw [← Real.rpow_add hn, ← Real.rpow_add hn]; norm_num,
    show Lk k ^ (-(67 / 80 : ℝ)) = Lk k ^ (-(9 / 10 : ℝ)) * Lk k ^ (1 / 16 : ℝ) by
      rw [← Real.rpow_add hL]; norm_num]
  simp only [Real.rpow_neg hn.le, Real.rpow_neg hL.le, Real.rpow_one]
  have h1 : 0 < nk k ^ (3 : ℝ) := by positivity
  have h2 : 0 < nk k ^ (3 / 2 : ℝ) := by positivity
  have h3 : 0 < Lk k ^ (9 / 10 : ℝ) := by positivity
  have h4 : 0 < Lk k ^ (1 / 16 : ℝ) := by positivity
  field_simp

private theorem leadSign_lat_sub (k p : Lattice) : lat (k - p) = lat k - lat p := by
  ext i; simp [lat]

private theorem leadSign_theta (a : ℝ) (ha : 0 < a) :
    Summable fun p : Lattice => Real.exp (-(a * ‖lat p‖ ^ 2)) := by
  have := theta_summable ha 0
  simpa only [zero_sub, norm_neg] using this

/-- A term of the sum with `|p| ≥ |k|/2`: its factor `F_p` is Gaussian in `|p|`, hence
in `|k|`. -/
private theorem leadSign_far_term {F Cb CJ a' x y J : ℝ} (hF : 0 ≤ F)
    (hFle : F ≤ Cb * Real.exp (-(a' * y ^ 2))) (hCJ : 0 ≤ CJ) (hCb : 0 ≤ Cb) (hJ : -CJ ≤ J)
    (ha' : 0 < a') (hx : 0 ≤ x) (hxy : x ≤ 2 * y) :
    -(CJ * Cb * Real.exp (-(a' / 8 * x ^ 2)) * Real.exp (-(a' / 2 * y ^ 2))) ≤ F * J := by
  have hexp : Real.exp (-(a' * y ^ 2)) ≤
      Real.exp (-(a' / 8 * x ^ 2)) * Real.exp (-(a' / 2 * y ^ 2)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have : x ^ 2 ≤ 4 * y ^ 2 := by nlinarith
    nlinarith
  calc -(CJ * Cb * Real.exp (-(a' / 8 * x ^ 2)) * Real.exp (-(a' / 2 * y ^ 2)))
      ≤ -(Cb * Real.exp (-(a' * y ^ 2)) * CJ) := by
        rw [neg_le_neg_iff]
        calc Cb * Real.exp (-(a' * y ^ 2)) * CJ
            ≤ Cb * (Real.exp (-(a' / 8 * x ^ 2)) * Real.exp (-(a' / 2 * y ^ 2))) * CJ := by
              gcongr
          _ = _ := by ring
    _ ≤ -(F * CJ) := by rw [neg_le_neg_iff]; exact mul_le_mul_of_nonneg_right hFle hCJ
    _ = F * -CJ := by ring
    _ ≤ F * J := mul_le_mul_of_nonneg_left hJ hF

/-- The sign (4.9) with `N = |k|`. -/
theorem loss_sign : LossGapSign := by
  obtain ⟨εX, hεX, hεX₁, CX, hCX, hX⟩ := leadSign_expansion
  obtain ⟨cS, KS, hcS, hS⟩ := leadSign_slice
  obtain ⟨cF, Cb, a, hcF, hCb, ha, hamp⟩ := leadSign_amp_bounds
  obtain ⟨CJ, hCJ, hJ⟩ := leadSign_J_bounds
  set c : ℝ := cF * cS / 2 with hc_def
  have hc : 0 < c := by positivity
  refine ⟨min εX (c / (8 * CX + 1)), lt_min hεX (by positivity), (min_le_left _ _).trans hεX₁,
    fun d hd hdε => ?_⟩
  have hdX : d ≤ εX := hdε.trans (min_le_left _ _)
  have hdc : CX * d ≤ c / 8 := by
    have h1 : d ≤ c / (8 * CX + 1) := hdε.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  set a' : ℝ := a * Real.pi ^ 2 with ha'_def
  have ha' : 0 < a' := by positivity
  set Θ : ℝ := ∑' p : Lattice, Real.exp (-(a' / 2 * ‖lat p‖ ^ 2)) with hΘ_def
  have hΘs := leadSign_theta (a' / 2) (by positivity)
  have hΘ : 0 ≤ Θ := tsum_nonneg fun p => (Real.exp_pos _).le
  set E0 : ℝ := CJ * Cb * Θ with hE0_def
  have hE0 : 0 ≤ E0 := by positivity
  obtain ⟨R1, hR1, hR1'⟩ := leadSign_rpow_small hCX (by positivity : 0 < c / 8)
  obtain ⟨R2, hR2, hR2'⟩ := leadSign_exp_small ha' (by positivity : 0 < d * c / (8 * (Cb + 1)))
  obtain ⟨R3, hR3, hR3'⟩ := leadSign_exp_small (by positivity : 0 < a' / 8)
    (by positivity : 0 < c / (8 * (E0 + 1)))
  set c₀ : ℝ := cS / (72 * (CJ + 1)) with hc₀_def
  have hc₀ : 0 < c₀ := by positivity
  have hCJc₀ : CJ * (36 * c₀) ≤ cS / 2 := by
    rw [hc₀_def, show CJ * (36 * (cS / (72 * (CJ + 1)))) = cS / 2 * (CJ / (CJ + 1)) by
      field_simp; ring]
    have : CJ / (CJ + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  refine ⟨c₀, c / 2, max (max 1 (2 * KS)) (max R1 (max R2 R3)), hc₀, by positivity,
    fun t ht k hk hτ v hv => ?_⟩
  have hk1 : 1 ≤ ‖lat k‖ := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hkS : 2 * KS ≤ ‖lat k‖ := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have hk1' : R1 ≤ ‖lat k‖ := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hk2' : R2 ≤ ‖lat k‖ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hk))
  have hk3' : R3 ≤ ‖lat k‖ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hk))
  have hdk := dk_pos k
  rw [leadSign_loss_d_eq_dk]
  have ht2 : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1, ht.2.trans (by norm_num)⟩
  have hτ0 : 0 ≤ 1 - t := by linarith [ht.2]
  -- the amplitudes
  set F : Lattice → ℝ := fun p => amp (Real.pi ^ 2 * ‖lat p‖ ^ 2) v with hF_def
  have hF : ∀ p, 0 ≤ F p ∧ F p ≤ Cb * Real.exp (-(a' * ‖lat p‖ ^ 2)) := fun p => by
    have := (hamp v hv).2 (Real.pi ^ 2 * ‖lat p‖ ^ 2) (by positivity)
    refine ⟨this.1, this.2.trans_eq ?_⟩
    rw [ha'_def, mul_assoc]
  have hF0 : cF ≤ F 0 := by
    have := (hamp v hv).1
    simpa [hF_def, leadSign_lat_zero] using this
  -- the lower bound for `Re J_j(t,v)` when `|j| ≍ |k|`
  have hJlow : ∀ j : Lattice, ‖lat j‖ ≤ 2 * ‖lat k‖ → ‖lat k‖ ≤ 2 * ‖lat j‖ →
      cS / 2 * dk j ≤ (leadSignJ j t v).re := by
    intro j hjk hkj
    have hjS : KS ≤ ‖lat j‖ := by linarith
    have h1 := hS j hjS v hv
    have h2 := (hJ j v t ht).2
    have h3 : (1 - t) * bk j ≤ 36 * c₀ * dk j := leadSign_tau_bk hjk hkj hk1 hc₀.le hτ
    have h4 : (leadSignJ j 1 v).re - (leadSignJ j t v).re ≤ CJ * (1 - t) * bk j := by
      have := Complex.re_le_norm (leadSignJ j 1 v - leadSignJ j t v)
      rw [Complex.sub_re] at this; linarith
    have h5 : CJ * (1 - t) * bk j ≤ cS / 2 * dk j := by
      have := dk_pos j
      calc CJ * (1 - t) * bk j = CJ * ((1 - t) * bk j) := by ring
        _ ≤ CJ * (36 * c₀ * dk j) := mul_le_mul_of_nonneg_left h3 hCJ
        _ = CJ * (36 * c₀) * dk j := by ring
        _ ≤ cS / 2 * dk j := mul_le_mul_of_nonneg_right hCJc₀ this.le
    linarith
  -- the terms of the sum
  set T : Lattice → ℂ := fun p => (F p : ℂ) * leadSignJ (k - p) t v with hT_def
  set E : ℝ := CJ * Cb * Real.exp (-(a' / 8 * ‖lat k‖ ^ 2)) with hE_def
  have hJn : ∀ j, ‖leadSignJ j t v‖ ≤ CJ := fun j =>
    (hJ j v t ht).1.trans (by
      have := leadSign_bk_le_one j; have := bk_pos j; nlinarith)
  have hTs : Summable T := by
    refine Summable.of_norm_bounded (g := fun p => CJ * Cb * Real.exp (-(a' * ‖lat p‖ ^ 2)))
      ((leadSign_theta a' ha').mul_left _) fun p => ?_
    rw [hT_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hF p).1]
    calc F p * ‖leadSignJ (k - p) t v‖ ≤ Cb * Real.exp (-(a' * ‖lat p‖ ^ 2)) * CJ :=
          mul_le_mul (hF p).2 (hJn _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hterm : ∀ p : Lattice, (if p = 0 then c * dk k else 0) -
      E * Real.exp (-(a' / 2 * ‖lat p‖ ^ 2)) ≤ (T p).re := by
    intro p
    have hTre : (T p).re = F p * (leadSignJ (k - p) t v).re := Complex.re_ofReal_mul _ _
    rw [hTre]
    have hEp : 0 ≤ E * Real.exp (-(a' / 2 * ‖lat p‖ ^ 2)) := by positivity
    by_cases hp : ‖lat k‖ ≤ 2 * ‖lat p‖
    · -- `|p| ≥ |k|/2`: Gaussian in `|k|`
      have hp0 : p ≠ 0 := by
        rintro rfl; rw [leadSign_lat_zero, norm_zero] at hp; linarith
      simp only [hp0, ↓reduceIte, zero_sub]
      have hre : -CJ ≤ (leadSignJ (k - p) t v).re := by
        have := Complex.abs_re_le_norm (leadSignJ (k - p) t v)
        have := hJn (k - p)
        linarith [neg_abs_le (leadSignJ (k - p) t v).re]
      rw [hE_def]
      exact leadSign_far_term (hF p).1 (hF p).2 hCJ hCb hre ha' (norm_nonneg _) hp
    · -- `|p| < |k|/2`: `|k - p| ≍ |k|`
      replace hp := not_le.1 hp
      have hkp := leadSign_lat_sub k p
      have hj1 : ‖lat (k - p)‖ ≤ 2 * ‖lat k‖ := by
        rw [hkp]; linarith [norm_sub_le (lat k) (lat p)]
      have hj2 : ‖lat k‖ ≤ 2 * ‖lat (k - p)‖ := by
        rw [hkp]; linarith [norm_sub_norm_le (lat k) (lat p)]
      have hlow := hJlow (k - p) hj1 hj2
      have hdkp := dk_pos (k - p)
      have hre0 : 0 ≤ (leadSignJ (k - p) t v).re := le_trans (by positivity) hlow
      by_cases hp0 : p = 0
      · subst hp0
        rw [sub_zero] at hlow
        simp only [↓reduceIte, sub_zero]
        calc c * dk k - E * Real.exp (-(a' / 2 * ‖lat 0‖ ^ 2)) ≤ c * dk k := by linarith
          _ = cF * (cS / 2 * dk k) := by rw [hc_def]; ring
          _ ≤ F 0 * (leadSignJ k t v).re := mul_le_mul hF0 hlow (by positivity) (hF 0).1
      · simp only [hp0, ↓reduceIte]
        have := mul_nonneg (hF p).1 hre0
        linarith
  -- the real part of the sum
  have hsum : c * dk k - E * Θ ≤ (∑' p, T p).re := by
    rw [Complex.re_tsum hTs]
    have hs1 : Summable fun p : Lattice => (if p = 0 then c * dk k else 0) := by
      refine summable_of_ne_finset_zero (s := {0}) fun p hp => ?_
      rw [Finset.mem_singleton] at hp; simp only [hp, ↓reduceIte]
    have hs2 : Summable fun p : Lattice => E * Real.exp (-(a' / 2 * ‖lat p‖ ^ 2)) := by
      have := hΘs.mul_left E
      exact this
    have := Summable.tsum_le_tsum hterm (hs1.sub hs2) (Complex.reCLM.summable hTs)
    rw [hs1.tsum_sub hs2, tsum_ite_eq, tsum_mul_left] at this
    exact this
  -- the smallness of `E Θ` and of the datum term
  have hEΘ : E * Θ ≤ c / 8 * dk k := by
    have h := hR3' k hk3'
    have : E * Θ = E0 * Real.exp (-(a' / 8 * ‖lat k‖ ^ 2)) := by
      rw [hE_def, hE0_def]; ring
    rw [this]
    calc E0 * Real.exp (-(a' / 8 * ‖lat k‖ ^ 2)) ≤ E0 * (c / (8 * (E0 + 1)) * dk k) :=
          mul_le_mul_of_nonneg_left h hE0
      _ = c / 8 * dk k * (E0 / (E0 + 1)) := by field_simp
      _ ≤ c / 8 * dk k * 1 := by
          gcongr; rw [div_le_one (by positivity)]; linarith
      _ = c / 8 * dk k := mul_one _
  have hFk : d * F k ≤ d ^ 2 * (c / 8 * dk k) := by
    have h := hR2' k hk2'
    have : F k ≤ d * (c / 8 * dk k) :=
      calc F k ≤ Cb * Real.exp (-(a' * ‖lat k‖ ^ 2)) := (hF k).2
        _ ≤ Cb * (d * c / (8 * (Cb + 1)) * dk k) := mul_le_mul_of_nonneg_left h hCb
        _ = d * (c / 8 * dk k) * (Cb / (Cb + 1)) := by field_simp
        _ ≤ d * (c / 8 * dk k) * 1 := by
            gcongr; rw [div_le_one (by positivity)]; linarith
        _ = d * (c / 8 * dk k) := mul_one _
    calc d * F k ≤ d * (d * (c / 8 * dk k)) := mul_le_mul_of_nonneg_left this hd.le
      _ = _ := by ring
  -- the error of the expansion
  have hn := hR1' k hk1'
  have hX' := hX d hd hdX t ht2 k v
  set X : ℂ := Complex.exp (-(2 * Real.pi * ((1 - t) * ⟪lat k, v⟫) : ℝ) * Complex.I) *
    xCoeff (slabSol d t) k v with hX_def
  have hS_eq : (∑' p, (amp (Real.pi ^ 2 * ‖lat p‖ ^ 2) v : ℂ) * leadSignJ (k - p) t v) =
      ∑' p, T p := rfl
  rw [hS_eq] at hX'
  have herr : CX * d ^ 2 * (d + nk k ^ (-(3 / 10 : ℝ))) * dk k ≤ d ^ 2 * (c / 4 * dk k) := by
    have : CX * (d + nk k ^ (-(3 / 10 : ℝ))) ≤ c / 4 := by
      rw [mul_add]; linarith
    calc CX * d ^ 2 * (d + nk k ^ (-(3 / 10 : ℝ))) * dk k
        = d ^ 2 * (CX * (d + nk k ^ (-(3 / 10 : ℝ)))) * dk k := by ring
      _ ≤ d ^ 2 * (c / 4) * dk k := by gcongr
      _ = _ := by ring
  have hre : X.re = (X - d * F k + d ^ 2 * ∑' p, T p).re + d * F k -
      d ^ 2 * (∑' p, T p).re := by
    have hdi : ((d : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow]; exact Complex.ofReal_im _
    have hdr : ((d : ℂ) ^ 2).re = d ^ 2 := by rw [← Complex.ofReal_pow]; exact Complex.ofReal_re _
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, hdi, hdr]
    ring
  have h1 := Complex.re_le_norm (X - d * F k + d ^ 2 * ∑' p, T p)
  have hY : (X - d * F k + d ^ 2 * ∑' p, T p).re ≤ d ^ 2 * (c / 4 * dk k) :=
    h1.trans (hX'.trans herr)
  have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
  have hsum' : d ^ 2 * (c * dk k - c / 8 * dk k) ≤ d ^ 2 * (∑' p, T p).re :=
    mul_le_mul_of_nonneg_left (by linarith) hd2
  rw [hre]
  nlinarith

end BoltzmannBlowup.Torus
