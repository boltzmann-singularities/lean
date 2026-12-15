module

public import BoltzmannBlowup.Torus.Losses.SignExpansion
public import BoltzmannBlowup.Torus.Fourier.LinesSequence
public import BoltzmannBlowup.Torus.Losses.Base

/-!
# Elementary estimates for the sign

Estimates on the sequences `eq:sequences` (4.2) and on the free amplitudes,
used in the proof of `eq:sign` (4.9).

* The lower bound `d_k ≥ n_k^{-7}/4`, so Gaussian factors `e^{-a|k|²}` are `o(d_k)`.
* The comparison `τ b_j ≤ 36 c₀ d_j` for `|j| ≍ |k|` and
  `τ ≤ c₀ |k|^{-5/2} L(|k|)^{1/16}`, where `b_j = R_j n_j d_j`.
* Bounds for the free amplitudes `F_p(v) = amp(π²|p|², v)` at `|v| ≤ 1`.
* Bounds for `J_j(t,v)`: `|J_j(t,v)| ≤ C b_j` and
  `|J_j(1,v) - J_j(t,v)| ≤ C (1-t) b_j`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace Nat

namespace BoltzmannBlowup.Torus

/-! ### The sequences -/

/-- `|k| ≤ n_k`. -/
private theorem leadSign_norm_le_nk (k : Lattice) : ‖lat k‖ ≤ nk k := by
  unfold nk bracket
  rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
  linarith

/-- `n_k² = 1 + |k|²`. -/
private theorem leadSign_nk_sq (k : Lattice) : nk k ^ 2 = 1 + ‖lat k‖ ^ 2 := by
  unfold nk bracket
  rw [Real.sq_sqrt (by positivity)]

/-- `d_k ≥ n_k^{-7}/4`. -/
private theorem leadSign_dk_lower (k : Lattice) : (nk k ^ 7)⁻¹ / 4 ≤ dk k := by
  have hn := one_le_nk k
  have hn0 := nk_pos k
  have hL := one_lt_Lk k
  have hL4 := Lk_le k
  rw [freqLines_dk_eq]
  have h1 : nk k ^ (-6 : ℝ) ≤ nk k ^ (-(11 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have h2 : Lk k ^ (-1 : ℝ) ≤ Lk k ^ (-(67 / 80 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)
  have h3 : (4 * nk k)⁻¹ ≤ Lk k ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]
    exact inv_anti₀ (by linarith) hL4
  have h4 : nk k ^ (-6 : ℝ) = (nk k ^ 6)⁻¹ := by
    rw [Real.rpow_neg hn0.le]; norm_cast
  calc (nk k ^ 7)⁻¹ / 4 = nk k ^ (-6 : ℝ) * (4 * nk k)⁻¹ := by
        rw [h4]; field_simp
    _ ≤ nk k ^ (-(11 / 2 : ℝ)) * Lk k ^ (-(67 / 80 : ℝ)) := by
        have : 0 ≤ (4 * nk k)⁻¹ := by positivity
        have : 0 ≤ nk k ^ (-(11 / 2 : ℝ)) := by positivity
        exact mul_le_mul h1 (h3.trans h2) (by positivity) this

/-- Gaussian factors are small compared with `d_k`. -/
theorem leadSign_exp_small {a : ℝ} (ha : 0 < a) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ k : Lattice, R ≤ ‖lat k‖ → Real.exp (-(a * ‖lat k‖ ^ 2)) ≤ η * dk k := by
  set B : ℝ := 64 * (5 ! : ℝ) / (a ^ 5 * η)
  refine ⟨max 1 (Real.sqrt B), le_max_left _ _, fun k hk => ?_⟩
  set r := ‖lat k‖
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hk
  have hrB : B ≤ r ^ 2 := by
    have := (le_max_right _ _).trans hk
    have hB : 0 ≤ B := by positivity
    calc B = Real.sqrt B ^ 2 := (Real.sq_sqrt hB).symm
      _ ≤ r ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
  have hn := nk_pos k
  have hn7 : nk k ^ 7 ≤ 16 * r ^ 8 := by
    have h2 : nk k ^ 2 ≤ 2 * r ^ 2 := by rw [leadSign_nk_sq]; nlinarith
    have h1 : 1 ≤ nk k := one_le_nk k
    calc nk k ^ 7 ≤ nk k ^ 8 := pow_le_pow_right₀ h1 (by norm_num)
      _ = (nk k ^ 2) ^ 4 := by ring
      _ ≤ (2 * r ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
      _ = 16 * r ^ 8 := by ring
  -- `e^{a r²} ≥ (a r²)⁵ / 5!`
  have hexp : (a * r ^ 2) ^ 5 / (5 ! : ℝ) ≤ Real.exp (a * r ^ 2) :=
    Real.pow_div_factorial_le_exp _ (by positivity) 5
  have hpos : 0 < (a * r ^ 2) ^ 5 / (5 ! : ℝ) := by positivity
  have hdk := leadSign_dk_lower k
  calc Real.exp (-(a * r ^ 2)) = (Real.exp (a * r ^ 2))⁻¹ := Real.exp_neg _
    _ ≤ ((a * r ^ 2) ^ 5 / (5 ! : ℝ))⁻¹ := inv_anti₀ hpos hexp
    _ ≤ η * ((nk k ^ 7)⁻¹ / 4) := by
        rw [inv_div, div_le_iff₀ (by positivity : (0 : ℝ) < (a * r ^ 2) ^ 5)]
        have hr8 : 0 < r ^ 8 := by positivity
        have hB' : 64 * (5 ! : ℝ) ≤ a ^ 5 * η * r ^ 2 := by
          have := mul_le_mul_of_nonneg_left hrB (by positivity : 0 ≤ a ^ 5 * η)
          rw [show a ^ 5 * η * B = 64 * (5 ! : ℝ) by
            simp only [B]; field_simp] at this
          linarith
        have hn7' : 0 < nk k ^ 7 := by positivity
        rw [show η * ((nk k ^ 7)⁻¹ / 4) * (a * r ^ 2) ^ 5 =
          (a ^ 5 * η * r ^ 2) * r ^ 8 / (4 * nk k ^ 7) by field_simp]
        rw [le_div_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right hB' hr8.le, mul_le_mul_of_nonneg_left hn7
          (by positivity : (0 : ℝ) ≤ 4 * (5 ! : ℝ))]
    _ ≤ η * dk k := by gcongr

/-- `C n_k^{-3/10}` is eventually small. -/
theorem leadSign_rpow_small {C η : ℝ} (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ k : Lattice, R ≤ ‖lat k‖ → C * nk k ^ (-(3 / 10 : ℝ)) ≤ η := by
  refine ⟨max 1 ((C / η) ^ (10 / 3 : ℝ)), le_max_left _ _, fun k hk => ?_⟩
  have hn := nk_pos k
  have hR : (C / η) ^ (10 / 3 : ℝ) ≤ nk k :=
    ((le_max_right _ _).trans hk).trans (leadSign_norm_le_nk k)
  have h1 : C / η ≤ nk k ^ (3 / 10 : ℝ) := by
    have := Real.rpow_le_rpow (by positivity) hR (by norm_num : (0 : ℝ) ≤ 3 / 10)
    rwa [← Real.rpow_mul (by positivity), show (10 / 3 : ℝ) * (3 / 10) = 1 by norm_num,
      Real.rpow_one] at this
  rw [Real.rpow_neg hn.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hη] at h1
  linarith

/-- `b_j = R_j n_j d_j`. -/
private theorem leadSign_bk_eq (j : Lattice) : bk j = Rk j * nk j * dk j := by
  have := Rk_pos j; have := nk_pos j
  unfold dk ck; field_simp

/-- The comparison `τ b_j ≤ 36 c₀ d_j` for `|j| ≍ |k|` and `τ ≤ c₀ |k|^{-5/2} L(|k|)^{1/16}`. -/
theorem leadSign_tau_bk {j k : Lattice} (hjk : ‖lat j‖ ≤ 2 * ‖lat k‖) (hkj : ‖lat k‖ ≤ 2 * ‖lat j‖)
    (hk1 : 1 ≤ ‖lat k‖) {c₀ τ' : ℝ} (hc₀ : 0 ≤ c₀)
    (hτ : τ' ≤ c₀ * ‖lat k‖ ^ (-(5 / 2 : ℝ)) * lossL ‖lat k‖ ^ (1 / 16 : ℝ)) :
    τ' * bk j ≤ 36 * c₀ * dk j := by
  have hnj := nk_pos j; have hnk := nk_pos k
  have hLj := Lk_pos j; have hLk := Lk_pos k
  have hdj := dk_pos j
  have hr := (lt_of_lt_of_le one_pos hk1)
  have hn1 : nk j ≤ 2 * nk k := freqLines_nk_le_two hjk
  have hn2 : nk k ≤ 2 * nk j := freqLines_nk_le_two hkj
  have hL2 : Lk k ≤ 2 * Lk j := freqLines_Lk_le_two hn2
  -- `n_k ≤ √2 |k|`, so `n_k² ≤ 2|k|²`
  have hnk2 : nk k ^ 2 ≤ 2 * ‖lat k‖ ^ 2 := by rw [leadSign_nk_sq]; nlinarith
  -- `L(|k|) ≤ L_k`
  have hLL : lossL ‖lat k‖ ≤ Lk k :=
    loss_L_mono (norm_nonneg _) (leadSign_norm_le_nk k)
  have hL0 : 0 < lossL ‖lat k‖ := lt_of_lt_of_le one_pos (loss_L_ge_one (norm_nonneg _))
  -- `R_j n_j = n_j^{5/2} L_j^{-1/16}`
  have hRn : Rk j * nk j = nk j ^ (5 / 2 : ℝ) * Lk j ^ (-(1 / 16 : ℝ)) := by
    unfold Rk
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add hnj, Real.rpow_one]; ring
  rw [leadSign_bk_eq, ← mul_assoc, mul_assoc τ', hRn, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hdj.le
  -- bound `τ n_j^{5/2} L_j^{-1/16}`
  have e1 : nk j ^ (5 / 2 : ℝ) ≤ (2 * nk k) ^ (5 / 2 : ℝ) :=
    Real.rpow_le_rpow hnj.le hn1 (by norm_num)
  have e2 : (2 * nk k) ^ (5 / 2 : ℝ) ≤ 6 * (nk k ^ 2) ^ (5 / 4 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hnk.le, ← Real.rpow_natCast, ← Real.rpow_mul hnk.le]
    norm_num
    have : (2 : ℝ) ^ (5 / 2 : ℝ) ≤ 6 := by
      rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add (by norm_num)]
      rw [Real.rpow_two, ← Real.sqrt_eq_rpow]
      have : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have e3 : (nk k ^ 2) ^ (5 / 4 : ℝ) ≤ (2 * ‖lat k‖ ^ 2) ^ (5 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hnk2 (by norm_num)
  have e4 : (2 * ‖lat k‖ ^ 2) ^ (5 / 4 : ℝ) ≤ 3 * ‖lat k‖ ^ (5 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg _)]
    norm_num
    have : (2 : ℝ) ^ (5 / 4 : ℝ) ≤ 3 := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (5 / 4 : ℝ) ≤ 3 / 2)
      have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
          Real.rpow_one, ← Real.sqrt_eq_rpow]
        have : Real.sqrt 2 ≤ 3 / 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        linarith
      linarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have e5 : Lk j ^ (-(1 / 16 : ℝ)) ≤ (Lk k / 2) ^ (-(1 / 16 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have e6 : (Lk k / 2) ^ (-(1 / 16 : ℝ)) ≤ (lossL ‖lat k‖ / 2) ^ (-(1 / 16 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have e7 : (lossL ‖lat k‖ / 2) ^ (-(1 / 16 : ℝ)) ≤ 2 * lossL ‖lat k‖ ^ (-(1 / 16 : ℝ)) := by
    rw [Real.div_rpow hL0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_eq_mul_inv, inv_inv, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 / 16 : ℝ) ≤ 1)
    rw [Real.rpow_one] at this; exact this
  have hA : nk j ^ (5 / 2 : ℝ) ≤ 18 * ‖lat k‖ ^ (5 / 2 : ℝ) := by
    nlinarith [e1, e2, e3, e4]
  have hB : Lk j ^ (-(1 / 16 : ℝ)) ≤ 2 * lossL ‖lat k‖ ^ (-(1 / 16 : ℝ)) :=
    e5.trans (e6.trans e7)
  have hprod : ‖lat k‖ ^ (-(5 / 2 : ℝ)) * ‖lat k‖ ^ (5 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hr]; norm_num
  have hprodL : lossL ‖lat k‖ ^ (1 / 16 : ℝ) * lossL ‖lat k‖ ^ (-(1 / 16 : ℝ)) = 1 := by
    rw [← Real.rpow_add hL0]; norm_num
  have h0a : 0 ≤ nk j ^ (5 / 2 : ℝ) := by positivity
  have h0b : 0 ≤ Lk j ^ (-(1 / 16 : ℝ)) := by positivity
  calc τ' * (nk j ^ (5 / 2 : ℝ) * Lk j ^ (-(1 / 16 : ℝ)))
      ≤ (c₀ * ‖lat k‖ ^ (-(5 / 2 : ℝ)) * lossL ‖lat k‖ ^ (1 / 16 : ℝ)) *
          ((18 * ‖lat k‖ ^ (5 / 2 : ℝ)) * (2 * lossL ‖lat k‖ ^ (-(1 / 16 : ℝ)))) := by
        gcongr
    _ = 36 * c₀ * (‖lat k‖ ^ (-(5 / 2 : ℝ)) * ‖lat k‖ ^ (5 / 2 : ℝ)) *
          (lossL ‖lat k‖ ^ (1 / 16 : ℝ) * lossL ‖lat k‖ ^ (-(1 / 16 : ℝ))) := by ring
    _ = 36 * c₀ := by rw [hprod, hprodL]; ring

/-! ### The free amplitudes -/

/-- `lat 0 = 0`. -/
theorem leadSign_lat_zero : lat 0 = 0 := by ext i; simp [lat]

/-- Bounds for the free amplitudes on the unit ball: `amp(0,v) ≥ c_F` and
`amp(λ,v) ≤ C e^{-aλ}` for `λ ≥ 0`. -/
theorem leadSign_amp_bounds : ∃ cF Cb a : ℝ, 0 < cF ∧ 0 ≤ Cb ∧ 0 < a ∧
    ∀ v : Vel, ‖v‖ ≤ 1 → cF ≤ amp 0 v ∧ ∀ lam : ℝ, 0 ≤ lam →
      0 ≤ amp lam v ∧ amp lam v ≤ Cb * Real.exp (-(a * lam)) := by
  have hK : IsCompact (Metric.closedBall (0 : Vel) 1) := isCompact_closedBall _ _
  have hne : (Metric.closedBall (0 : Vel) 1).Nonempty := ⟨0, by simp⟩
  have hc : Continuous (amp 0) := (amp_contDiff 0).continuous
  have hA : Continuous A := by
    show Continuous fun v => 1 + D v ^ 2
    exact continuous_const.add (D_continuous.pow 2)
  obtain ⟨v1, -, h1⟩ := hK.exists_isMinOn hne hc.continuousOn
  obtain ⟨v2, -, h2⟩ := hK.exists_isMaxOn hne hc.continuousOn
  obtain ⟨v3, -, h3⟩ := hK.exists_isMaxOn hne hA.continuousOn
  have hamp_pos : ∀ lam v, 0 < amp lam v := fun lam v => by
    have := B_pos v; have := A_pos v; unfold amp; positivity
  have hsplit : ∀ lam v, amp lam v = amp 0 v * Real.exp (-(lam / A v)) := fun lam v => by
    unfold amp; simp
  refine ⟨amp 0 v1, amp 0 v2, (A v3)⁻¹, hamp_pos _ _, (hamp_pos _ _).le,
    inv_pos.2 (A_pos v3), fun v hv => ?_⟩
  have hvK : v ∈ Metric.closedBall (0 : Vel) 1 := mem_closedBall_zero_iff.2 hv
  refine ⟨isMinOn_iff.1 h1 v hvK, fun lam hlam => ⟨(hamp_pos _ _).le, ?_⟩⟩
  rw [hsplit]
  have hAv := A_pos v
  have hAv3 : A v ≤ A v3 := isMaxOn_iff.1 h3 v hvK
  refine mul_le_mul (isMaxOn_iff.1 h2 v hvK) (Real.exp_le_exp.2 ?_) (by positivity)
    (hamp_pos _ _).le
  rw [neg_le_neg_iff, inv_mul_eq_div]
  exact div_le_div_of_nonneg_left hlam hAv hAv3

/-! ### The time integrals `J` -/

/-- The free density coefficients satisfy `|φ^fr_j(s,0)| ≤ C b_j` on `[0,2]`. -/
private theorem leadSign_free_zero_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ j : Lattice, ∀ s ∈ Icc (0 : ℝ) 2,
    ‖coef (free 1) s j 0‖ ≤ C * bk j := by
  obtain ⟨C₀, hC₀, Ψ₀, hmaj, hdom⟩ := free_fourierBounds
  refine ⟨C₀, hC₀, fun j s hs => ?_⟩
  have h1 := hdom j s hs (-(τ s • Kf j))
  rw [neg_add_cancel] at h1
  have := bk_pos j
  exact leadSign_norm_le_of_enorm (by positivity) (h1.trans (leadSign_sup_le hmaj hC₀ j _))

/-- The integrand of `J` is measurable. -/
private theorem leadSign_J_integrand_measurable (j : Lattice) (v : Vel) :
    Measurable fun s : ℝ =>
      Complex.exp (-((τ s * ⟪Kf j, v⟫ : ℝ) : ℂ) * Complex.I) * coef (free 1) s j 0 := by
  refine Measurable.mul ?_ (leadSign_coef_comp free_class.borel j measurable_id measurable_const)
  exact ((Complex.measurable_ofReal.comp (leadSign_tau_measurable.mul_const _)).neg.mul_const
    _).cexp

/-- The integrand of `J` is bounded by the bound for `φ^fr_j(s,0)`. -/
private theorem leadSign_J_integrand_le {C : ℝ} (hC : ∀ j : Lattice, ∀ s ∈ Icc (0 : ℝ) 2,
    ‖coef (free 1) s j 0‖ ≤ C * bk j) (j : Lattice) (v : Vel) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) :
    ‖Complex.exp (-((τ s * ⟪Kf j, v⟫ : ℝ) : ℂ) * Complex.I) * coef (free 1) s j 0‖ ≤ C * bk j := by
  rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact hC j s hs

/-- `|J_j(t,v)| ≤ C b_j` for `t ∈ [0,1]`, and `|J_j(1,v) - J_j(t,v)| ≤ C (1-t) b_j`. -/
theorem leadSign_J_bounds : ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : Lattice) (v : Vel), ∀ t ∈ Icc (0 : ℝ) 1,
    ‖leadSignJ j t v‖ ≤ C * bk j ∧ ‖leadSignJ j 1 v - leadSignJ j t v‖ ≤ C * (1 - t) * bk j := by
  obtain ⟨C, hC, hb⟩ := leadSign_free_zero_le
  refine ⟨C, hC, fun j v t ht => ?_⟩
  set f : ℝ → ℂ := fun s =>
    Complex.exp (-((τ s * ⟪Kf j, v⟫ : ℝ) : ℂ) * Complex.I) * coef (free 1) s j 0 with hf
  have hfm : Measurable f := leadSign_J_integrand_measurable j v
  have hbj := bk_pos j
  have hle : ∀ s ∈ Icc (0 : ℝ) 1, ‖f s‖ ≤ C * bk j := fun s hs =>
    leadSign_J_integrand_le hb j v ⟨hs.1, hs.2.trans (by norm_num)⟩
  have hJ : ∀ t', leadSignJ j t' v = ∫ s in Icc 0 t', f s := fun t' => rfl
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc le_rfl ht.2
  have hsub' : Ioc t 1 ⊆ Icc (0 : ℝ) 1 := fun s hs => ⟨ht.1.trans hs.1.le, hs.2⟩
  have hint : ∀ S : Set ℝ, MeasurableSet S → S ⊆ Icc (0 : ℝ) 1 → IntegrableOn f S := by
    intro S hS hS1
    refine IntegrableOn.of_bound ((measure_mono hS1).trans_lt measure_Icc_lt_top)
      hfm.aestronglyMeasurable (C * bk j) ?_
    exact (ae_restrict_iff' hS).2 (ae_of_all _ fun s hs => hle s (hS1 hs))
  constructor
  · rw [hJ]
    calc ‖∫ s in Icc 0 t, f s‖ ≤ C * bk j * volume.real (Icc (0 : ℝ) t) :=
          norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top fun s hs => hle s (hsub hs)
      _ ≤ C * bk j * 1 := by
          gcongr
          rw [Real.volume_real_Icc_of_le ht.1]; linarith [ht.2]
      _ = C * bk j := mul_one _
  · have hU : Icc (0 : ℝ) t ∪ Ioc t 1 = Icc 0 1 := Icc_union_Ioc_eq_Icc ht.1 ht.2
    have hD : Disjoint (Icc (0 : ℝ) t) (Ioc t 1) :=
      Set.disjoint_left.2 fun s hs hs' => absurd hs.2 (not_le.2 hs'.1)
    have h1 : leadSignJ j 1 v = (∫ s in Icc 0 t, f s) + ∫ s in Ioc t 1, f s := by
      rw [hJ, ← hU]
      exact setIntegral_union hD measurableSet_Ioc (hint _ measurableSet_Icc hsub)
        (hint _ measurableSet_Ioc hsub')
    rw [h1, hJ, add_sub_cancel_left]
    calc ‖∫ s in Ioc t 1, f s‖ ≤ C * bk j * volume.real (Ioc t 1) :=
          norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun s hs => hle s (hsub' hs)
      _ = C * (1 - t) * bk j := by
          rw [Real.volume_real_Ioc_of_le ht.2]; ring

end BoltzmannBlowup.Torus
