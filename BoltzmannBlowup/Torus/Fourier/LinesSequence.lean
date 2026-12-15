module

public import BoltzmannBlowup.Torus.Fourier.Variables
public import BoltzmannBlowup.Torus.Losses.Base

/-!
# The sequences (4.2) and the convolution lemma (§4.3, `eq:sequences`)

Explicit forms of the sequences `c_k, d_k, e_k` of (4.2) as `n_k^{-α} L_k^{-β}`,
their quasi-monotonicity (`X_a ≲ X_k` when `|k| ≤ 2|a|`), summability over
`ℤ³` of `n^{-α}` for `α > 3`, and the convolution lemma `freqLines_conv`: if each
term of a convolution over `p + j = k` is bounded by `X` at the larger index
times `Y` at the smaller one, with `X` quasi-monotone and `Y` summable, then
the convolution is `O(X_k)`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- `lat` commutes with subtraction. -/
private theorem freqLines_lat_sub (k p : Lattice) : lat (k - p) = lat k - lat p := by
  have h := lat_add p (k - p)
  rw [add_sub_cancel] at h
  rw [h]; abel

/-- `lat 0 = 0`. -/
theorem freqLines_lat_zero : lat 0 = 0 := by ext i; simp [lat]

/-- `K` commutes with subtraction. -/
theorem freqLines_Kf_sub (k p : Lattice) : Kf (k - p) = Kf k - Kf p := by
  rw [Kf, Kf, Kf, freqLines_lat_sub, smul_sub]

/-- A non-zero lattice point has norm at least one. -/
private theorem freqLines_one_le_norm_lat {a : Lattice} (ha : a ≠ 0) : 1 ≤ ‖lat a‖ := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  have h1 : (1 : ℝ) ≤ |(a i : ℝ)| := by
    have : (1 : ℤ) ≤ |a i| := Int.one_le_abs hi
    exact_mod_cast this
  exact h1.trans (loss_abs_le_norm_lat a i)

/-- `|K_a| ≥ n_a` for `a ≠ 0`. -/
theorem freqLines_nk_le_norm_Kf {a : Lattice} (ha : a ≠ 0) : nk a ≤ ‖Kf a‖ := by
  have h1 := freqLines_one_le_norm_lat ha
  have hK : ‖Kf a‖ = 2 * Real.pi * ‖lat a‖ := by
    rw [Kf, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [hK]
  unfold nk bracket
  rw [Real.sqrt_le_left (by positivity)]
  have hpi : 4 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have h4 : 4 * ‖lat a‖ ≤ 2 * Real.pi * ‖lat a‖ := mul_le_mul_of_nonneg_right hpi (by positivity)
  have h5 : (4 * ‖lat a‖) ^ 2 ≤ (2 * Real.pi * ‖lat a‖) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h4 2
  nlinarith [sq_nonneg ‖lat a‖]

/-- `1 ≤ |K_a|` for `a ≠ 0`. -/
theorem freqLines_one_le_norm_Kf {a : Lattice} (ha : a ≠ 0) : 1 ≤ ‖Kf a‖ :=
  (one_le_nk a).trans (freqLines_nk_le_norm_Kf ha)

/-! ### Explicit forms -/

/-- Closed form `c_k = n_k^{-9/2} L_k^{-67/80}`. -/
private theorem freqLines_ck_eq (k : Lattice) :
    ck k = nk k ^ (-(9 / 2 : ℝ)) * Lk k ^ (-(67 / 80 : ℝ)) := by
  have hn := nk_pos k; have hL := Lk_pos k
  unfold ck bk Rk
  rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hn.le, ← Real.rpow_neg hL.le]
  calc _ = (nk k ^ (-3 : ℝ) * nk k ^ (-(3 / 2 : ℝ))) *
        (Lk k ^ (-(9 / 10 : ℝ)) * Lk k ^ (-(-(1 / 16 : ℝ)))) := by ring
    _ = _ := by rw [← Real.rpow_add hn, ← Real.rpow_add hL]; norm_num

/-- Closed form `d_k = n_k^{-11/2} L_k^{-67/80}`. -/
theorem freqLines_dk_eq (k : Lattice) :
    dk k = nk k ^ (-(11 / 2 : ℝ)) * Lk k ^ (-(67 / 80 : ℝ)) := by
  have hn := nk_pos k
  unfold dk
  rw [freqLines_ck_eq, div_eq_mul_inv, ← Real.rpow_neg_one]
  calc _ = (nk k ^ (-(9 / 2 : ℝ)) * nk k ^ (-1 : ℝ)) * Lk k ^ (-(67 / 80 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hn]; norm_num

/-- Closed form `e_k = n_k^{-21/4} L_k^{-129/160}`. -/
private theorem freqLines_ek_eq (k : Lattice) :
    ek k = nk k ^ (-(21 / 4 : ℝ)) * Lk k ^ (-(129 / 160 : ℝ)) := by
  have hn := nk_pos k; have hL := Lk_pos k
  unfold ek bk Rk
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn.le,
    ← Real.rpow_mul hL.le, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hn.le,
    ← Real.rpow_neg hL.le]
  calc _ = (nk k ^ (-3 : ℝ) * nk k ^ (-(3 / 2 * (3 / 2) : ℝ))) *
        (Lk k ^ (-(9 / 10 : ℝ)) * Lk k ^ (-(-(1 / 16) * (3 / 2) : ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add hn, ← Real.rpow_add hL]; norm_num

/-- Closed form of `b_k`. -/
private theorem freqLines_bk_eq (k : Lattice) :
    bk k = nk k ^ (-(3 : ℝ)) * Lk k ^ (-(9 / 10 : ℝ)) := rfl

/-! ### Quasi-monotonicity -/

/-- `n_k ≤ 2 n_a` when `|k| ≤ 2|a|`. -/
theorem freqLines_nk_le_two {a k : Lattice} (h : ‖lat k‖ ≤ 2 * ‖lat a‖) : nk k ≤ 2 * nk a := by
  unfold nk bracket
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  have : ‖lat k‖ ^ 2 ≤ (2 * ‖lat a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith

/-- `L_k ≤ 2 L_a` when `n_k ≤ 2 n_a`. -/
theorem freqLines_Lk_le_two {a k : Lattice} (h : nk k ≤ 2 * nk a) : Lk k ≤ 2 * Lk a := by
  have ha := nk_pos a; have hk := nk_pos k
  unfold Lk
  rw [← Real.log_rpow (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  have he : 1 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1; linarith
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  nlinarith

/-- The sequences `n^{-α} L^{-β}` are quasi-monotone. -/
theorem freqLines_qm {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {a k : Lattice}
    (h : ‖lat k‖ ≤ 2 * ‖lat a‖) :
    nk a ^ (-α) * Lk a ^ (-β) ≤ 2 ^ (α + β) * (nk k ^ (-α) * Lk k ^ (-β)) := by
  have hn := freqLines_nk_le_two h
  have hL := freqLines_Lk_le_two hn
  have ha := nk_pos a; have hk := nk_pos k
  have hLa := Lk_pos a; have hLk := Lk_pos k
  have h1 : nk a ^ (-α) ≤ 2 ^ α * nk k ^ (-α) := by
    have : nk a ^ (-α) ≤ (nk k / 2) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    rwa [Real.div_rpow hk.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_eq_mul_inv, inv_inv, mul_comm] at this
  have h2 : Lk a ^ (-β) ≤ 2 ^ β * Lk k ^ (-β) := by
    have : Lk a ^ (-β) ≤ (Lk k / 2) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    rwa [Real.div_rpow hLk.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_eq_mul_inv, inv_inv, mul_comm] at this
  rw [Real.rpow_add (by norm_num)]
  calc nk a ^ (-α) * Lk a ^ (-β) ≤ (2 ^ α * nk k ^ (-α)) * (2 ^ β * Lk k ^ (-β)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by ring

/-- Quasi-monotonicity in the form used in the convolution lemma. -/
def FreqLinesQM (X : Lattice → ℝ) (C : ℝ) : Prop :=
  ∀ a k : Lattice, ‖lat k‖ ≤ 2 * ‖lat a‖ → X a ≤ C * X k

/-- `c` is quasi-monotone. -/
theorem freqLines_qm_ck : FreqLinesQM ck (2 ^ ((9 / 2 : ℝ) + 67 / 80)) := fun a k h => by
  rw [freqLines_ck_eq, freqLines_ck_eq]; exact freqLines_qm (by norm_num) (by norm_num) h

/-- `d` is quasi-monotone. -/
theorem freqLines_qm_dk : FreqLinesQM dk (2 ^ ((11 / 2 : ℝ) + 67 / 80)) := fun a k h => by
  rw [freqLines_dk_eq, freqLines_dk_eq]; exact freqLines_qm (by norm_num) (by norm_num) h

/-- `e` is quasi-monotone. -/
theorem freqLines_qm_ek : FreqLinesQM ek (2 ^ ((21 / 4 : ℝ) + 129 / 160)) := fun a k h => by
  rw [freqLines_ek_eq, freqLines_ek_eq]; exact freqLines_qm (by norm_num) (by norm_num) h

/-! ### Summability -/

/-- `∑ n_k^{-α}` converges for `α > 3`. -/
private theorem freqLines_nk_rpow_summable {α : ℝ} (hα : 3 < α) :
    Summable fun k : Lattice => nk k ^ (-α) := by
  have hs := loss_summable (p := α / 2) (by linarith)
  refine hs.congr fun k => ?_
  unfold nk bracket
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  ring_nf

/-- `L_k^{-β} ≤ 1` for `β ≥ 0`. -/
theorem freqLines_Lk_rpow_le_one (k : Lattice) {β : ℝ} (hβ : 0 ≤ β) : Lk k ^ (-β) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (one_lt_Lk k).le (by linarith)

/-- Summability by comparison with `n_k^{-α}`, `α > 3`. -/
private theorem freqLines_summable_of_le {Y : Lattice → ℝ} {α : ℝ} (hα : 3 < α) (h0 : ∀ k, 0 ≤ Y k)
    (h : ∀ k, Y k ≤ nk k ^ (-α)) : Summable Y :=
  (freqLines_nk_rpow_summable hα).of_nonneg_of_le h0 h

/-- `∑ c_k < ∞`. -/
theorem freqLines_ck_summable : Summable ck := by
  refine freqLines_summable_of_le (α := 9 / 2) (by norm_num) (fun k => (ck_pos k).le) fun k => ?_
  rw [freqLines_ck_eq]
  have := freqLines_Lk_rpow_le_one k (β := 67 / 80) (by norm_num)
  have : 0 < nk k ^ (-(9 / 2 : ℝ)) := Real.rpow_pos_of_pos (nk_pos k) _
  nlinarith

/-- `∑ d_k < ∞`. -/
theorem freqLines_dk_summable : Summable dk := by
  refine freqLines_summable_of_le (α := 11 / 2) (by norm_num) (fun k => (dk_pos k).le) fun k => ?_
  rw [freqLines_dk_eq]
  have := freqLines_Lk_rpow_le_one k (β := 67 / 80) (by norm_num)
  have : 0 < nk k ^ (-(11 / 2 : ℝ)) := Real.rpow_pos_of_pos (nk_pos k) _
  nlinarith

/-- `∑ e_k < ∞`. -/
theorem freqLines_ek_summable : Summable ek := by
  refine freqLines_summable_of_le (α := 21 / 4) (by norm_num) (fun k => (ek_pos k).le) fun k => ?_
  rw [freqLines_ek_eq]
  have := freqLines_Lk_rpow_le_one k (β := 129 / 160) (by norm_num)
  have : 0 < nk k ^ (-(21 / 4 : ℝ)) := Real.rpow_pos_of_pos (nk_pos k) _
  nlinarith

/-- `β_k = b_k n_k^{-1/2}`. -/
def freqLinesBeta (k : Lattice) : ℝ := bk k * nk k ^ (-(1 / 2 : ℝ))

/-- Positivity of `freqLinesBeta`. -/
theorem freqLinesBeta_pos (k : Lattice) : 0 < freqLinesBeta k :=
  mul_pos (bk_pos k) (Real.rpow_pos_of_pos (nk_pos k) _)

/-- `∑ b_k n_k^{-1/2} < ∞`. -/
theorem freqLinesBeta_summable : Summable freqLinesBeta := by
  refine freqLines_summable_of_le (α := 7 / 2) (by norm_num) (fun k => (freqLinesBeta_pos k).le)
    fun k => ?_
  have hn := nk_pos k
  unfold freqLinesBeta
  rw [freqLines_bk_eq]
  have := freqLines_Lk_rpow_le_one k (β := 9 / 10) (by norm_num)
  have h3 : 0 < nk k ^ (-(3 : ℝ)) := Real.rpow_pos_of_pos hn _
  have h4 : 0 < nk k ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hn _
  calc nk k ^ (-(3 : ℝ)) * Lk k ^ (-(9 / 10 : ℝ)) * nk k ^ (-(1 / 2 : ℝ))
      ≤ nk k ^ (-(3 : ℝ)) * 1 * nk k ^ (-(1 / 2 : ℝ)) := by gcongr
    _ = nk k ^ (-(7 / 2 : ℝ)) := by rw [mul_one, ← Real.rpow_add hn]; norm_num

/-- `γ_k = (b_k c_k)^{1/2}`. -/
def freqLinesGamma (k : Lattice) : ℝ := Real.sqrt (bk k * ck k)

/-- Positivity of `freqLinesGamma`. -/
theorem freqLinesGamma_pos (k : Lattice) : 0 < freqLinesGamma k :=
  Real.sqrt_pos.mpr (mul_pos (bk_pos k) (ck_pos k))

/-- `∑ (b_k c_k)^{1/2} < ∞`. -/
theorem freqLinesGamma_summable : Summable freqLinesGamma := by
  refine freqLines_summable_of_le (α := 15 / 4) (by norm_num) (fun k => (freqLinesGamma_pos k).le)
    fun k => ?_
  have hn := nk_pos k
  unfold freqLinesGamma
  rw [freqLines_bk_eq, freqLines_ck_eq]
  have h1 := freqLines_Lk_rpow_le_one k (β := 9 / 10) (by norm_num)
  have h2 := freqLines_Lk_rpow_le_one k (β := 67 / 80) (by norm_num)
  have h3 : 0 < nk k ^ (-(3 : ℝ)) := Real.rpow_pos_of_pos hn _
  have h4 : 0 < nk k ^ (-(9 / 2 : ℝ)) := Real.rpow_pos_of_pos hn _
  have hL1 : 0 ≤ Lk k ^ (-(9 / 10 : ℝ)) := (Real.rpow_pos_of_pos (Lk_pos k) _).le
  have hL2 : 0 ≤ Lk k ^ (-(67 / 80 : ℝ)) := (Real.rpow_pos_of_pos (Lk_pos k) _).le
  rw [Real.sqrt_le_left (by positivity)]
  calc nk k ^ (-(3 : ℝ)) * Lk k ^ (-(9 / 10 : ℝ)) * (nk k ^ (-(9 / 2 : ℝ)) *
        Lk k ^ (-(67 / 80 : ℝ)))
      ≤ nk k ^ (-(3 : ℝ)) * 1 * (nk k ^ (-(9 / 2 : ℝ)) * 1) := by gcongr
    _ = (nk k ^ (-(15 / 4 : ℝ))) ^ 2 := by
        rw [mul_one, mul_one, ← Real.rpow_add hn, ← Real.rpow_natCast,
          ← Real.rpow_mul hn.le]
        norm_num

/-! ### Comparisons between the sequences -/

/-- `d_k ≤ c_k`. -/
theorem freqLines_dk_le_ck (k : Lattice) : dk k ≤ ck k := by
  unfold dk
  exact div_le_self (ck_pos k).le (one_le_nk k)

/-- `d_k ≤ e_k`. -/
theorem freqLines_dk_le_ek (k : Lattice) : dk k ≤ ek k := by
  rw [freqLines_dk_eq, freqLines_ek_eq]
  have hn := nk_pos k
  have hL := one_lt_Lk k
  have h1 : nk k ^ (-(11 / 2 : ℝ)) ≤ nk k ^ (-(21 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_nk k) (by norm_num)
  have h2 : Lk k ^ (-(67 / 80 : ℝ)) ≤ Lk k ^ (-(129 / 160 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)
  exact mul_le_mul h1 h2 (Real.rpow_pos_of_pos (Lk_pos k) _).le
    (Real.rpow_pos_of_pos hn _).le

/-! ### The convolution lemma -/

/-- `|k| ≤ 2 max(|p|, |k - p|)`. -/
theorem freqLines_norm_le_two_max (k p : Lattice) :
    ‖lat k‖ ≤ 2 * ‖lat p‖ ∨ ‖lat k‖ ≤ 2 * ‖lat (k - p)‖ := by
  have h : ‖lat k‖ ≤ ‖lat p‖ + ‖lat (k - p)‖ := by
    rw [freqLines_lat_sub]
    calc ‖lat k‖ = ‖lat p + (lat k - lat p)‖ := by rw [add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  rcases le_total ‖lat p‖ ‖lat (k - p)‖ with h' | h'
  · right; linarith
  · left; linarith

/-- The convolution lemma: a term bounded by `X` at the larger index times `Y`
at the smaller index sums to `O(X_k)` when `X` is quasi-monotone and `Y`
summable. -/
theorem freqLines_conv {X Y u : Lattice → ℝ} {C : ℝ} (k : Lattice) (hC : 0 ≤ C)
    (hX : FreqLinesQM X C) (hY0 : ∀ p, 0 ≤ Y p) (hY : Summable Y) (hu0 : ∀ p, 0 ≤ u p)
    (hu : ∀ p, (‖lat (k - p)‖ ≤ ‖lat p‖ → u p ≤ X p * Y (k - p)) ∧
      (‖lat p‖ ≤ ‖lat (k - p)‖ → u p ≤ X (k - p) * Y p))
    (hX0 : ∀ p, 0 ≤ X p) :
    Summable u ∧ ∑' p, u p ≤ C * X k * (2 * ∑' p, Y p) := by
  have hYs : Summable fun p => Y (k - p) := by
    have : (fun p => Y (k - p)) = Y ∘ (Equiv.subLeft k) := rfl
    rw [this, (Equiv.subLeft k).summable_iff]; exact hY
  have hYt : ∑' p, Y (k - p) = ∑' p, Y p := by
    have : (fun p => Y (k - p)) = Y ∘ (Equiv.subLeft k) := rfl
    rw [this]; exact (Equiv.subLeft k).tsum_eq Y
  have hb : ∀ p, u p ≤ C * X k * (Y p + Y (k - p)) := by
    intro p
    have hXk : 0 ≤ C * X k := mul_nonneg hC (hX0 k)
    rcases le_total ‖lat (k - p)‖ ‖lat p‖ with h | h
    · have h1 := (hu p).1 h
      have h2 : ‖lat k‖ ≤ 2 * ‖lat p‖ := by
        rcases freqLines_norm_le_two_max k p with h3 | h3
        · exact h3
        · linarith
      have h4 := hX p k h2
      calc u p ≤ X p * Y (k - p) := h1
        _ ≤ C * X k * Y (k - p) := mul_le_mul_of_nonneg_right h4 (hY0 _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hY0 p]) hXk
    · have h1 := (hu p).2 h
      have h2 : ‖lat k‖ ≤ 2 * ‖lat (k - p)‖ := by
        rcases freqLines_norm_le_two_max k p with h3 | h3
        · linarith
        · exact h3
      have h4 := hX (k - p) k h2
      calc u p ≤ X (k - p) * Y p := h1
        _ ≤ C * X k * Y p := mul_le_mul_of_nonneg_right h4 (hY0 _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hY0 (k - p)]) hXk
  have hs : Summable fun p => C * X k * (Y p + Y (k - p)) := (hY.add hYs).mul_left _
  refine ⟨hs.of_nonneg_of_le hu0 hb, ?_⟩
  refine (Summable.tsum_le_tsum hb (hs.of_nonneg_of_le hu0 hb) hs).trans (le_of_eq ?_)
  rw [tsum_mul_left, (hY.tsum_add hYs), hYt]
  ring

end BoltzmannBlowup.Torus
