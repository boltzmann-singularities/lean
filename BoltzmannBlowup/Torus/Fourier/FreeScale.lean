module

public import BoltzmannBlowup.Torus.Fourier.FreeSymbol
public import BoltzmannBlowup.Torus.Fourier.Variables
public import BoltzmannBlowup.Torus.Datum.Properties

/-!
# The scale `R_k` of the free amplitude (§4.1, `eq:initfour`)

The majorant `B(V) A(V)^{-3/2} e^{-π²|k|²/(2A(V))}` of the velocity
derivatives of the `k`-th spatial coefficient of (1.2) is concentrated at
`V ≳ R_k`: it is bounded by `C L_k^{-41/40} V⁶ (R_k + |v|)^{-11}`
(`fourierFree_ampMajor_le`), and `L_k^{-41/40} = b_k R_k²` (`fourierFree_bk_mul_Rk_sq`).
Summing over the dyadic scales on either side of `R_k` gives the free decay (4.4).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Nat RealInnerProductSpace Real

namespace BoltzmannBlowup.Torus

/-- `L(V) = log(e + V) ≥ 1`. -/
theorem fourierFree_one_le_logV (v : Vel) : 1 ≤ Real.log (Real.exp 1 + bracket v) := by
  rw [Real.le_log_iff_exp_le (by have := bracket_pos v; positivity)]
  linarith [bracket_pos v]

/-- `B(V) A(V)^{-3/2} ≤ V^{-5} L(V)^{-41/40}`. -/
private theorem fourierFree_B_A_le (v : Vel) :
    B v * A v ^ (-(3 / 2 : ℝ)) ≤
      (bracket v ^ 5)⁻¹ * Real.log (Real.exp 1 + bracket v) ^ (-(41 / 40 : ℝ)) := by
  have hp : profile κ v = (bracket v ^ (3 : ℝ) *
      Real.log (Real.exp 1 + bracket v) ^ (9 / 10 : ℝ))⁻¹ := by
    rw [profile, one_div]; norm_num [degree, Kernel.constant, κ]
  have hw : width κ v = bracket v ^ (2 / 3 : ℝ) *
      Real.log (Real.exp 1 + bracket v) ^ (1 / 24 : ℝ) := by
    rw [width]; norm_num [widthExponent, Kernel.constant, κ]
  refine (B_mul_A_rpow_le_width v).trans (le_of_eq ?_)
  have ha := bracket_pos v
  have hb : 0 < Real.log (Real.exp 1 + bracket v) :=
    lt_of_lt_of_le one_pos (fourierFree_one_le_logV v)
  set a := bracket v
  set b := Real.log (Real.exp 1 + bracket v)
  rw [hp, hw, ← Real.rpow_intCast, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le, ← Real.rpow_neg_one (a ^ (3 : ℝ) * _),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le,
    ← Real.rpow_natCast, ← Real.rpow_neg_one (a ^ ((5 : ℕ) : ℝ)), ← Real.rpow_mul ha.le]
  have e1 : a ^ ((3 : ℝ) * -1) * b ^ (9 / 10 * (-1 : ℝ)) *
      (a ^ (2 / 3 * ((-3 : ℤ) : ℝ)) * b ^ (1 / 24 * ((-3 : ℤ) : ℝ))) =
      (a ^ ((3 : ℝ) * -1) * a ^ (2 / 3 * ((-3 : ℤ) : ℝ))) *
        (b ^ (9 / 10 * (-1 : ℝ)) * b ^ (1 / 24 * ((-3 : ℤ) : ℝ))) := by ring
  rw [e1, ← Real.rpow_add ha, ← Real.rpow_add hb]
  norm_num

/-- `b_k R_k² = L_k^{-41/40}`. -/
theorem fourierFree_bk_mul_Rk_sq (k : Lattice) : bk k * Rk k ^ 2 = Lk k ^ (-(41 / 40 : ℝ)) := by
  have hn := nk_pos k
  have hL := Lk_pos k
  have hR : Rk k ^ 2 = nk k ^ (3 : ℝ) * Lk k ^ (-(1 / 8 : ℝ)) := by
    unfold Rk
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (Lk k ^ _), ← Real.rpow_mul hn.le,
      ← Real.rpow_mul hL.le]
    norm_num
  rw [hR, bk]
  have e : nk k ^ (-3 : ℝ) * Lk k ^ (-(9 / 10 : ℝ)) * (nk k ^ (3 : ℝ) * Lk k ^ (-(1 / 8 : ℝ))) =
      (nk k ^ (-3 : ℝ) * nk k ^ (3 : ℝ)) * (Lk k ^ (-(9 / 10 : ℝ)) * Lk k ^ (-(1 / 8 : ℝ))) := by
    ring
  rw [e, ← Real.rpow_add hn, ← Real.rpow_add hL]
  norm_num

/-- `L_k ≤ 4 n_k`. -/
private theorem fourierFree_Lk_le (k : Lattice) : Lk k ≤ 4 * nk k := by
  have hn := one_le_nk k
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h1 : Real.exp 1 + nk k ≤ Real.exp 1 * (1 + nk k) := by nlinarith
  have h2 : Real.log (Real.exp 1 + nk k) ≤ Real.log (Real.exp 1 * (1 + nk k)) :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at h2
  have h3 := Real.log_le_sub_one_of_pos (show 0 < 1 + nk k by positivity)
  unfold Lk
  linarith

/-- `n_k ≤ 2 R_k`. -/
theorem fourierFree_nk_le_two_Rk (k : Lattice) : nk k ≤ 2 * Rk k := by
  have hn := one_le_nk k
  have hL := one_lt_Lk k
  have hL4 := fourierFree_Lk_le k
  have h1 : Lk k ^ (1 / 16 : ℝ) ≤ Lk k ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)
  have h2 : Lk k ^ (1 / 2 : ℝ) ≤ (4 * nk k) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by linarith) hL4 (by norm_num)
  have h3 : (4 * nk k) ^ (1 / 2 : ℝ) = 2 * nk k ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by linarith)]
    congr 1
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h32 : nk k ^ (3 / 2 : ℝ) = nk k * nk k ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one]
  have hpos : 0 < Lk k ^ (1 / 16 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hs : 0 < nk k ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  unfold Rk
  rw [Real.rpow_neg (by linarith), h32, ← div_eq_mul_inv, mul_div_assoc', le_div_iff₀ hpos]
  nlinarith

/-- `R_k ≤ n_k²`. -/
theorem fourierFree_Rk_le_nk_sq (k : Lattice) : Rk k ≤ nk k ^ 2 := by
  have hn := one_le_nk k
  have hL := one_lt_Lk k
  have h1 : Lk k ^ (-(1 / 16 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL.le (by norm_num)
  have h2 : nk k ^ (3 / 2 : ℝ) ≤ nk k ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have h3 : 0 ≤ nk k ^ (3 / 2 : ℝ) := by positivity
  unfold Rk
  calc nk k ^ (3 / 2 : ℝ) * Lk k ^ (-(1 / 16 : ℝ)) ≤ nk k ^ (3 / 2 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left h1 h3
    _ ≤ nk k ^ 2 := by rw [mul_one]; exact_mod_cast h2

/-- `n_k² = R_k^{4/3} L_k^{1/12}`. -/
theorem fourierFree_nk_sq (k : Lattice) : nk k ^ 2 = Rk k ^ (4 / 3 : ℝ) * Lk k ^ (1 / 12 : ℝ) := by
  have hn := nk_pos k
  have hL := Lk_pos k
  unfold Rk
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn.le,
    ← Real.rpow_mul hL.le, mul_assoc, ← Real.rpow_add hL]
  norm_num

/-- `D(V)² = V^{4/3} L(V)^{1/12}`. -/
theorem fourierFree_D_sq (v : Vel) :
    D v ^ 2 = bracket v ^ (4 / 3 : ℝ) * Real.log (Real.exp 1 + bracket v) ^ (1 / 12 : ℝ) := by
  have ha := bracket_pos v
  have hb : 0 < Real.log (Real.exp 1 + bracket v) :=
    lt_of_lt_of_le one_pos (fourierFree_one_le_logV v)
  rw [D, width, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (Real.log _ ^ _),
    ← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le]
  norm_num [widthExponent, Kernel.constant, κ]

/-- If `R_k ≥ 1` then `k ≠ 0`, so `|k| ≥ 1`. -/
private theorem fourierFree_one_le_norm_lat {k : Lattice} (hR : 1 ≤ Rk k) : 1 ≤ ‖lat k‖ ^ 2 := by
  by_cases hk : k = 0
  · exfalso
    subst hk
    have hn : nk 0 = 1 := by
      unfold nk bracket
      have : lat 0 = 0 := by ext i; simp [lat_apply]
      simp [this]
    have hL := one_lt_Lk 0
    have : Rk 0 < 1 := by
      unfold Rk
      rw [hn, Real.one_rpow, one_mul]
      exact Real.rpow_lt_one_of_one_lt_of_neg hL (by norm_num)
    linarith
  · obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
      by_contra h
      push Not at h
      exact hk (funext h)
    have h1 : (1 : ℝ) ≤ (k i : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ k i ^ 2 := by
        rcases lt_or_gt_of_ne hi with h | h <;> nlinarith
      exact_mod_cast this
    have h2 : (k i : ℝ) ^ 2 ≤ ‖lat k‖ ^ 2 := by
      rw [← lat_apply]
      have := EuclideanSpace.norm_sq_eq (lat k)
      rw [this]
      have := Finset.single_le_sum (f := fun j => ‖lat k j‖ ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
      simpa [Real.norm_eq_abs, sq_abs] using this
    linarith

/-- `n_k² ≤ 2|k|²` when `R_k ≥ 1`. -/
private theorem fourierFree_nk_sq_le {k : Lattice} (hR : 1 ≤ Rk k) : nk k ^ 2 ≤ 2 * ‖lat k‖ ^ 2 := by
  have h := fourierFree_one_le_norm_lat hR
  rw [nk, fourierFree_bracket_sq]
  linarith

/-- `e^{-y} y^{13} ≤ 13!`. -/
private theorem fourierFree_exp_neg_le {y : ℝ} (hy : 0 < y) :
    Real.exp (-y) ≤ (13 ! : ℝ) / y ^ 13 := by
  have h := Real.pow_div_factorial_le_exp (x := y) hy.le 13
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos y) (by positivity), one_mul]
  have hf : (0 : ℝ) < 13 ! := by positivity
  rw [div_le_iff₀ hf] at h
  linarith

/-- The pointwise concentration bound for the majorant at `λ = π²|k|²`. -/
theorem fourierFree_ampMajor_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Lattice) (v : Vel),
    ampMajor (π ^ 2 * ‖lat k‖ ^ 2) v ≤
      C * (Lk k ^ (-(41 / 40 : ℝ)) * bracket v ^ 6 * ((Rk k + ‖v‖) ^ 11)⁻¹) := by
  refine ⟨2 ^ 13 * 13 !, by positivity, fun k v => ?_⟩
  have hV1 := one_le_bracket v
  have hV := bracket_pos v
  have hnv := fourierFree_norm_le_bracket v
  have hR := Rk_pos k
  have hL1 := one_lt_Lk k
  have hL := Lk_pos k
  have hℓ1 := fourierFree_one_le_logV v
  have hℓ : 0 < Real.log (Real.exp 1 + bracket v) := lt_of_lt_of_le one_pos hℓ1
  set V := bracket v with hVdef
  set ℓ := Real.log (Real.exp 1 + bracket v) with hℓdef
  set R := Rk k
  set Λ := Lk k
  set a : ℝ := 41 / 40
  have hBA := fourierFree_B_A_le v
  have hBApos : 0 ≤ B v * A v ^ (-(3 / 2 : ℝ)) := by
    have := B_pos v; have := A_pos v; positivity
  have hLa : 0 < Λ ^ (-a) := Real.rpow_pos_of_pos hL _
  have hRv : 0 < R + ‖v‖ := by positivity
  have hfac : (1 : ℝ) ≤ 13 ! := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero 13)
  unfold ampMajor
  rcases le_or_gt R V with hRV | hVR
  · -- far region `V ≥ R`: the exponential is at most one
    have hE : Real.exp (-(π ^ 2 * ‖lat k‖ ^ 2 / (2 * A v))) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]; have := A_pos v; positivity
    -- `L_k ≤ 2 L(V)`
    have hΛℓ : Λ ≤ 2 * ℓ := by
      have h1 : nk k ≤ 2 * V := (fourierFree_nk_le_two_Rk k).trans (by linarith)
      have h2 : Real.exp 1 + nk k ≤ (Real.exp 1 + V) ^ 2 := by
        have := Real.add_one_le_exp 1
        nlinarith
      have h3 := Real.log_le_log (by have := nk_pos k; positivity) h2
      rw [Real.log_pow] at h3
      simp only [Λ, Lk]
      push_cast at h3
      linarith
    have hℓa : ℓ ^ (-a) ≤ 4 * Λ ^ (-a) := by
      rw [Real.rpow_neg hℓ.le, Real.rpow_neg hL.le]
      have h1 : (Λ / 2) ^ a ≤ ℓ ^ a := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      rw [Real.div_rpow hL.le (by norm_num)] at h1
      have h2 : (2 : ℝ) ^ a ≤ 4 := by
        calc (2 : ℝ) ^ a ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by norm_num [a])
          _ = 4 := by norm_num
      have hΛa : 0 < Λ ^ a := Real.rpow_pos_of_pos hL _
      rw [div_le_iff₀ (by positivity)] at h1
      rw [inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hℓ _)]
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos hℓ a).le
      have : Λ ^ a ≤ 4 * ℓ ^ a := by linarith
      calc (1 : ℝ) = Λ ^ a * (Λ ^ a)⁻¹ := (mul_inv_cancel₀ hΛa.ne').symm
        _ ≤ (4 * ℓ ^ a) * (Λ ^ a)⁻¹ := by gcongr
        _ = _ := by ring
    have hsum : R + ‖v‖ ≤ 2 * V := by linarith
    have h11 : (R + ‖v‖) ^ 11 ≤ (2 * V) ^ 11 := pow_le_pow_left₀ hRv.le hsum 11
    have hinv : (2 ^ 11 * V ^ 11)⁻¹ ≤ ((R + ‖v‖) ^ 11)⁻¹ := by
      rw [← mul_pow]; exact inv_anti₀ (by positivity) h11
    calc B v * A v ^ (-(3 / 2 : ℝ)) * Real.exp (-(π ^ 2 * ‖lat k‖ ^ 2 / (2 * A v)))
        ≤ (V ^ 5)⁻¹ * ℓ ^ (-a) * 1 := mul_le_mul hBA hE (Real.exp_pos _).le (by positivity)
      _ ≤ (V ^ 5)⁻¹ * (4 * Λ ^ (-a)) * 1 := by gcongr
      _ = 2 ^ 13 * (Λ ^ (-a) * V ^ 6 * (2 ^ 11 * V ^ 11)⁻¹) := by
          field_simp; ring
      _ ≤ 2 ^ 13 * (Λ ^ (-a) * V ^ 6 * ((R + ‖v‖) ^ 11)⁻¹) := by gcongr
      _ ≤ 2 ^ 13 * 13 ! * (Λ ^ (-a) * V ^ 6 * ((R + ‖v‖) ^ 11)⁻¹) := by
          have : 0 ≤ Λ ^ (-a) * V ^ 6 * ((R + ‖v‖) ^ 11)⁻¹ := by positivity
          nlinarith
  · -- near region `V < R`: the exponential decays
    have hR1 : 1 ≤ R := by linarith
    have hk := fourierFree_nk_sq_le hR1
    have hn := nk_pos k
    have hD1 := one_le_D v
    have hAD : A v ≤ 2 * D v ^ 2 := by unfold A; nlinarith
    -- `L(V) ≤ 2 L_k`
    have hℓΛ : ℓ ≤ 2 * Λ := by
      have h1 : V ≤ nk k ^ 2 := by have := fourierFree_Rk_le_nk_sq k; linarith
      have h2 : Real.exp 1 + V ≤ (Real.exp 1 + nk k) ^ 2 := by
        have := Real.add_one_le_exp 1
        nlinarith
      have h3 := Real.log_le_log (by positivity) h2
      rw [Real.log_pow] at h3
      simp only [Λ, Lk]
      push_cast at h3
      linarith
    set u := V / R with hu
    set w := ℓ / Λ with hw
    have hu0 : 0 < u := div_pos hV hR
    have hu1 : u ≤ 1 := by rw [hu, div_le_one hR]; exact hVR.le
    have hw0 : 0 < w := div_pos hℓ hL
    have hw2 : w ≤ 2 := by rw [hw, div_le_iff₀ hL]; linarith
    have hVu : V = u * R := by rw [hu]; field_simp
    have hℓw : ℓ = w * Λ := by rw [hw]; field_simp
    set Z := u ^ (4 / 3 : ℝ) * w ^ (1 / 12 : ℝ) with hZ
    have hZ0 : 0 < Z := by positivity
    have hDZ : D v ^ 2 = Z * nk k ^ 2 := by
      rw [fourierFree_D_sq, fourierFree_nk_sq, ← hVdef, ← hℓdef, hVu, hℓw,
        Real.mul_rpow hu0.le hR.le, Real.mul_rpow hw0.le hL.le, hZ]
      ring
    -- the exponent is at least `π²/(8Z)`
    have hx : π ^ 2 / 8 / Z ≤ π ^ 2 * ‖lat k‖ ^ 2 / (2 * A v) := by
      have hA := A_pos v
      rw [div_le_div_iff₀ hZ0 (by positivity)]
      have h4 : 2 * A v ≤ 4 * (Z * nk k ^ 2) := by rw [← hDZ]; linarith
      calc π ^ 2 / 8 * (2 * A v) ≤ π ^ 2 / 8 * (4 * (Z * nk k ^ 2)) := by gcongr
        _ = π ^ 2 * Z * (nk k ^ 2 / 2) := by ring
        _ ≤ π ^ 2 * Z * ‖lat k‖ ^ 2 := by gcongr; linarith
        _ = _ := by ring
    have hy : 0 < π ^ 2 / 8 / Z := by positivity
    have hE : Real.exp (-(π ^ 2 * ‖lat k‖ ^ 2 / (2 * A v))) ≤ 13 ! * Z ^ 13 := by
      refine (Real.exp_le_exp.mpr (neg_le_neg hx)).trans ((fourierFree_exp_neg_le hy).trans ?_)
      rw [div_pow, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
      have hp : 1 ≤ (π ^ 2 / 8) ^ 13 := by
        apply one_le_pow₀
        rw [le_div_iff₀ (by norm_num)]
        nlinarith [Real.pi_gt_three]
      have : 0 ≤ (13 ! : ℝ) * Z ^ 13 := by positivity
      nlinarith
    -- powers of `Z`
    have hZ13 : Z ^ 13 ≤ u ^ 11 * w ^ (13 / 12 : ℝ) := by
      have e1 : (w ^ (1 / 12 : ℝ)) ^ 13 = w ^ (13 / 12 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hw0.le]; norm_num
      have e2 : (u ^ (4 / 3 : ℝ)) ^ 13 ≤ u ^ 11 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
        calc u ^ ((4 / 3 : ℝ) * ((13 : ℕ) : ℝ)) ≤ u ^ ((11 : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by norm_num)
          _ = u ^ 11 := Real.rpow_natCast _ _
      rw [hZ, mul_pow, e1]
      exact mul_le_mul_of_nonneg_right e2 (by positivity)
    have hwpow : ℓ ^ (-a) * w ^ (13 / 12 : ℝ) ≤ 2 * Λ ^ (-a) := by
      rw [hℓw, Real.mul_rpow hw0.le hL.le]
      have e : w ^ (-a) * Λ ^ (-a) * w ^ (13 / 12 : ℝ) = w ^ (-a + 13 / 12) * Λ ^ (-a) := by
        rw [Real.rpow_add hw0]; ring
      rw [e]
      gcongr
      calc w ^ (-a + 13 / 12) ≤ 2 ^ (-a + 13 / 12) :=
            Real.rpow_le_rpow hw0.le hw2 (by norm_num [a])
        _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [a])
        _ = 2 := Real.rpow_one 2
    have hsum : R + ‖v‖ ≤ 2 * R := by linarith
    have h11 : (R + ‖v‖) ^ 11 ≤ (2 * R) ^ 11 := pow_le_pow_left₀ hRv.le hsum 11
    have hinv : (2 ^ 11 * R ^ 11)⁻¹ ≤ ((R + ‖v‖) ^ 11)⁻¹ := by
      rw [← mul_pow]; exact inv_anti₀ (by positivity) h11
    have hu11 : u ^ 11 = V ^ 11 * (R ^ 11)⁻¹ := by rw [hu, div_pow, div_eq_mul_inv]
    calc B v * A v ^ (-(3 / 2 : ℝ)) * Real.exp (-(π ^ 2 * ‖lat k‖ ^ 2 / (2 * A v)))
        ≤ (V ^ 5)⁻¹ * ℓ ^ (-a) * (13 ! * (u ^ 11 * w ^ (13 / 12 : ℝ))) :=
          mul_le_mul hBA (hE.trans (by gcongr)) (Real.exp_pos _).le (by positivity)
      _ = 13 ! * (V ^ 5)⁻¹ * u ^ 11 * (ℓ ^ (-a) * w ^ (13 / 12 : ℝ)) := by ring
      _ ≤ 13 ! * (V ^ 5)⁻¹ * u ^ 11 * (2 * Λ ^ (-a)) := by gcongr
      _ = 2 ^ 12 * 13 ! * (Λ ^ (-a) * V ^ 6 * (2 ^ 11 * R ^ 11)⁻¹) := by
          rw [hu11]; field_simp
      _ ≤ 2 ^ 12 * 13 ! * (Λ ^ (-a) * V ^ 6 * ((R + ‖v‖) ^ 11)⁻¹) := by gcongr
      _ ≤ 2 ^ 13 * 13 ! * (Λ ^ (-a) * V ^ 6 * ((R + ‖v‖) ^ 11)⁻¹) := by
          gcongr
          · norm_num
          · norm_num

end BoltzmannBlowup.Torus
