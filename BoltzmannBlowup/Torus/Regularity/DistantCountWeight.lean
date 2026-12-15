module

public import BoltzmannBlowup.Torus.Regularity.TailCounting

/-!
# Weight bounds for the far counting estimate (§3.2, `eq:dergain`)

Auxiliary real bounds for `distant_count`:

* `distantCount_D_mono`: `D` is monotone in the bracket;
* `distantCount_D_ratio`: `(D(u)/D(v) + 1)⁸ ≤ 2⁸ 3^{1/3} (⟨u⟩/⟨v⟩)^{11/2}` for `⟨u⟩ ≥ ⟨v⟩`
  (as `log(e + b) ≤ 3 (b/a)^{1/2} log(e + a)` for `1 ≤ a ≤ b`);
* `distantCount_pointwise`: the pointwise splitting of the outer Carleman integrand
  into a potential part (`|z| ≤ ⟨v⟩`), a density part (`⟨v+z⟩ < ⟨v⟩ < |z|`)
  and a tail moment part (`⟨v⟩ ≤ ⟨v+z⟩`, `⟨v⟩ < |z|`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- `D(u) = ⟨u⟩^{2/3} log(e + ⟨u⟩)^{1/24}`. -/
private theorem distantCount_D_eq (u : Vel) :
    D u = bracket u ^ (2 / 3 : ℝ) * Real.log (Real.exp 1 + bracket u) ^ (1 / 24 : ℝ) := by
  have hw : widthExponent κ = 2 / 3 := by simp [widthExponent, κ, Kernel.constant]
  unfold D width; rw [hw]

/-- The bracket under a displacement. -/
private theorem distantCount_bracket_add (v b : Vel) : bracket (v + b) ≤ 2 * bracket v + ‖b‖ := by
  linarith [countTail_br_le (v + b), norm_add_le v b, countTail_norm_le_br v, countTail_one_le_br v]

/-- `D` at most doubles (by a factor `90`) when the bracket grows by a factor `18`. -/
private theorem distantCount_D_double {u v : Vel} (h : bracket u ≤ 18 * bracket v) : D u ≤ 90 * D v := by
  have hw : widthExponent κ = 2 / 3 := by simp [widthExponent, κ, Kernel.constant]
  unfold D width
  rw [hw]
  have hbv := countTail_one_le_br v
  have hbu := countTail_one_le_br u
  set bu := bracket u
  set bv := bracket v
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : bu ^ ((2 : ℝ) / 3) ≤ 18 * bv ^ ((2 : ℝ) / 3) := by
    calc bu ^ ((2 : ℝ) / 3) ≤ (18 * bv) ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) h (by norm_num)
      _ = 18 ^ ((2 : ℝ) / 3) * bv ^ ((2 : ℝ) / 3) := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 18 ^ (1 : ℝ) * bv ^ ((2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
            (by positivity)
      _ = 18 * bv ^ ((2 : ℝ) / 3) := by rw [Real.rpow_one]
  have hL1 : 1 ≤ Real.log (Real.exp 1 + bv) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith
  have hlog18 : Real.log 18 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h2 : 5 ≤ Real.exp 2 := by
      have := Real.quadratic_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num)
      linarith
    have : Real.exp 4 = Real.exp 2 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    nlinarith
  have h2 : Real.log (Real.exp 1 + bu) ≤ 5 * Real.log (Real.exp 1 + bv) := by
    calc Real.log (Real.exp 1 + bu) ≤ Real.log (18 * (Real.exp 1 + bv)) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log 18 + Real.log (Real.exp 1 + bv) :=
          Real.log_mul (by norm_num) (by positivity)
      _ ≤ _ := by linarith
  have hL0 : 0 ≤ Real.log (Real.exp 1 + bu) := by
    have : 1 ≤ Real.exp 1 + bu := by linarith
    exact Real.log_nonneg this
  have h3 : Real.log (Real.exp 1 + bu) ^ ((1 : ℝ) / 24) ≤
      5 * Real.log (Real.exp 1 + bv) ^ ((1 : ℝ) / 24) := by
    calc Real.log (Real.exp 1 + bu) ^ ((1 : ℝ) / 24)
        ≤ (5 * Real.log (Real.exp 1 + bv)) ^ ((1 : ℝ) / 24) :=
          Real.rpow_le_rpow hL0 h2 (by norm_num)
      _ = 5 ^ ((1 : ℝ) / 24) * Real.log (Real.exp 1 + bv) ^ ((1 : ℝ) / 24) :=
          Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 5 ^ (1 : ℝ) * Real.log (Real.exp 1 + bv) ^ ((1 : ℝ) / 24) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
            (by have : 0 ≤ Real.log (Real.exp 1 + bv) := by linarith
                positivity)
      _ = _ := by rw [Real.rpow_one]
  have hA : 0 ≤ bu ^ ((2 : ℝ) / 3) := by positivity
  have hB : 0 ≤ Real.log (Real.exp 1 + bu) ^ ((1 : ℝ) / 24) := by positivity
  calc bu ^ ((2 : ℝ) / 3) * Real.log (Real.exp 1 + bu) ^ ((1 : ℝ) / 24)
      ≤ (18 * bv ^ ((2 : ℝ) / 3)) * (5 * Real.log (Real.exp 1 + bv) ^ ((1 : ℝ) / 24)) :=
        mul_le_mul h1 h3 hB (by positivity)
    _ = _ := by ring

private theorem distantCount_one_le_log (b : ℝ) (hb : 1 ≤ b) : 1 ≤ Real.log (Real.exp 1 + b) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  linarith

/-- `D` is monotone in the bracket. -/
theorem distantCount_D_mono {u v : Vel} (h : bracket u ≤ bracket v) : D u ≤ D v := by
  rw [distantCount_D_eq, distantCount_D_eq]
  have hu := countTail_one_le_br u
  have hl := distantCount_one_le_log _ hu
  have h1 : bracket u ^ (2 / 3 : ℝ) ≤ bracket v ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow (by linarith) h (by norm_num)
  have h2 : Real.log (Real.exp 1 + bracket u) ^ (1 / 24 : ℝ) ≤
      Real.log (Real.exp 1 + bracket v) ^ (1 / 24 : ℝ) :=
    Real.rpow_le_rpow (by linarith) (Real.log_le_log (by linarith [Real.exp_pos 1]) (by linarith))
      (by norm_num)
  exact mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)

/-- `log(e + b) ≤ 3 (b/a)^{1/2} log(e + a)` for `1 ≤ a ≤ b`. -/
private theorem distantCount_log_ratio {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log (Real.exp 1 + b) ≤ 3 * (b / a) ^ (1 / 2 : ℝ) * Real.log (Real.exp 1 + a) := by
  have ha0 : 0 < a := by linarith
  have hq : 1 ≤ b / a := by rw [one_le_div ha0]; exact hab
  have hl := distantCount_one_le_log a ha
  have he := Real.exp_pos 1
  have h1 : Real.exp 1 + b ≤ (Real.exp 1 + a) * (b / a) := by
    rw [mul_div_assoc', le_div_iff₀ ha0]
    nlinarith
  have h2 : Real.log (Real.exp 1 + b) ≤ Real.log (Real.exp 1 + a) + Real.log (b / a) := by
    have hea : 0 < Real.exp 1 + a := by linarith
    have heb : 0 < Real.exp 1 + b := by linarith
    rw [← Real.log_mul hea.ne' (by positivity)]
    exact Real.log_le_log heb h1
  have h3 : Real.log (b / a) ≤ (b / a) ^ (1 / 2 : ℝ) / (1 / 2) :=
    Real.log_le_rpow_div (by positivity) (by norm_num)
  have h4 : 1 ≤ (b / a) ^ (1 / 2 : ℝ) := Real.one_le_rpow hq (by norm_num)
  nlinarith

/-- The weight ratio for `⟨v⟩ ≤ ⟨u⟩`:
`(D(u)/D(v) + 1)⁸ ≤ 2⁸ 3^{1/3} (⟨u⟩/⟨v⟩)^{11/2}`. -/
theorem distantCount_D_ratio {u v : Vel} (h : bracket v ≤ bracket u) :
    (D u / D v + 1) ^ 8 ≤
      2 ^ 8 * 3 ^ (1 / 3 : ℝ) * (bracket u / bracket v) ^ (11 / 2 : ℝ) := by
  set a := bracket v with ha_def
  set b := bracket u with hb_def
  have ha : 1 ≤ a := countTail_one_le_br v
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hq : 0 < b / a := by positivity
  have hDv : 0 < D v := by linarith [one_le_D v]
  have hR1 : 1 ≤ D u / D v := by rw [one_le_div hDv]; exact distantCount_D_mono h
  set La := Real.log (Real.exp 1 + a)
  have hLa : 1 ≤ La := distantCount_one_le_log a ha
  have hlog := distantCount_log_ratio ha h
  have hDu : D u ≤ 3 ^ (1 / 24 : ℝ) * (b / a) ^ (11 / 16 : ℝ) * D v := by
    rw [distantCount_D_eq u, distantCount_D_eq v, ← ha_def, ← hb_def]
    have h1 : Real.log (Real.exp 1 + b) ^ (1 / 24 : ℝ) ≤
        3 ^ (1 / 24 : ℝ) * (b / a) ^ (1 / 48 : ℝ) * La ^ (1 / 24 : ℝ) := by
      calc _ ≤ (3 * (b / a) ^ (1 / 2 : ℝ) * La) ^ (1 / 24 : ℝ) :=
            Real.rpow_le_rpow (by linarith [distantCount_one_le_log b (ha.trans h)]) hlog
              (by norm_num)
        _ = _ := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hq.le]
            norm_num
    have h2 : b ^ (2 / 3 : ℝ) = (b / a) ^ (2 / 3 : ℝ) * a ^ (2 / 3 : ℝ) := by
      rw [Real.div_rpow hb0.le ha0.le]
      field_simp
    have h3 : (b / a) ^ (2 / 3 : ℝ) * (b / a) ^ (1 / 48 : ℝ) = (b / a) ^ (11 / 16 : ℝ) := by
      rw [← Real.rpow_add hq]; norm_num
    calc b ^ (2 / 3 : ℝ) * Real.log (Real.exp 1 + b) ^ (1 / 24 : ℝ)
        ≤ b ^ (2 / 3 : ℝ) * (3 ^ (1 / 24 : ℝ) * (b / a) ^ (1 / 48 : ℝ) * La ^ (1 / 24 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 3 ^ (1 / 24 : ℝ) * ((b / a) ^ (2 / 3 : ℝ) * (b / a) ^ (1 / 48 : ℝ)) *
            (a ^ (2 / 3 : ℝ) * La ^ (1 / 24 : ℝ)) := by rw [h2]; ring
      _ = _ := by rw [h3]
  have hR : D u / D v ≤ 3 ^ (1 / 24 : ℝ) * (b / a) ^ (11 / 16 : ℝ) := by
    rw [div_le_iff₀ hDv]; exact hDu
  calc (D u / D v + 1) ^ 8 ≤ (2 * (3 ^ (1 / 24 : ℝ) * (b / a) ^ (11 / 16 : ℝ))) ^ 8 := by
        gcongr
        linarith
    _ = _ := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast (3 ^ (1 / 24 : ℝ)) 8,
          ← Real.rpow_natCast ((b / a) ^ (11 / 16 : ℝ)) 8, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul hq.le]
        norm_num
        ring

private theorem distantCount_id2 {a : ℝ} (ha : 0 < a) :
    (a / 3) ^ (-(7 / 3 : ℝ)) / a ^ 2 = 3 ^ (7 / 3 : ℝ) * a ^ (-(13 / 3 : ℝ)) := by
  rw [Real.div_rpow ha.le (by norm_num), show (-(13 / 3 : ℝ)) = -(7 / 3) + (-2 : ℝ) by norm_num,
    Real.rpow_add ha, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_neg ha.le (2 : ℝ),
    Real.rpow_two]
  field_simp

private theorem distantCount_id3 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b / a) ^ (11 / 2 : ℝ) * (b / 9) ^ (-(7 / 3 : ℝ)) / (b / 3) ^ 2 =
      9 ^ (7 / 3 : ℝ) * 9 * a ^ (-(11 / 2 : ℝ)) * b ^ (7 / 6 : ℝ) := by
  have e1 : (b / a) ^ (11 / 2 : ℝ) = b ^ (11 / 2 : ℝ) / a ^ (11 / 2 : ℝ) :=
    Real.div_rpow hb.le ha.le _
  have e2 : (b / 9) ^ (-(7 / 3 : ℝ)) = 9 ^ (7 / 3 : ℝ) / b ^ (7 / 3 : ℝ) := by
    rw [Real.rpow_neg (by positivity), Real.div_rpow hb.le (by norm_num), inv_div]
  have e3 : b ^ (11 / 2 : ℝ) = b ^ (7 / 6 : ℝ) * b ^ (7 / 3 : ℝ) * b ^ 2 := by
    rw [← Real.rpow_add hb, ← Real.rpow_natCast, ← Real.rpow_add hb]; norm_num
  have e4 : a ^ (-(11 / 2 : ℝ)) = 1 / a ^ (11 / 2 : ℝ) := by rw [Real.rpow_neg ha.le, one_div]
  have h1 : 0 < a ^ (11 / 2 : ℝ) := by positivity
  have h2 : 0 < b ^ (7 / 3 : ℝ) := by positivity
  rw [e1, e2, e3, e4]
  field_simp
  ring

/-- The pointwise splitting of the outer Carleman integrand of the far count,
with the plane threshold `r = max(3⟨v⟩, |z|/3)`: a potential part (`|z| ≤ ⟨v⟩`),
a density part (`⟨v+z⟩ < ⟨v⟩ < |z|`) and a tail moment part
(`⟨v⟩ ≤ ⟨v+z⟩`, `⟨v⟩ < |z|`). -/
theorem distantCount_pointwise {v z : Vel} (hz : z ≠ 0) {Wa Wf : ℝ} (hWa : 0 ≤ Wa)
    (hWf : Wa ≤ Wf) :
    Wa * (D (v + z) / D v + 1) ^ 8 * max (3 * bracket v) (‖z‖ / 3) ^ (-(7 / 3 : ℝ)) /
        ‖z‖ ^ 2 ≤
      91 ^ 8 * bracket v ^ (-(7 / 3 : ℝ)) * (Wf / ‖z‖ ^ 2) +
      2 ^ 8 * 3 ^ (7 / 3 : ℝ) * bracket v ^ (-(13 / 3 : ℝ)) * Wf +
      2 ^ 8 * 3 ^ (1 / 3 : ℝ) * (9 ^ (7 / 3 : ℝ) * 9) * bracket v ^ (-(11 / 2 : ℝ)) *
        (if bracket v ≤ bracket (v + z) then Wa * bracket (v + z) ^ (7 / 6 : ℝ) else 0) := by
  set a := bracket v with ha_def
  set b := bracket (v + z) with hb_def
  set s := ‖z‖ with hs_def
  set r := max (3 * a) (s / 3) with hr_def
  have ha : 1 ≤ a := countTail_one_le_br v
  have ha0 : 0 < a := by linarith
  have hb : 1 ≤ b := countTail_one_le_br _
  have hb0 : 0 < b := by linarith
  have hs0 : 0 < s := norm_pos_iff.mpr hz
  have hbs : b ≤ 2 * a + s := distantCount_bracket_add v z
  have hDv : 0 < D v := by linarith [one_le_D v]
  have hR0 : 0 ≤ D (v + z) / D v := div_nonneg (by linarith [one_le_D (v + z)]) hDv.le
  have hr3 : 3 * a ≤ r := le_max_left _ _
  have hrs : s / 3 ≤ r := le_max_right _ _
  have hr0 : 0 < r := by linarith
  have hWf0 : 0 ≤ Wf := hWa.trans hWf
  have hT1 : 0 ≤ 91 ^ 8 * a ^ (-(7 / 3 : ℝ)) * (Wf / s ^ 2) := by positivity
  have hT2 : 0 ≤ 2 ^ 8 * 3 ^ (7 / 3 : ℝ) * a ^ (-(13 / 3 : ℝ)) * Wf := by positivity
  have hT3 : 0 ≤ 2 ^ 8 * 3 ^ (1 / 3 : ℝ) * (9 ^ (7 / 3 : ℝ) * 9) * a ^ (-(11 / 2 : ℝ)) *
      (if a ≤ b then Wa * b ^ (7 / 6 : ℝ) else 0) := by
    split_ifs <;> positivity
  have hrp : 0 ≤ r ^ (-(7 / 3 : ℝ)) := by positivity
  rcases le_or_gt s a with h1 | h1
  · -- the potential part
    have hD : D (v + z) ≤ 90 * D v := distantCount_D_double (by linarith)
    have hR : D (v + z) / D v + 1 ≤ 91 := by
      have : D (v + z) / D v ≤ 90 := by rw [div_le_iff₀ hDv]; linarith
      linarith
    have hr : r ^ (-(7 / 3 : ℝ)) ≤ a ^ (-(7 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ha0 (by linarith) (by norm_num)
    have hX : (D (v + z) / D v + 1) ^ 8 ≤ 91 ^ 8 := pow_le_pow_left₀ (by linarith) hR 8
    have key : Wa * (D (v + z) / D v + 1) ^ 8 * r ^ (-(7 / 3 : ℝ)) ≤
        Wf * 91 ^ 8 * a ^ (-(7 / 3 : ℝ)) :=
      mul_le_mul (mul_le_mul hWf hX (by positivity) hWf0) hr hrp (by positivity)
    calc _ ≤ Wf * 91 ^ 8 * a ^ (-(7 / 3 : ℝ)) / s ^ 2 :=
          div_le_div_of_nonneg_right key (by positivity)
      _ = 91 ^ 8 * a ^ (-(7 / 3 : ℝ)) * (Wf / s ^ 2) := by ring
      _ ≤ _ := by linarith
  rcases lt_or_ge b a with h2 | h2
  · -- the density part
    have hD : D (v + z) ≤ D v := distantCount_D_mono h2.le
    have hR : D (v + z) / D v + 1 ≤ 2 := by
      have : D (v + z) / D v ≤ 1 := by rw [div_le_iff₀ hDv]; linarith
      linarith
    have hr : r ^ (-(7 / 3 : ℝ)) ≤ (a / 3) ^ (-(7 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have hX : (D (v + z) / D v + 1) ^ 8 ≤ 2 ^ 8 := pow_le_pow_left₀ (by linarith) hR 8
    have key : Wa * (D (v + z) / D v + 1) ^ 8 * r ^ (-(7 / 3 : ℝ)) ≤
        Wf * 2 ^ 8 * (a / 3) ^ (-(7 / 3 : ℝ)) :=
      mul_le_mul (mul_le_mul hWf hX (by positivity) hWf0) hr hrp (by positivity)
    calc _ ≤ Wf * 2 ^ 8 * (a / 3) ^ (-(7 / 3 : ℝ)) / a ^ 2 := by
          refine div_le_div₀ (by positivity) key (by positivity) ?_
          exact pow_le_pow_left₀ ha0.le h1.le 2
      _ = Wf * 2 ^ 8 * ((a / 3) ^ (-(7 / 3 : ℝ)) / a ^ 2) := by ring
      _ = 2 ^ 8 * 3 ^ (7 / 3 : ℝ) * a ^ (-(13 / 3 : ℝ)) * Wf := by
          rw [distantCount_id2 ha0]; ring
      _ ≤ _ := by linarith
  · -- the tail moment part
    have hX : (D (v + z) / D v + 1) ^ 8 ≤ 2 ^ 8 * 3 ^ (1 / 3 : ℝ) * (b / a) ^ (11 / 2 : ℝ) :=
      distantCount_D_ratio h2
    have hr : r ^ (-(7 / 3 : ℝ)) ≤ (b / 9) ^ (-(7 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have key : Wa * (D (v + z) / D v + 1) ^ 8 * r ^ (-(7 / 3 : ℝ)) ≤
        Wa * (2 ^ 8 * 3 ^ (1 / 3 : ℝ) * (b / a) ^ (11 / 2 : ℝ)) * (b / 9) ^ (-(7 / 3 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hX hWa) hr hrp (by positivity)
    have hT3' : 2 ^ 8 * 3 ^ (1 / 3 : ℝ) * (9 ^ (7 / 3 : ℝ) * 9) * a ^ (-(11 / 2 : ℝ)) *
        (if a ≤ b then Wa * b ^ (7 / 6 : ℝ) else 0) =
        2 ^ 8 * 3 ^ (1 / 3 : ℝ) * (9 ^ (7 / 3 : ℝ) * 9) * a ^ (-(11 / 2 : ℝ)) *
          (Wa * b ^ (7 / 6 : ℝ)) := by simp only [h2, ↓reduceIte]
    calc _ ≤ Wa * (2 ^ 8 * 3 ^ (1 / 3 : ℝ) * (b / a) ^ (11 / 2 : ℝ)) *
          (b / 9) ^ (-(7 / 3 : ℝ)) / (b / 3) ^ 2 := by
          refine div_le_div₀ (by positivity) key (by positivity) ?_
          exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = Wa * (2 ^ 8 * 3 ^ (1 / 3 : ℝ)) *
          ((b / a) ^ (11 / 2 : ℝ) * (b / 9) ^ (-(7 / 3 : ℝ)) / (b / 3) ^ 2) := by ring
      _ = 2 ^ 8 * 3 ^ (1 / 3 : ℝ) * (9 ^ (7 / 3 : ℝ) * 9) * a ^ (-(11 / 2 : ℝ)) *
          (Wa * b ^ (7 / 6 : ℝ)) := by rw [distantCount_id3 ha0 hb0]; ring
      _ ≤ _ := by rw [← hT3']; linarith

end BoltzmannBlowup.Torus
