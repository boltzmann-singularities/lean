module

public import BoltzmannBlowup.Torus.Fourier.Variables
public import BoltzmannBlowup.Torus.Fourier.FreeCoeff

/-!
# The free term in Fourier variables (§4.1, `eq:initfour`)

The moving-frame coefficients of the free solution with unit amplitude are
bounded by `C b_k ⟨R_k ζ⟩^{-6}` (`free_decay`, the case `N = 6` of (4.4), `eq:initfour`).
Integration on lines and in volume of this bound gives the four estimates
(4.3), `eq:four` (`free_fourierBounds`), since `R_k ≥ 1/4` and `n_k ≤ 4 R_k²`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace Real ContDiff

namespace BoltzmannBlowup.Torus

/-! ### Elementary bounds on the scales -/

/-- The logarithm `L_k = log(e + n_k)` is at most `4 n_k`. -/
theorem Lk_le (k : Lattice) : Lk k ≤ 4 * nk k := by
  have hn := one_le_nk k
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h1 : Real.exp 1 + nk k ≤ Real.exp 1 * (1 + nk k) := by nlinarith
  have h2 : Real.log (Real.exp 1 + nk k) ≤ Real.log (Real.exp 1 * (1 + nk k)) :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at h2
  have h3 := Real.log_le_sub_one_of_pos (show 0 < 1 + nk k by positivity)
  unfold Lk
  linarith

private theorem inv_four_nk_le_rpow {a : ℝ} (ha1 : a ≤ 1) (k : Lattice) :
    (4 * nk k)⁻¹ ≤ Lk k ^ (-a) := by
  have hL := one_lt_Lk k
  calc (4 * nk k)⁻¹ ≤ (Lk k)⁻¹ := inv_anti₀ (Lk_pos k) (Lk_le k)
    _ = Lk k ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
    _ ≤ Lk k ^ (-a) := Real.rpow_le_rpow_of_exponent_le hL.le (by linarith)

private theorem quarter_le_Rk (k : Lattice) : 1 / 4 ≤ Rk k := by
  have hn := one_le_nk k
  have h1 : nk k ≤ nk k ^ (3 / 2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn (show (1 : ℝ) ≤ 3 / 2 by norm_num)
  have h2 := inv_four_nk_le_rpow (a := 1 / 16) (by norm_num) k
  unfold Rk
  calc 1 / 4 = nk k * (4 * nk k)⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul h1 h2 (by positivity) (by positivity)

private theorem nk_le_Rk_sq (k : Lattice) : nk k ≤ 4 * Rk k ^ 2 := by
  have hn := one_le_nk k
  have hL := Lk_pos k
  have h2 := inv_four_nk_le_rpow (a := 1 / 8) (by norm_num) k
  have hR : Rk k ^ 2 = nk k ^ 3 * Lk k ^ (-(1 / 8 : ℝ)) := by
    unfold Rk
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (Lk k ^ _), ← Real.rpow_mul (by linarith),
      ← Real.rpow_mul hL.le]
    norm_num
  rw [hR]
  have : nk k ^ 3 * (4 * nk k)⁻¹ = nk k ^ 2 / 4 := by field_simp
  have h3 : nk k ≤ nk k ^ 2 := by nlinarith
  calc nk k ≤ 4 * (nk k ^ 3 * (4 * nk k)⁻¹) := by rw [this]; linarith
    _ ≤ _ := by gcongr

/-! ### The bracket weight -/

/-- `⟨x⟩^{-6} = (1+|x|²)^{-3}`. -/
theorem bracket_rpow_neg_six (x : Vel) :
    bracket x ^ (-6 : ℝ) = (1 + ‖x‖ ^ 2) ^ (-6 / 2 : ℝ) := by
  rw [bracket, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  norm_num

/-- `⟨x⟩^{-6} = (1 + |x|²)^{-3}`. -/
theorem bracket_rpow_neg_six_eq_inv (x : Vel) :
    bracket x ^ (-6 : ℝ) = ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := by
  rw [bracket_rpow_neg_six, show (-6 / 2 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg
    (by positivity), Real.rpow_natCast]

/-- `⟨x⟩^{-6}` is positive. -/
theorem bracket_rpow_neg_six_pos (x : Vel) : 0 < bracket x ^ (-6 : ℝ) := by
  rw [bracket_rpow_neg_six_eq_inv]; positivity

private theorem bracket_rpow_neg_six_le_one (x : Vel) : bracket x ^ (-6 : ℝ) ≤ 1 := by
  rw [bracket_rpow_neg_six_eq_inv]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [sq_nonneg ‖x‖]))

private theorem bracket_integrable : Integrable (fun x : Vel => bracket x ^ (-6 : ℝ)) := by
  simp_rw [bracket_rpow_neg_six]
  exact integrable_rpow_neg_one_add_norm_sq (by simp; norm_num)

/-- `I₆ = ∫ ⟨ζ⟩^{-6} dζ`. -/
private def I₆ : ℝ := ∫ x : Vel, bracket x ^ (-6 : ℝ)

private theorem I₆_nonneg : 0 ≤ I₆ := integral_nonneg fun x => (bracket_rpow_neg_six_pos x).le

private theorem bracket_smul_le {R : ℝ} (hR : 1 / 4 ≤ R) (ζ : Vel) :
    bracket (R • ζ) ^ (-6 : ℝ) ≤ 4096 * bracket ζ ^ (-6 : ℝ) := by
  rw [bracket_rpow_neg_six_eq_inv, bracket_rpow_neg_six_eq_inv, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by linarith)]
  have hb : 0 < 1 + ‖ζ‖ ^ 2 := by positivity
  have h : (1 + ‖ζ‖ ^ 2) / 16 ≤ 1 + (R * ‖ζ‖) ^ 2 := by
    have : 1 / 16 ≤ R ^ 2 := by nlinarith
    nlinarith [sq_nonneg ‖ζ‖, mul_le_mul_of_nonneg_right this (sq_nonneg ‖ζ‖)]
  have h3 : ((1 + ‖ζ‖ ^ 2) / 16) ^ 3 ≤ (1 + (R * ‖ζ‖) ^ 2) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h 3
  calc ((1 + (R * ‖ζ‖) ^ 2) ^ 3)⁻¹ ≤ (((1 + ‖ζ‖ ^ 2) / 16) ^ 3)⁻¹ :=
        inv_anti₀ (by positivity) h3
    _ = 4096 * ((1 + ‖ζ‖ ^ 2) ^ 3)⁻¹ := by field_simp; norm_num

private theorem integral_bracket_smul {R : ℝ} (hR : 0 < R) :
    ∫ x : Vel, bracket (R • x) ^ (-6 : ℝ) = (R ^ 3)⁻¹ * I₆ := by
  rw [Measure.integral_comp_smul (volume : Measure Vel) (fun x => bracket x ^ (-6 : ℝ)) R,
    show Module.finrank ℝ Vel = 3 by simp, abs_of_nonneg (by positivity), smul_eq_mul, I₆]

/-- On every line, `∫ ⟨R(a + r u)⟩^{-6} dr ≤ π / R`. -/
private theorem integral_line_le {R : ℝ} (hR : 0 < R) (a u : Vel) (hu : ‖u‖ = 1) :
    ∫⁻ r : ℝ, ENNReal.ofReal (bracket (R • (a + r • u)) ^ (-6 : ℝ)) ≤
      ENNReal.ofReal (Real.pi / R) := by
  set c := ⟪a, u⟫
  have hpt : ∀ r : ℝ, bracket (R • (a + r • u)) ^ (-6 : ℝ) ≤ (1 + (R * (r + c)) ^ 2)⁻¹ := by
    intro r
    rw [bracket_rpow_neg_six_eq_inv]
    have hin : |r + c| ≤ ‖a + r • u‖ := by
      have h := abs_real_inner_le_norm (a + r • u) u
      rw [hu, mul_one, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu] at h
      simpa [c, add_comm] using h
    have h1 : (R * (r + c)) ^ 2 ≤ ‖R • (a + r • u)‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, mul_pow, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg R)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hin 2
    have h2 : 1 + ‖R • (a + r • u)‖ ^ 2 ≤ (1 + ‖R • (a + r • u)‖ ^ 2) ^ 3 :=
      le_self_pow₀ (by nlinarith [sq_nonneg ‖R • (a + r • u)‖]) (by norm_num)
    exact inv_anti₀ (by positivity) (by linarith)
  have hint : Integrable (fun r : ℝ => (1 + (R * (r + c)) ^ 2)⁻¹) := by
    have := (integrable_inv_one_add_sq.comp_mul_left' hR.ne').comp_add_right c
    simpa [Function.comp_def] using this
  have hval : ∫ r : ℝ, (1 + (R * (r + c)) ^ 2)⁻¹ = Real.pi / R := by
    rw [integral_add_right_eq_self (fun r => (1 + (R * r) ^ 2)⁻¹) c,
      Measure.integral_comp_mul_left (fun r => (1 + r ^ 2)⁻¹) R, integral_univ_inv_one_add_sq,
      abs_of_pos (inv_pos.mpr hR), smul_eq_mul]
    field_simp
  calc ∫⁻ r : ℝ, ENNReal.ofReal (bracket (R • (a + r • u)) ^ (-6 : ℝ))
      ≤ ∫⁻ r : ℝ, ENNReal.ofReal ((1 + (R * (r + c)) ^ 2)⁻¹) :=
        lintegral_mono fun r => ENNReal.ofReal_le_ofReal (hpt r)
    _ = ENNReal.ofReal (Real.pi / R) := by
        rw [← hval, ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun r => by positivity)]

/-! ### The free decay (4.4) -/

/-- `(1 + x)³ ≤ 7 (1 + x³)` for `x ≥ 0`. -/
private theorem fourierFree_cube_le {x : ℝ} (hx : 0 ≤ x) : (1 + x) ^ 3 ≤ 7 * (1 + x ^ 3) := by
  nlinarith [sq_nonneg (x - 1), mul_nonneg hx (sq_nonneg (x - 1))]

/-- The free decay (4.4) with `N = 6`. The moving-frame coefficient of the free
solution with unit amplitude is independent of `t`, equal to the velocity
Fourier transform of `π^{3/2} B(V) A(V)^{-3/2} e^{-π²|k|²/A(V)}`
(`fourierFree_psi_free`). Its size is at most `∫ |amp| ≲ b_k`, and six integrations
by parts with the weighted symbol bounds (`fourierFree_amp_deriv_le`) and the
concentration of the amplitude at `V ≳ R_k` (`fourierFree_ampMajor_le`) give
`|ζ|⁶ |ψ| ≲ b_k R_k^{-6}`. -/
theorem free_decay : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ∀ t ∈ Icc (0 : ℝ) 2, ∀ ζ,
    ‖psi (free 1) k t ζ‖ ≤ C * bk k * bracket (Rk k • ζ) ^ (-6 : ℝ) := by
  obtain ⟨C₁, hC₁, hD⟩ := fourierFree_amp_deriv_le
  obtain ⟨C₂, hC₂, hM⟩ := fourierFree_ampMajor_le
  set J₅ := ∫ u : Vel, ((1 + ‖u‖) ^ 5)⁻¹ with hJ₅
  set J₁₁ := ∫ u : Vel, ((1 + ‖u‖) ^ 11)⁻¹ with hJ₁₁
  have hJ₅0 : 0 ≤ J₅ := integral_nonneg fun u => by positivity
  have hJ₁₁0 : 0 ≤ J₁₁ := integral_nonneg fun u => by positivity
  set K₁ := C₁ * C₂ * 4 ^ 6 * J₅
  set K₂ := C₁ * C₂ * J₁₁
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  refine ⟨7 * (K₁ + K₂), by positivity, fun k t _ ζ => ?_⟩
  set lam := π ^ 2 * ‖lat k‖ ^ 2 with hlam
  have hlam0 : 0 ≤ lam := by positivity
  set a := amp lam
  have hac : ContDiff ℝ ∞ a := amp_contDiff lam
  set F : Vel → ℂ := ⇑Complex.ofRealLI ∘ a with hFdef
  have hFv : ∀ v, F v = ((a v : ℝ) : ℂ) := fun v => rfl
  have hF : ContDiff ℝ ∞ F := Complex.ofRealLI.contDiff.comp hac
  have hnormD : ∀ (m : ℕ) v, ‖iteratedFDeriv ℝ m F v‖ = ‖iteratedFDeriv ℝ m a v‖ :=
    fun m v => Complex.ofRealLI.norm_iteratedFDeriv_comp_left hac.contDiffAt
      (by exact_mod_cast le_top)
  have hR := Rk_pos k
  have hR4 := quarter_le_Rk k
  set R := Rk k
  set Λa := Lk k ^ (-(41 / 40 : ℝ)) with hΛa
  have hΛa0 : 0 < Λa := Real.rpow_pos_of_pos (Lk_pos k) _
  have hbk : Λa = bk k * R ^ 2 := (fourierFree_bk_mul_Rk_sq k).symm
  -- derivative bounds
  have hDm : ∀ m : ℕ, m ≤ 6 → ∀ v, ‖iteratedFDeriv ℝ m a v‖ ≤ C₁ * ampMajor lam v := by
    intro m hm v
    have h := hD lam hlam0 m hm v
    have h1 : 1 ≤ bracket v ^ m := one_le_pow₀ (one_le_bracket v)
    nlinarith [norm_nonneg (iteratedFDeriv ℝ m a v)]
  have hint : ∀ m : ℕ, m ≤ 6 → Integrable (iteratedFDeriv ℝ m F) := by
    intro m hm
    refine (B_mul_A_rpow_integrable.const_mul C₁).mono'
      (hF.continuous_iteratedFDeriv (by exact_mod_cast le_top)).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    rw [hnormD]
    exact (hDm m hm v).trans (mul_le_mul_of_nonneg_left (ampMajor_le lam hlam0 v).2 hC₁)
  -- the scaled integrals
  obtain ⟨hi5, he5⟩ := fourierFree_integral_scale (m := 5) hR (by norm_num)
  obtain ⟨hi11, he11⟩ := fourierFree_integral_scale (m := 11) hR (by norm_num)
  rw [fourierFree_psi_free]
  set I := ∫ v, Complex.exp (-((⟪ζ, v⟫ : ℝ) : ℂ) * Complex.I) * ((amp lam v : ℝ) : ℂ) with hIdef
  have hIF : I = ∫ v, Complex.exp (-((⟪ζ, v⟫ : ℝ) : ℂ) * Complex.I) * F v := rfl
  -- size: `‖I‖ ≤ K₁ b_k`
  have hsize : ‖I‖ ≤ K₁ * bk k := by
    have hpt : ∀ v, ‖Complex.exp (-((⟪ζ, v⟫ : ℝ) : ℂ) * Complex.I) * ((amp lam v : ℝ) : ℂ)‖ ≤
        C₁ * C₂ * 4 ^ 6 * Λa * ((R + ‖v‖) ^ 5)⁻¹ := by
      intro v
      rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real]
      have h0 := hDm 0 (by norm_num) v
      rw [norm_iteratedFDeriv_zero] at h0
      have hV := bracket_pos v
      have hRv : 0 < R + ‖v‖ := by positivity
      have hV4 : bracket v ≤ 4 * (R + ‖v‖) := by
        have : bracket v ≤ 1 + ‖v‖ := by
          rw [bracket, Real.sqrt_le_left (by positivity)]; nlinarith [norm_nonneg v]
        nlinarith [norm_nonneg v]
      have hV6 : bracket v ^ 6 * ((R + ‖v‖) ^ 11)⁻¹ ≤ 4 ^ 6 * ((R + ‖v‖) ^ 5)⁻¹ := by
        have h6 : bracket v ^ 6 ≤ (4 * (R + ‖v‖)) ^ 6 := pow_le_pow_left₀ hV.le hV4 6
        calc bracket v ^ 6 * ((R + ‖v‖) ^ 11)⁻¹ ≤ (4 * (R + ‖v‖)) ^ 6 * ((R + ‖v‖) ^ 11)⁻¹ :=
              mul_le_mul_of_nonneg_right h6 (by positivity)
          _ = 4 ^ 6 * ((R + ‖v‖) ^ 5)⁻¹ := by field_simp
      calc ‖amp lam v‖ ≤ C₁ * ampMajor lam v := h0
        _ ≤ C₁ * (C₂ * (Λa * bracket v ^ 6 * ((R + ‖v‖) ^ 11)⁻¹)) :=
            mul_le_mul_of_nonneg_left (hM k v) hC₁
        _ = C₁ * C₂ * Λa * (bracket v ^ 6 * ((R + ‖v‖) ^ 11)⁻¹) := by ring
        _ ≤ C₁ * C₂ * Λa * (4 ^ 6 * ((R + ‖v‖) ^ 5)⁻¹) := by gcongr
        _ = _ := by ring
    calc ‖I‖ ≤ ∫ v, C₁ * C₂ * 4 ^ 6 * Λa * ((R + ‖v‖) ^ 5)⁻¹ :=
          norm_integral_le_of_norm_le (hi5.const_mul _) (ae_of_all _ hpt)
      _ = C₁ * C₂ * 4 ^ 6 * Λa * (R ^ 3 * (R ^ 5)⁻¹ * J₅) := by rw [integral_const_mul, he5]
      _ = K₁ * bk k := by rw [hbk]; field_simp; ring
  -- decay: `|ζ|⁶ ‖I‖ ≤ K₂ b_k R^{-6}`
  have hdecay : ‖ζ‖ ^ 6 * ‖I‖ ≤ K₂ * bk k * (R ^ 6)⁻¹ := by
    have h := fourierFree_fourier_decay hF hint ζ
    rw [← hIF] at h
    have hpt : ∀ v, ‖iteratedFDeriv ℝ 6 F v‖ ≤ C₁ * C₂ * Λa * ((R + ‖v‖) ^ 11)⁻¹ := by
      intro v
      rw [hnormD]
      have h6 := hD lam hlam0 6 le_rfl v
      have hV6 : 0 < bracket v ^ 6 := pow_pos (bracket_pos v) 6
      have h7 : ‖iteratedFDeriv ℝ 6 a v‖ * bracket v ^ 6 ≤
          (C₁ * C₂ * Λa * ((R + ‖v‖) ^ 11)⁻¹) * bracket v ^ 6 := by
        calc ‖iteratedFDeriv ℝ 6 a v‖ * bracket v ^ 6 ≤ C₁ * ampMajor lam v := h6
          _ ≤ C₁ * (C₂ * (Λa * bracket v ^ 6 * ((R + ‖v‖) ^ 11)⁻¹)) :=
              mul_le_mul_of_nonneg_left (hM k v) hC₁
          _ = _ := by ring
      exact le_of_mul_le_mul_right h7 hV6
    have hint6 : Integrable fun v => ‖iteratedFDeriv ℝ 6 F v‖ := (hint 6 le_rfl).norm
    calc ‖ζ‖ ^ 6 * ‖I‖ ≤ ∫ v, ‖iteratedFDeriv ℝ 6 F v‖ := h
      _ ≤ ∫ v, C₁ * C₂ * Λa * ((R + ‖v‖) ^ 11)⁻¹ :=
          integral_mono hint6 (hi11.const_mul _) hpt
      _ = C₁ * C₂ * Λa * (R ^ 3 * (R ^ 11)⁻¹ * J₁₁) := by rw [integral_const_mul, he11]
      _ = K₂ * bk k * (R ^ 6)⁻¹ := by rw [hbk]; field_simp; ring
  -- combine
  have hb := bk_pos k
  set x := (R * ‖ζ‖) ^ 2 with hx
  have hx0 : 0 ≤ x := sq_nonneg _
  have hbr : bracket (R • ζ) ^ (-6 : ℝ) = ((1 + x) ^ 3)⁻¹ := by
    rw [bracket_rpow_neg_six_eq_inv, norm_smul, Real.norm_of_nonneg hR.le]
  rw [hbr, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hx3 : ‖I‖ * x ^ 3 ≤ K₂ * bk k := by
    have : ‖I‖ * x ^ 3 = R ^ 6 * (‖ζ‖ ^ 6 * ‖I‖) := by rw [hx]; ring
    rw [this]
    calc R ^ 6 * (‖ζ‖ ^ 6 * ‖I‖) ≤ R ^ 6 * (K₂ * bk k * (R ^ 6)⁻¹) := by gcongr
      _ = K₂ * bk k := by field_simp
  have hc := fourierFree_cube_le hx0
  calc ‖I‖ * (1 + x) ^ 3 ≤ ‖I‖ * (7 * (1 + x ^ 3)) := by gcongr
    _ = 7 * (‖I‖ + ‖I‖ * x ^ 3) := by ring
    _ ≤ 7 * (K₁ * bk k + K₂ * bk k) := by gcongr
    _ = 7 * (K₁ + K₂) * bk k := by ring

/-! ### The four estimates for the free term -/

/-- The free solution satisfies the four estimates (4.3), by (4.4). -/
theorem free_fourierBounds : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ FourierBounds C₀ (free 1) := by
  obtain ⟨C, hC, hdec⟩ := free_decay
  set K := 4096 + Real.pi * 4 + 4 * I₆ + Real.sqrt I₆ with hK
  have hI := I₆_nonneg
  have hKpos : 0 ≤ K := by positivity
  refine ⟨C * K, by positivity,
    fun k ζ => ENNReal.ofReal (C * bk k * bracket (Rk k • ζ) ^ (-6 : ℝ)), ⟨fun k => ?_,
    fun k ζ => ?_, fun k a u hu => ?_, fun k => ?_, fun k => ?_⟩, fun k t ht ζ => ?_⟩
  · refine ENNReal.measurable_ofReal.comp ((measurable_const.mul measurable_const).mul ?_)
    unfold bracket
    fun_prop
  · -- weighted supremum
    refine ENNReal.ofReal_le_ofReal ?_
    have hb := bk_pos k
    have h := bracket_smul_le (quarter_le_Rk k) ζ
    have hz := bracket_rpow_neg_six_pos ζ
    have : 4096 ≤ K := by have := Real.pi_pos; nlinarith [Real.sqrt_nonneg I₆]
    calc C * bk k * bracket (Rk k • ζ) ^ (-6 : ℝ) ≤ C * bk k * (4096 * bracket ζ ^ (-6 : ℝ)) := by
          gcongr
      _ ≤ C * K * bk k * bracket ζ ^ (-6 : ℝ) := by
          have : 0 ≤ C * bk k * bracket ζ ^ (-6 : ℝ) := by positivity
          nlinarith
  · -- lines
    have hR := Rk_pos k
    have hb := bk_pos k
    simp_rw [ENNReal.ofReal_mul (show 0 ≤ C * bk k by positivity)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal (C * bk k) *
          ∫⁻ r : ℝ, ENNReal.ofReal (bracket (Rk k • (a + r • u)) ^ (-6 : ℝ))
        ≤ ENNReal.ofReal (C * bk k) * ENNReal.ofReal (Real.pi / Rk k) :=
          mul_le_mul' le_rfl (integral_line_le hR a u hu)
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have : Real.pi ≤ K := by nlinarith [Real.pi_pos, Real.sqrt_nonneg I₆]
          rw [ck, mul_div_assoc', mul_div_assoc']
          refine div_le_div_of_nonneg_right ?_ hR.le
          nlinarith [mul_nonneg hC hb.le, Real.pi_pos]
  · -- L¹
    have hR := Rk_pos k
    have hb := bk_pos k
    have hint : Integrable (fun ζ : Vel => C * bk k * bracket (Rk k • ζ) ^ (-6 : ℝ)) :=
      ((bracket_integrable.comp_smul hR.ne').const_mul (C * bk k))
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ζ => by
      have := bracket_rpow_neg_six_pos (Rk k • ζ); positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_const_mul, integral_bracket_smul hR]
    have hn := nk_pos k
    have h1 := nk_le_Rk_sq k
    -- `b R^{-3} I₆ ≤ 4 I₆ b/(R n)`
    have key : (Rk k ^ 3)⁻¹ ≤ 4 * (Rk k * nk k)⁻¹ := by
      rw [show 4 * (Rk k * nk k)⁻¹ = (Rk k * nk k / 4)⁻¹ by field_simp]
      refine inv_anti₀ (by positivity) ?_
      nlinarith
    have hK4 : 4 * I₆ ≤ K := by nlinarith [Real.pi_pos, Real.sqrt_nonneg I₆]
    rw [dk, ck, div_div]
    calc C * bk k * ((Rk k ^ 3)⁻¹ * I₆) ≤ C * bk k * (4 * (Rk k * nk k)⁻¹ * I₆) := by gcongr
      _ = C * (4 * I₆) * (bk k / (Rk k * nk k)) := by ring
      _ ≤ C * K * (bk k / (Rk k * nk k)) := by gcongr
  · -- L²
    have hR := Rk_pos k
    have hb := bk_pos k
    have hint : Integrable (fun ζ : Vel => (C * bk k) ^ 2 * bracket (Rk k • ζ) ^ (-6 : ℝ)) :=
      ((bracket_integrable.comp_smul hR.ne').const_mul _)
    calc ∫⁻ ζ, ENNReal.ofReal (C * bk k * bracket (Rk k • ζ) ^ (-6 : ℝ)) ^ 2
        ≤ ∫⁻ ζ, ENNReal.ofReal ((C * bk k) ^ 2 * bracket (Rk k • ζ) ^ (-6 : ℝ)) := by
          refine lintegral_mono fun ζ => ?_
          rw [← ENNReal.ofReal_pow (by have := bracket_rpow_neg_six_pos (Rk k • ζ); positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := bracket_rpow_neg_six_pos (Rk k • ζ)
          have h2 := bracket_rpow_neg_six_le_one (Rk k • ζ)
          rw [mul_pow]
          gcongr
          nlinarith
      _ = ENNReal.ofReal ((C * bk k) ^ 2 * ((Rk k ^ 3)⁻¹ * I₆)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ζ => by
            have := bracket_rpow_neg_six_pos (Rk k • ζ); positivity), integral_const_mul,
            integral_bracket_smul hR]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_pow (by have := ek_pos k; positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have he : ek k ^ 2 = bk k ^ 2 * (Rk k ^ 3)⁻¹ := by
            have hR3 : (Rk k ^ (3 / 2 : ℝ)) ^ 2 = Rk k ^ 3 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]; norm_num
            rw [ek, div_pow, hR3, div_eq_mul_inv]
          have hsq : I₆ ≤ K ^ 2 := by
            have h1 : Real.sqrt I₆ ≤ K := by nlinarith [Real.pi_pos]
            calc I₆ = Real.sqrt I₆ ^ 2 := (Real.sq_sqrt hI).symm
              _ ≤ K ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
          rw [mul_pow (C * K), he]
          have : 0 ≤ C ^ 2 * bk k ^ 2 * (Rk k ^ 3)⁻¹ := by positivity
          calc (C * bk k) ^ 2 * ((Rk k ^ 3)⁻¹ * I₆) = C ^ 2 * bk k ^ 2 * (Rk k ^ 3)⁻¹ * I₆ := by ring
            _ ≤ C ^ 2 * bk k ^ 2 * (Rk k ^ 3)⁻¹ * K ^ 2 := by gcongr
            _ = (C * K) ^ 2 * (bk k ^ 2 * (Rk k ^ 3)⁻¹) := by ring
  · -- domination
    change ‖psi (free 1) k t ζ‖ₑ ≤ _
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hdec k t ht ζ)

end BoltzmannBlowup.Torus
