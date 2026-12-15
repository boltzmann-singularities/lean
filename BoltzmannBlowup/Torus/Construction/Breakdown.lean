module

public import BoltzmannBlowup.Torus.Construction.DensitySingularity

/-!
# The collision term at the origin tends to minus infinity

The second limit of `eq:sing` (1.3), proved in §3.4. By the sandwich
`eq:sandwich` (2.8) the solution is bounded by a multiple of `V⁻³`, so the
gain at zero velocity stays `O(ε²)` by the one-dimensional integral of §3.4.
The loss `f(t,0,0) ρ_f(t,0)` diverges. Along the stationary characteristic
through the origin the right side of `eq:boltz` (1.1) therefore tends to
`-∞` as `t ↑ 1`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- The bracket is at least one. -/
private theorem one_le_bracket' (v : Vel) : 1 ≤ bracket v :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

/-- The weight is bounded by a multiple of `V⁻³`. -/
theorem W_le_cubic : ∃ C : ℝ, 0 < C ∧ ∀ t x v, W t x v ≤ C * bracket v ^ (-3 : ℝ) := by
  obtain ⟨C, hC, hH⟩ := H_le
  refine ⟨C + 1, by linarith, fun t x v => ?_⟩
  have hb := bracket_pos v
  have hB : B v ≤ bracket v ^ (-3 : ℝ) := by
    rw [Real.rpow_neg hb.le, Real.rpow_ofNat, ← one_div]
    exact profile_le_cubic κ v
  have hP : P v ≤ bracket v ^ (-3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_bracket' v) (by norm_num [δ])
  have hH' := hH t x v
  unfold W
  nlinarith

/-- The gain at the origin is bounded for inputs dominated by `M V⁻³`, with an
explicit constant given by a bound on the cubic gain integral. -/
private theorem gain_origin_le_of {f : Gas} {t M C : ℝ} (hC : 0 < C)
    (hbound : ∫⁻ p, ENNReal.ofReal (bracket (postV 0 p.1 p.2.val) ^ (-3 : ℝ) *
      bracket (postW 0 p.1 p.2.val) ^ (-3 : ℝ)) ∂collisionMeasure ≤ ENNReal.ofReal C)
    (hf : ∀ w, 0 ≤ f t 0 w ∧ f t 0 w ≤ M * bracket w ^ (-3 : ℝ)) :
    gain κ f f t 0 0 ≤ C * M ^ 2 := by
  unfold gain
  set F := gainTerm κ (f t 0) (f t 0) 0
  have hF : ∀ z, F z = f t 0 (postV 0 z.1 z.2.val) * f t 0 (postW 0 z.1 z.2.val) :=
    fun z => gainTerm_kappa _ _ _ z
  by_cases hint : Integrable F collisionMeasure
  · have hnn : ∀ z, 0 ≤ F z := fun z => by rw [hF]; exact mul_nonneg (hf _).1 (hf _).1
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hint.1]
    have hle : ∫⁻ z, ENNReal.ofReal (F z) ∂collisionMeasure ≤
        ENNReal.ofReal (M ^ 2) * ENNReal.ofReal C := by
      calc _ ≤ ∫⁻ z, ENNReal.ofReal (M ^ 2) * ENNReal.ofReal
            (bracket (postV 0 z.1 z.2.val) ^ (-3 : ℝ) *
              bracket (postW 0 z.1 z.2.val) ^ (-3 : ℝ)) ∂collisionMeasure := by
            refine lintegral_mono fun z => ?_
            rw [← ENNReal.ofReal_mul (sq_nonneg M), hF]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 := hf (postV 0 z.1 z.2.val)
            have h2 := hf (postW 0 z.1 z.2.val)
            calc _ ≤ (M * bracket (postV 0 z.1 z.2.val) ^ (-3 : ℝ)) *
                  (M * bracket (postW 0 z.1 z.2.val) ^ (-3 : ℝ)) :=
                  mul_le_mul h1.2 h2.2 h2.1 (h1.1.trans h1.2)
              _ = _ := by ring
        _ = ENNReal.ofReal (M ^ 2) * ∫⁻ z, ENNReal.ofReal
            (bracket (postV 0 z.1 z.2.val) ^ (-3 : ℝ) *
              bracket (postW 0 z.1 z.2.val) ^ (-3 : ℝ)) ∂collisionMeasure :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ _ := by gcongr
    rw [← ENNReal.ofReal_mul (sq_nonneg M)] at hle
    calc _ ≤ (ENNReal.ofReal (M ^ 2 * C)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = C * M ^ 2 := by rw [ENNReal.toReal_ofReal (by positivity)]; ring
  · rw [integral_undef hint]
    positivity

/-- The gain at the origin is bounded for inputs dominated by `M V⁻³`. -/
theorem gain_origin_le {f : Gas} {t M : ℝ} (_hM : 0 ≤ M)
    (hf : ∀ w, 0 ≤ f t 0 w ∧ f t 0 w ≤ M * bracket w ^ (-3 : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ gain κ f f t 0 0 ≤ C * M ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := origin_gain_bound
  exact ⟨C, hC.le, gain_origin_le_of hC hbound hf⟩

/-- The right side of (1.1) at the origin tends to `-∞` for every solution
of the construction of §2. -/
theorem collisionRhs_origin_atBot {f : Gas} {d C : ℝ} (hd : 0 < d) (_hC : 0 ≤ C)
    (hb : BorelGas f)
    (hbd : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
        0 ≤ f t x v ∧ f t x v ≤ 2 * d * W t x v ∧
        Real.exp (-(C * d)) * free d t x v ≤ f t x v) :
    Tendsto (fun t => collisionRhs κ f t 0 0) (𝓝[<] 1) atBot := by
  obtain ⟨CW, hCW, hW⟩ := W_le_cubic
  obtain ⟨Cρ, hCρ, hρW⟩ := density_estimate
  set c := Real.exp (-(C * d)) with hc_def
  have hc : 0 < c := Real.exp_pos _
  have hIcc : ∀ t ∈ Ico (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 2 := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  -- the gain is bounded
  set M := 2 * d * CW
  have hM : 0 ≤ M := by positivity
  have hdom : ∀ t ∈ Ico (0 : ℝ) 1, ∀ w, 0 ≤ f t 0 w ∧ f t 0 w ≤ M * bracket w ^ (-3 : ℝ) :=
    fun t ht w => by
      obtain ⟨h0, h1, -⟩ := hbd t (hIcc t ht) 0 w
      refine ⟨h0, h1.trans ?_⟩
      calc 2 * d * W t 0 w ≤ 2 * d * (CW * bracket w ^ (-3 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hW t 0 w) (by positivity)
        _ = _ := by ring
  obtain ⟨Cg, hCg, hg⟩ := origin_gain_bound
  have hgain : ∀ t ∈ Ico (0 : ℝ) 1, gain κ f f t 0 0 ≤ Cg * M ^ 2 := fun t ht =>
    gain_origin_le_of hCg hg (hdom t ht)
  -- the density diverges
  have hlow : ∀ t ∈ Ico (0 : ℝ) 1, ∀ w, c * free d t 0 w ≤ f t 0 w := fun t ht w =>
    (hbd t (hIcc t ht) 0 w).2.2
  have hmeas : ∀ t, Measurable (f t 0) := fun t =>
    hb.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hint : ∀ t ∈ Ico (0 : ℝ) 1, Integrable (f t 0) := fun t ht => by
    have ht1 : t ≠ 1 := ht.2.ne
    refine ⟨(hmeas t).aestronglyMeasurable, ?_⟩
    change ∫⁻ w, ‖f t 0 w‖ₑ < ⊤
    calc ∫⁻ w, ‖f t 0 w‖ₑ ≤ ∫⁻ w, ENNReal.ofReal (2 * d) * ENNReal.ofReal (W t 0 w) := by
          refine lintegral_mono fun w => ?_
          obtain ⟨h0, h1, -⟩ := hbd t (hIcc t ht) 0 w
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg h0, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal (2 * d) * ∫⁻ w, ENNReal.ofReal (W t 0 w) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (2 * d) * ENNReal.ofReal (Cρ * K t) := by
          gcongr
          exact hρW t (hIcc t ht) ht1 0
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hρ := density_tendsto_atTop hd hc hlow hint
  -- the value at the origin is bounded below
  set a := c * datum d 0 0
  have ha : 0 < a := mul_pos hc (datum_pos hd 0 0)
  have hf0 : ∀ t ∈ Ico (0 : ℝ) 1, a ≤ f t 0 0 := fun t ht => by
    have h := hlow t ht 0
    simpa [free, a] using h
  have hlim : Tendsto (fun t => Cg * M ^ 2 + -(a * ρ f t 0)) (𝓝[<] 1) atBot :=
    tendsto_atBot_add_const_left _ _
      (tendsto_neg_atTop_atBot.comp (hρ.const_mul_atTop ha))
  have hin : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ico (0 : ℝ) 1 := Ico_mem_nhdsLT zero_lt_one
  refine tendsto_atBot_mono' _ ?_ hlim
  filter_upwards [hin] with t ht
  have hρ0 : 0 ≤ ρ f t 0 := integral_nonneg fun w => (hdom t ht w).1
  have hloss : loss κ f t 0 0 = ρ f t 0 := loss_kappa f t 0 0
  unfold collisionRhs
  rw [hloss]
  have := hgain t ht
  have := hf0 t ht
  nlinarith

end BoltzmannBlowup.Torus
