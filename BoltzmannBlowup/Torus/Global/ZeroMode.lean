module

public import BoltzmannBlowup.Torus.Global.Bobylev
public import BoltzmannBlowup.Collision.RadialSphere

/-!
# The zero mode of Bobylev's formula

Pointwise bounds for the right side of `eq:bob` (4.1) at `k = 0` without the
damping term, used in §5.2 (`sec:global`). The terms `p ≠ 0` are bounded by
Peetre's inequality and `∑ b_p² < ∞` (`bobylev_zero_rest`). The term `p = 0`
of the gain is bounded with Archimedes' theorem on the measure of polar caps
(`bobylev_zero_gain`). The file also proves the linear dependence of the mass
on the amplitude (`bobylev_mass_eq`, `bobylev_mass_one_pos`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-! ### The mass -/

private theorem bobylev_volume_cell : volume cell = 1 := by
  have hc : cell = (WithLp.ofLp : Vel → (Fin 3 → ℝ)) ⁻¹' (Set.pi univ fun _ => Ico (0 : ℝ) 1) := by
    ext x; simp [cell]
  rw [hc, (PiLp.volume_preserving_ofLp (ι := Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp

/-- The mass is linear in the amplitude. -/
theorem bobylev_mass_eq (d : ℝ) : aprioriMass d = d * aprioriMass 1 := by
  unfold aprioriMass
  rw [← integral_const_mul]
  congr 1
  funext z
  unfold datum
  rw [← tsum_mul_left]
  congr 1
  funext k
  ring

/-- The mass of the unit datum is positive. -/
theorem bobylev_mass_one_pos : 0 < aprioriMass 1 := by
  unfold aprioriMass
  have hpos : ∀ z : Vel × Vel, 0 < datum 1 z.1 z.2 := fun z => datum_pos one_pos _ _
  rw [integral_pos_iff_support_of_nonneg (fun z => (hpos z).le) (datum_integrable zero_le_one)]
  have : Function.support (fun z : Vel × Vel => datum 1 z.1 z.2) = univ :=
    Set.eq_univ_of_forall fun z => Function.mem_support.mpr (hpos z).ne'
  rw [this, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, bobylev_volume_cell,
    one_mul]
  exact Measure.measure_univ_pos.mpr (NeZero.ne _)

/-! ### Peetre's inequality -/

private theorem bobylev_bracket_le_two {x y : Vel} (h : ‖x‖ ≤ 2 * ‖y‖) : bracket x ≤ 2 * bracket y := by
  unfold bracket
  rw [show (2 : ℝ) = Real.sqrt 4 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num)]
  refine Real.sqrt_le_sqrt ?_
  have := norm_nonneg x
  nlinarith

/-- `⟨a⟩^{-6} ⟨b⟩^{-6} ≤ 2⁶ ⟨a+b⟩^{-6}`. -/
theorem bobylev_peetre (a b : Vel) :
    (bracket a ^ 6)⁻¹ * (bracket b ^ 6)⁻¹ ≤ 2 ^ 6 * (bracket (a + b) ^ 6)⁻¹ := by
  have ha := bracket_pos a
  have hb := bracket_pos b
  have hab := bracket_pos (a + b)
  have h1a : 1 ≤ bracket a ^ 6 := one_le_pow₀ (one_le_bracket a)
  have h1b : 1 ≤ bracket b ^ 6 := one_le_pow₀ (one_le_bracket b)
  have key : ∀ x y : Vel, ‖x + y‖ ≤ 2 * ‖x‖ →
      (bracket x ^ 6)⁻¹ ≤ 2 ^ 6 * (bracket (x + y) ^ 6)⁻¹ := fun x y h => by
    have h2 := bobylev_bracket_le_two h
    have hx := bracket_pos x
    have hxy := bracket_pos (x + y)
    rw [← div_eq_mul_inv, inv_le_comm₀ (by positivity) (by positivity), inv_div]
    rw [div_le_iff₀ (by positivity)]
    calc bracket (x + y) ^ 6 ≤ (2 * bracket x) ^ 6 := by gcongr
      _ = bracket x ^ 6 * 2 ^ 6 := by ring
  rcases le_total (‖a + b‖) (2 * ‖a‖) with h | h
  · calc (bracket a ^ 6)⁻¹ * (bracket b ^ 6)⁻¹ ≤ (bracket a ^ 6)⁻¹ * 1 := by
          gcongr; exact inv_le_one_of_one_le₀ h1b
      _ ≤ _ := by rw [mul_one]; exact key a b h
  · have h' : ‖b + a‖ ≤ 2 * ‖b‖ := by
      rw [add_comm]; have := norm_add_le a b; linarith
    calc (bracket a ^ 6)⁻¹ * (bracket b ^ 6)⁻¹ ≤ 1 * (bracket b ^ 6)⁻¹ := by
          gcongr; exact inv_le_one_of_one_le₀ h1a
      _ ≤ _ := by rw [one_mul, add_comm]; exact key b a h'

/-! ### The terms `p ≠ 0` -/

private theorem bobylev_bk_neg (p : Lattice) : bk (-p) = bk p := by
  simp only [bk, nk, Lk, lat_neg, bracket, norm_neg]

/-- The terms `p ≠ 0` of (4.1) at `k = 0` are `O(⟨η⟩^{-6})`. -/
theorem bobylev_zero_rest {F : Lattice → Vel → ℂ} {u X : ℝ}
    (hF : ∀ p, p ≠ 0 → ∀ ξ, bracket (ξ - τ u • Kf p) ^ 6 * ‖F p ξ‖ ≤ X * bk p) (η : Vel) :
    ∑' p, (if p = 0 then 0 else
      (‖∫ σ, F p (postV η 0 σ.val) * F (0 - p) (postW η 0 σ.val) ∂scattering‖ₑ +
        ‖F p η * F (0 - p) 0‖ₑ)) ≤
      ENNReal.ofReal (2 ^ 7 * X ^ 2 * (∑' p, bk p ^ 2) * (bracket η ^ 6)⁻¹) := by
  have hS := lattice_sums_sobolev.2
  set w := (bracket η ^ 6)⁻¹ with hw
  have hw0 : 0 ≤ w := by have := bracket_pos η; positivity
  have hF' : ∀ p, p ≠ 0 → ∀ ξ, ‖F p ξ‖ ≤ X * bk p * (bracket (ξ - τ u • Kf p) ^ 6)⁻¹ :=
    fun p hp ξ => by
      have := hF p hp ξ
      have hb : 0 < bracket (ξ - τ u • Kf p) ^ 6 := pow_pos (bracket_pos _) 6
      calc ‖F p ξ‖ = (bracket (ξ - τ u • Kf p) ^ 6)⁻¹ *
            (bracket (ξ - τ u • Kf p) ^ 6 * ‖F p ξ‖) := (inv_mul_cancel_left₀ hb.ne' _).symm
        _ ≤ (bracket (ξ - τ u • Kf p) ^ 6)⁻¹ * (X * bk p) := by gcongr
        _ = _ := by ring
  -- a product of two inputs whose shifted frequencies add up to `η`
  have hprod : ∀ p, p ≠ 0 → ∀ ξ₁ ξ₂, ξ₁ + ξ₂ = η →
      ‖F p ξ₁‖ * ‖F (0 - p) ξ₂‖ ≤ 2 ^ 6 * X ^ 2 * bk p ^ 2 * w := fun p hp ξ₁ ξ₂ hs => by
    have hp' : 0 - p ≠ 0 := by rwa [zero_sub, neg_ne_zero]
    have h1 := hF' p hp ξ₁
    have h2 := hF' (0 - p) hp' ξ₂
    have hK : Kf (0 - p) = -Kf p := by rw [zero_sub, Kf, lat_neg, smul_neg]; rfl
    rw [zero_sub, bobylev_bk_neg, ← zero_sub, hK, smul_neg, sub_neg_eq_add] at h2
    have hpe := bobylev_peetre (ξ₁ - τ u • Kf p) (ξ₂ + τ u • Kf p)
    rw [show ξ₁ - τ u • Kf p + (ξ₂ + τ u • Kf p) = η by rw [← hs]; abel] at hpe
    have hn1 := norm_nonneg (F p ξ₁)
    have hn2 := norm_nonneg (F (0 - p) ξ₂)
    have hbk := bk_pos p
    have hi1 : 0 ≤ (bracket (ξ₁ - τ u • Kf p) ^ 6)⁻¹ := by
      have := bracket_pos (ξ₁ - τ u • Kf p); positivity
    have hi2 : 0 ≤ (bracket (ξ₂ + τ u • Kf p) ^ 6)⁻¹ := by
      have := bracket_pos (ξ₂ + τ u • Kf p); positivity
    calc ‖F p ξ₁‖ * ‖F (0 - p) ξ₂‖
        ≤ (X * bk p * (bracket (ξ₁ - τ u • Kf p) ^ 6)⁻¹) *
          (X * bk p * (bracket (ξ₂ + τ u • Kf p) ^ 6)⁻¹) :=
          mul_le_mul h1 h2 hn2 (hn1.trans h1)
      _ = X ^ 2 * bk p ^ 2 * ((bracket (ξ₁ - τ u • Kf p) ^ 6)⁻¹ *
          (bracket (ξ₂ + τ u • Kf p) ^ 6)⁻¹) := by ring
      _ ≤ X ^ 2 * bk p ^ 2 * (2 ^ 6 * w) := by gcongr
      _ = _ := by ring
  have hterm : ∀ p, (if p = 0 then 0 else
      (‖∫ σ, F p (postV η 0 σ.val) * F (0 - p) (postW η 0 σ.val) ∂scattering‖ₑ +
        ‖F p η * F (0 - p) 0‖ₑ)) ≤ ENNReal.ofReal (2 ^ 7 * X ^ 2 * w * bk p ^ 2) := fun p => by
    split_ifs with hp
    · simp
    have hg : ‖∫ σ, F p (postV η 0 σ.val) * F (0 - p) (postW η 0 σ.val) ∂scattering‖ₑ ≤
        ENNReal.ofReal (2 ^ 6 * X ^ 2 * bk p ^ 2 * w) := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      calc _ ≤ ∫⁻ _ : Metric.sphere (0 : Vel) 1, ENNReal.ofReal (2 ^ 6 * X ^ 2 * bk p ^ 2 * w)
            ∂scattering := by
            refine lintegral_mono fun σ => ?_
            rw [← ofReal_norm, norm_mul]
            refine ENNReal.ofReal_le_ofReal (hprod p hp _ _ ?_)
            rw [collision_momentum, add_zero]
        _ = _ := by rw [lintegral_const, measure_univ, mul_one]
    have hl : ‖F p η * F (0 - p) 0‖ₑ ≤ ENNReal.ofReal (2 ^ 6 * X ^ 2 * bk p ^ 2 * w) := by
      rw [← ofReal_norm, norm_mul]
      exact ENNReal.ofReal_le_ofReal (hprod p hp _ _ (add_zero η))
    refine (add_le_add hg hl).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  refine (tsum_le_tsum hterm).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun p => by positivity) (hS.mul_left _), tsum_mul_left]
  congr 1
  ring

/-! ### The term `p = 0` of the gain -/

private theorem bobylev_postV_sq (η : Vel) {σ : Vel} (hσ : ‖σ‖ = 1) :
    ‖postV η 0 σ‖ ^ 2 = (‖η‖ ^ 2 + ‖η‖ * ⟪η, σ⟫) / 2 := by
  unfold postV
  rw [add_zero, sub_zero, norm_smul, mul_pow, norm_add_sq_real, real_inner_smul_right,
    norm_smul, hσ, Real.norm_of_nonneg (norm_nonneg η)]
  norm_num
  ring

private theorem bobylev_postW_sq (η : Vel) {σ : Vel} (hσ : ‖σ‖ = 1) :
    ‖postW η 0 σ‖ ^ 2 = (‖η‖ ^ 2 - ‖η‖ * ⟪η, σ⟫) / 2 := by
  unfold postW
  rw [add_zero, sub_zero, norm_smul, mul_pow, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, hσ, Real.norm_of_nonneg (norm_nonneg η)]
  norm_num
  ring

/-- `⟨η⟩^b ≤ 2^{b/2} ⟨ξ⟩^b` when `|ξ|² ≥ |η|²/2`. -/
private theorem bobylev_bracket_rpow_le {η ξ : Vel} {b : ℝ} (hb : 0 ≤ b) (h : ‖η‖ ^ 2 ≤ 2 * ‖ξ‖ ^ 2) :
    bracket η ^ b ≤ 2 ^ (b / 2) * bracket ξ ^ b := by
  have h1 : bracket η ≤ Real.sqrt 2 * bracket ξ := by
    unfold bracket
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  calc bracket η ^ b ≤ (Real.sqrt 2 * bracket ξ) ^ b :=
        Real.rpow_le_rpow (bracket_pos η).le h1 hb
    _ = 2 ^ (b / 2) * bracket ξ ^ b := by
        rw [Real.mul_rpow (by positivity) (bracket_pos ξ).le, Real.sqrt_eq_rpow,
          ← Real.rpow_mul (by norm_num)]
        ring_nf

/-- Archimedes: the normalised measure of `{σ : 1 - |e·σ| < δ}` is at most `δ`. -/
private theorem bobylev_cap {e : Vel} (he : ‖e‖ = 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    scattering {σ | 1 - |⟪e, σ.val⟫| < δ} ≤ ENNReal.ofReal δ := by
  set S : Set ℝ := {x | 1 - |x| < δ}
  have hSm : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  have h1 : scattering {σ | 1 - |⟪e, σ.val⟫| < δ} =
      ∫⁻ σ, S.indicator (fun _ => (1 : ℝ≥0∞)) ⟪e, σ.val⟫ ∂scattering := by
    rw [← lintegral_indicator_one]
    · rfl
    · exact hSm.preimage (by fun_prop)
  rw [h1, lintegral_scattering_inner he (measurable_const.indicator hSm)]
  have h2 : ∫⁻ t in Ioo (-1 : ℝ) 1, S.indicator (fun _ => (1 : ℝ≥0∞)) t ≤
      volume (Ioo (1 - δ) 1 ∪ Ioo (-1) (δ - 1)) := by
    rw [lintegral_indicator hSm, setLIntegral_const, one_mul, Measure.restrict_apply hSm]
    refine measure_mono fun x hx => ?_
    simp only [S, mem_inter_iff, Set.mem_ofPred_eq, mem_Ioo] at hx
    rcases le_total 0 x with h | h
    · left; rw [abs_of_nonneg h] at hx; exact ⟨by linarith [hx.1], hx.2.2⟩
    · right; rw [abs_of_nonpos h] at hx; exact ⟨hx.2.1, by linarith [hx.1]⟩
  have h3 : volume (Ioo (1 - δ) 1 ∪ Ioo (-1) (δ - 1)) ≤ ENNReal.ofReal (2 * δ) := by
    refine (measure_union_le _ _).trans ?_
    rw [Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc ENNReal.ofReal (1 / 2) * ∫⁻ t in Ioo (-1 : ℝ) 1, S.indicator (fun _ => (1 : ℝ≥0∞)) t
      ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 * δ) := by gcongr; exact h2.trans h3
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring

/-- The term `p = 0` of the gain at `k = 0`: the larger of `|η^±|` is at least
`|η|/√2` and carries the bound `A'`; the smaller one is bounded by `θ m` if it is
at least `ρ`, by `m` otherwise, which happens on a fraction at most `2ρ²/|η|²`
of the sphere. -/
theorem bobylev_zero_gain {F : Vel → ℂ} {η : Vel} {m θ ρ A' b : ℝ} (hη : η ≠ 0) (hρ : 0 < ρ)
    (hθ : 0 ≤ θ) (hb : 0 ≤ b) (hm : ∀ ξ, ‖F ξ‖ ≤ m) (hθb : ∀ ξ, ρ ≤ ‖ξ‖ → ‖F ξ‖ ≤ θ * m)
    (hA : ∀ ξ, bracket ξ ^ b * ‖F ξ‖ ≤ A') :
    ‖∫ σ, F (postV η 0 σ.val) * F (postW η 0 σ.val) ∂scattering‖ₑ ≤
      ENNReal.ofReal (2 ^ (b / 2) * A' * (bracket η ^ b)⁻¹ * m * (θ + 2 * ρ ^ 2 / ‖η‖ ^ 2)) := by
  have hn : 0 < ‖η‖ := norm_pos_iff.mpr hη
  set e : Vel := ‖η‖⁻¹ • η with he
  have he1 : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  set δ : ℝ := 2 * ρ ^ 2 / ‖η‖ ^ 2 with hδ
  have hδ0 : 0 ≤ δ := by positivity
  set S := {σ : Metric.sphere (0 : Vel) 1 | 1 - |⟪e, σ.val⟫| < δ} with hS
  have hSm : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0)
  have hA0 : 0 ≤ A' := le_trans (by have := bracket_pos (0 : Vel); positivity) (hA 0)
  set K : ℝ := 2 ^ (b / 2) * A' * (bracket η ^ b)⁻¹ with hK
  have hK0 : 0 ≤ K := by have := bracket_pos η; positivity
  -- the larger argument
  have hbig : ∀ ξ : Vel, ‖η‖ ^ 2 ≤ 2 * ‖ξ‖ ^ 2 → ‖F ξ‖ ≤ K := fun ξ h => by
    have h1 := bobylev_bracket_rpow_le hb h
    have hξ : 0 < bracket ξ ^ b := Real.rpow_pos_of_pos (bracket_pos ξ) b
    have hη' : 0 < bracket η ^ b := Real.rpow_pos_of_pos (bracket_pos η) b
    have h2 : ‖F ξ‖ ≤ A' / bracket ξ ^ b := by
      rw [le_div_iff₀ hξ, mul_comm]; exact hA ξ
    refine h2.trans ?_
    rw [div_le_iff₀ hξ]
    calc A' = A' * ((bracket η ^ b)⁻¹ * bracket η ^ b) := by
          rw [inv_mul_cancel₀ hη'.ne', mul_one]
      _ ≤ A' * ((bracket η ^ b)⁻¹ * (2 ^ (b / 2) * bracket ξ ^ b)) := by gcongr
      _ = K * bracket ξ ^ b := by rw [hK]; ring
  -- the smaller argument
  have hsmall : ∀ (σ : Metric.sphere (0 : Vel) 1) (ξ : Vel), (‖ξ‖ < ρ → σ ∈ S) →
      ‖F ξ‖ ≤ m * (θ + S.indicator 1 σ) := fun σ ξ h => by
    by_cases hξ : ρ ≤ ‖ξ‖
    · refine (hθb ξ hξ).trans ?_
      have : 0 ≤ S.indicator (1 : Metric.sphere (0 : Vel) 1 → ℝ) σ :=
        indicator_nonneg (fun _ _ => zero_le_one) σ
      nlinarith
    · have hσ := h (lt_of_not_ge hξ)
      rw [indicator_of_mem hσ, Pi.one_apply]
      refine (hm ξ).trans ?_
      nlinarith
  -- pointwise
  have hpt : ∀ σ : Metric.sphere (0 : Vel) 1, ‖F (postV η 0 σ.val) * F (postW η 0 σ.val)‖ ≤
      K * (m * (θ + S.indicator 1 σ)) := fun σ => by
    have hσ1 : ‖σ.val‖ = 1 := by simp
    have hc : ⟪η, σ.val⟫ = ‖η‖ * ⟪e, σ.val⟫ := by
      rw [he, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
    have hc1 : |⟪e, σ.val⟫| ≤ 1 := by
      have := abs_real_inner_le_norm e σ.val
      rwa [he1, hσ1, one_mul] at this
    have hV := bobylev_postV_sq η hσ1
    have hW := bobylev_postW_sq η hσ1
    rw [hc] at hV hW
    have hn2 : 0 < ‖η‖ ^ 2 := by positivity
    rw [norm_mul]
    rcases le_total 0 ⟪e, σ.val⟫ with h | h
    · have hb1 : ‖η‖ ^ 2 ≤ 2 * ‖postV η 0 σ.val‖ ^ 2 := by rw [hV]; nlinarith
      have hs : ‖postW η 0 σ.val‖ < ρ → σ ∈ S := fun hlt => by
        show 1 - |⟪e, σ.val⟫| < δ
        rw [abs_of_nonneg h, hδ, lt_div_iff₀ hn2]
        have : ‖postW η 0 σ.val‖ ^ 2 < ρ ^ 2 := by
          have := norm_nonneg (postW η 0 σ.val); nlinarith
        rw [hW] at this; nlinarith
      exact mul_le_mul (hbig _ hb1) (hsmall σ _ hs) (norm_nonneg _) hK0
    · have hb1 : ‖η‖ ^ 2 ≤ 2 * ‖postW η 0 σ.val‖ ^ 2 := by rw [hW]; nlinarith
      have hs : ‖postV η 0 σ.val‖ < ρ → σ ∈ S := fun hlt => by
        show 1 - |⟪e, σ.val⟫| < δ
        rw [abs_of_nonpos h, hδ, lt_div_iff₀ hn2]
        have : ‖postV η 0 σ.val‖ ^ 2 < ρ ^ 2 := by
          have := norm_nonneg (postV η 0 σ.val); nlinarith
        rw [hV] at this; nlinarith
      rw [mul_comm]
      exact mul_le_mul (hbig _ hb1) (hsmall σ _ hs) (norm_nonneg _) hK0
  -- integrate
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have hKm : 0 ≤ K * m := mul_nonneg hK0 hm0
  calc ∫⁻ σ, ‖F (postV η 0 σ.val) * F (postW η 0 σ.val)‖ₑ ∂scattering
      ≤ ∫⁻ σ, (ENNReal.ofReal (K * m * θ) +
          ENNReal.ofReal (K * m) * S.indicator 1 σ) ∂scattering := by
        refine lintegral_mono fun σ => ?_
        rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal (hpt σ)).trans (le_of_eq ?_)
        by_cases hσ : σ ∈ S
        · rw [indicator_of_mem hσ, indicator_of_mem hσ, Pi.one_apply, Pi.one_apply, mul_one,
            ← ENNReal.ofReal_add (by positivity) hKm]
          congr 1; ring
        · rw [indicator_of_notMem hσ, indicator_of_notMem hσ, mul_zero, add_zero, add_zero]
          congr 1; ring
    _ = ENNReal.ofReal (K * m * θ) + ENNReal.ofReal (K * m) * scattering S := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ (measurable_one.indicator hSm), lintegral_indicator_one hSm]
    _ ≤ ENNReal.ofReal (K * m * θ) + ENNReal.ofReal (K * m) * ENNReal.ofReal δ := by
        gcongr; exact bobylev_cap he1 hδ0
    _ = _ := by
        rw [← ENNReal.ofReal_mul hKm, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; rw [hK, hδ]; ring

/-- `|φ_k(ξ)| ≤ m` for positive solutions. -/
theorem bobylev_slice_le_mass {d t : ℝ} {G : Gas} (h : Conserved d G t) (hpos : ∀ x v, 0 < G t x v)
    (k : Lattice) (ξ : Vel) : ‖fourierSlice (G t) k ξ‖ ≤ aprioriMass d := by
  have h1 := h.1.2
  simp only [one_mul] at h1
  unfold fourierSlice aprioriMass
  rw [← h1]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; funext z
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpos _ _).le]
  have : ‖Complex.exp (-(((2 * Real.pi * ⟪lat k, z.1⟫ + ⟪ξ, z.2⟫ : ℝ) : ℂ)) * Complex.I)‖ = 1 := by
    rw [← Complex.ofReal_neg]; exact Complex.norm_exp_ofReal_mul_I _
  rw [this, one_mul]

/-- The damping kernel has mass at most `1/m`. -/
theorem bobylev_exp_lintegral {m r t : ℝ} (hm : 0 < m) (hrt : r ≤ t) :
    ∫⁻ u in Icc r t, ENNReal.ofReal (Real.exp (-(m * (t - u)))) ≤ ENNReal.ofReal (1 / m) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((by fun_prop : Continuous fun u => Real.exp (-(m * (t - u)))).continuousOn.integrableOn_Icc)
    (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := bobylev_exp_integral m hrt
  rw [integral_const_mul] at h
  rw [le_div_iff₀ hm, mul_comm, h]
  linarith [Real.exp_pos (-(m * (t - r)))]

end BoltzmannBlowup.Torus
