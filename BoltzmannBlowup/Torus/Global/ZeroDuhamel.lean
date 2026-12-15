module

public import BoltzmannBlowup.Torus.Global.ZeroMode

/-!
# Duhamel's inequality for the zero mode

The estimate `apriori_zero_duhamel` of §5.2 (`sec:global`). Moving the loss
term `j = 0` of `eq:bob` (4.1) to the left gives the damping `e^{-εm(t-s)}`.
The terms `p ≠ 0` are bounded by `C N² ε² ⟨η⟩^{-6}`, and in the term `p = 0`
of the gain the smaller of the two arguments is bounded by the
characteristic function estimate except on a small fraction of the sphere.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- (§5.2, zero mode). Duhamel's formula for the zero mode of Bobylev's
equation (4.1), with the loss term `j = 0` moved to the left as the damping
`e^{-m_ε(t-s)}`, `m_ε = aprioriMass d`. The initial term is at most `M₀ ε b₀`; the
terms `p ≠ 0` of the gain and loss are bounded by `C N² ε² ⟨η⟩^{-6}` (the
shifted frequencies add up to `η`, `∑ b_p² < ∞`), and the time kernel has mass
at most `1/m_ε`. In the term `p = 0` of the gain put the larger of `|η^±|`
(at least `|η|/√2`) in the bound `A`, and bound the smaller one by `θ m_ε` if
it is at least `ρ`, by `m_ε` otherwise; the second case happens on a fraction
`|η·σ|/|η| > 1 - 2ρ²/|η|²` of the sphere, of normalised measure at most
`2ρ²/|η|²` (Archimedes). -/
theorem apriori_zero_duhamel (M₀ : ℝ) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ d : ℝ, 0 < d →
    ∀ f₂ : Vel → Vel → ℝ, StartData d M₀ f₂ → ∀ (T : ℝ) (G : Gas),
      SolBetween d 2 T (datumEntropy d) f₂ G → ∀ s ≤ T, ∀ N : ℝ, 0 ≤ N →
      (∀ t ∈ Icc 2 s, aprioriNz (N * d) (G t) t) →
      ∀ ρ θ : ℝ, 0 < ρ → 0 ≤ θ →
      (∀ t ∈ Icc 2 s, ∀ η : Vel, ρ ≤ ‖η‖ → ‖fourierSlice (G t) 0 η‖ ≤ θ * aprioriMass d) →
      ∀ b : ℝ, 0 < b → b ≤ 6 → ∀ A : ℝ,
      (∀ t ∈ Icc 2 s, ∀ η : Vel, bracket η ^ b * ‖fourierSlice (G t) 0 η‖ ≤ A * d) →
      ∀ t ∈ Icc 2 s, ∀ η : Vel, η ≠ 0 →
        bracket η ^ b * ‖fourierSlice (G t) 0 η‖ ≤
          (C₁ * (1 + N ^ 2) + (2 : ℝ) ^ (b / 2) * (θ + 2 * ρ ^ 2 / ‖η‖ ^ 2) * A) * d := by
  set S : ℝ := ∑' p, bk p ^ 2 with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg fun p => sq_nonneg _
  set c₀ := aprioriMass 1 with hc₀def
  have hc₀ : 0 < c₀ := bobylev_mass_one_pos
  have hbk0 := bk_pos 0
  refine ⟨max M₀ 0 * bk 0 + 2 ^ 7 * S / c₀,
    add_nonneg (mul_nonneg (le_max_right _ _) hbk0.le) (by positivity),
    fun d hd f₂ hf₂ T G hG s hsT N hN hnz ρ θ hρ hθ hθb b hb hb6 A hA t ht η hη => ?_⟩
  have h2s : 2 ≤ s := ht.1.trans ht.2
  set F := bobylevCoef G with hFdef
  set m := aprioriMass d with hmdef
  have hm : m = d * c₀ := bobylev_mass_eq d
  have hmpos : 0 < m := by rw [hm]; positivity
  have hK0 : ∀ u : ℝ, η + τ u • Kf 0 = η := fun u => by rw [bobylev_Kf_zero, smul_zero, add_zero]
  -- Bobylev's formula and Duhamel's formula with damping
  obtain ⟨hR, -⟩ := bobylev_bobylev hd le_rfl hG 0 η le_rfl h2s hsT
  have hψ : ∀ s' t', 2 ≤ s' → s' ≤ t' → t' ≤ s →
      F t' 0 (η + τ t' • Kf 0) - F s' 0 (η + τ s' • Kf 0) =
        ∫ u in Icc s' t', bobylevRhs F 0 u (η + τ u • Kf 0) := fun s' t' h1 h2 h3 =>
    (bobylev_bobylev hd le_rfl hG 0 η h1 h2 (h3.trans hsT)).2
  have hD := bobylev_duhamel_enorm (m := m) hR hψ ht.1 ht.2
  simp only [hK0] at hD
  -- notation for the bounds
  set w6 : ℝ := (bracket η ^ 6)⁻¹ with hw6
  set wb : ℝ := (bracket η ^ b)⁻¹ with hwb
  set δ : ℝ := 2 * ρ ^ 2 / ‖η‖ ^ 2 with hδ
  have hw60 : 0 ≤ w6 := by have := bracket_pos η; positivity
  have hbpos : 0 < bracket η ^ b := Real.rpow_pos_of_pos (bracket_pos η) b
  have hwb0 : 0 ≤ wb := (inv_pos.mpr hbpos).le
  have hδ0 : 0 ≤ δ := by positivity
  have hAd : 0 ≤ A * d := le_trans (by positivity) (hA t ht η)
  set Kg : ℝ := 2 ^ (b / 2) * (A * d) * wb * m * (θ + δ) with hKg
  set Rr : ℝ := 2 ^ 7 * (N * d) ^ 2 * S * w6 with hRr
  have hKg0 : 0 ≤ Kg := by positivity
  have hRr0 : 0 ≤ Rr := by positivity
  -- the source term at each time
  have hsrc : ∀ u ∈ Icc 2 t,
      ‖bobylevRhs F 0 u η + (m : ℂ) * F u 0 η‖ₑ ≤ ENNReal.ofReal Kg + ENNReal.ofReal Rr := by
    intro u hu
    have hu' : u ∈ Icc 2 s := ⟨hu.1, hu.2.trans ht.2⟩
    have huT : u ∈ Icc 2 T := ⟨hu.1, hu'.2.trans hsT⟩
    have hmass : ∀ ξ, ‖F u 0 ξ‖ ≤ m := fun ξ =>
      bobylev_slice_le_mass (hG.conserved u huT) (hG.pos u huT) 0 ξ
    have hnzu : ∀ p, p ≠ 0 → ∀ ξ, bracket (ξ - τ u • Kf p) ^ 6 * ‖F u p ξ‖ ≤ (N * d) * bk p :=
      fun p hp ξ => by
        have := hnz u hu' p hp ξ
        rwa [bobylev_smul_lat, ← bk_eq_bB] at this
    have hall : ∀ p ξ, ‖F u p ξ‖ ≤ (N * d + m / bk 0) * bk p := fun p ξ => by
      by_cases hp : p = 0
      · subst hp
        refine (hmass ξ).trans ?_
        have : m = m / bk 0 * bk 0 := by field_simp
        nlinarith [mul_nonneg (mul_nonneg hN hd.le) hbk0.le]
      · have h1 := hnzu p hp ξ
        have h2 : 1 ≤ bracket (ξ - τ u • Kf p) ^ 6 := one_le_pow₀ (one_le_bracket _)
        have h3 := norm_nonneg (F u p ξ)
        have h4 := bk_pos p
        have h5 : 0 ≤ m / bk 0 * bk p := by positivity
        nlinarith
    have hm0 : F u 0 0 = (m : ℂ) := bobylev_slice_zero (hG.conserved u huT)
    have heq : bobylevRhs F 0 u η + (m : ℂ) * F u 0 η = bobylevRhs F 0 u η + F u 0 η * F u 0 0 := by
      rw [hm0]; ring
    rw [heq]
    refine (bobylev_rhs_damped_le (bobylev_loss_summable hall)).trans ?_
    rw [tsum_eq_add_tsum_ite 0]
    refine add_le_add ?_ ?_
    · simp only [↓reduceIte, add_zero, sub_self]
      exact bobylev_zero_gain hη hρ hθ hb.le hmass (hθb u hu') (hA u hu')
    · refine le_trans (le_of_eq ?_) (bobylev_zero_rest hnzu η)
      refine tsum_congr fun p => ?_
      split_ifs <;> rfl
  -- the time integral
  have hint : ∫⁻ u in Icc 2 t, ENNReal.ofReal (Real.exp (-(m * (t - u)))) *
      ‖bobylevRhs F 0 u η + (m : ℂ) * F u 0 η‖ₑ ≤
      ENNReal.ofReal (1 / m) * (ENNReal.ofReal Kg + ENNReal.ofReal Rr) := by
    calc _ ≤ ∫⁻ u in Icc 2 t, ENNReal.ofReal (Real.exp (-(m * (t - u)))) *
            (ENNReal.ofReal Kg + ENNReal.ofReal Rr) :=
          setLIntegral_mono' measurableSet_Icc fun u hu => mul_le_mul' le_rfl (hsrc u hu)
      _ = (∫⁻ u in Icc 2 t, ENNReal.ofReal (Real.exp (-(m * (t - u))))) *
            (ENNReal.ofReal Kg + ENNReal.ofReal Rr) :=
          lintegral_mul_const _ (by fun_prop)
      _ ≤ _ := by gcongr; exact bobylev_exp_lintegral hmpos ht.1
  -- the initial term
  have hG2 : G 2 = f₂ := funext fun x => funext fun v => hG.init x v
  have hinit : ‖F 2 0 η‖ₑ ≤ ENNReal.ofReal (M₀ * d * (bB 0 / bracket η ^ 6)) := by
    have h1 := hf₂.fourier 0 η
    rw [bobylev_smul_lat, bobylev_Kf_zero, smul_zero, sub_zero] at h1
    have h2 := bobylev_enorm_le (z := F 2 0 η) (by simpa [hFdef, bobylevCoef, hG2] using h1)
    rw [bobylev_supWeight_eq] at h2
    refine h2.trans (le_of_eq ?_)
    have : 0 ≤ M₀ * d := by
      have hB0 : 0 < bB 0 := bk_eq_bB 0 ▸ hbk0
      have : 0 ≤ M₀ * d * bB 0 := le_trans (by positivity) h1
      exact nonneg_of_mul_nonneg_left this hB0
    rw [ENNReal.ofReal_mul this]
  have hM₀ : 0 ≤ M₀ * d := by
    have h1 := hf₂.fourier 0 η
    have hB0 : 0 < bB 0 := bk_eq_bB 0 ▸ hbk0
    have : 0 ≤ M₀ * d * bB 0 := le_trans (by positivity) h1
    exact nonneg_of_mul_nonneg_left this hB0
  have hexp : ENNReal.ofReal (Real.exp (-(m * (t - 2)))) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr ?_)
    have : 0 ≤ m * (t - 2) := mul_nonneg hmpos.le (by linarith [ht.1])
    linarith
  have htot : ‖F t 0 η‖ₑ ≤
      ENNReal.ofReal (M₀ * d * (bB 0 / bracket η ^ 6) + 1 / m * (Kg + Rr)) := by
    refine hD.trans ?_
    have hI0 : 0 ≤ M₀ * d * (bB 0 / bracket η ^ 6) :=
      mul_nonneg hM₀ (div_nonneg (bk_eq_bB 0 ▸ hbk0).le (pow_pos (bracket_pos η) 6).le)
    rw [ENNReal.ofReal_add hI0 (by positivity), ENNReal.ofReal_mul (p := 1 / m) (by positivity),
      ENNReal.ofReal_add hKg0 hRr0]
    exact add_le_add ((mul_le_of_le_one_left (by simp) hexp).trans hinit) hint
  have hreal := bobylev_le_of_enorm (add_nonneg (mul_nonneg hM₀
    (div_nonneg (bk_eq_bB 0 ▸ hbk0).le (pow_pos (bracket_pos η) 6).le)) (by positivity)) htot
  -- the weights
  have hb6' : bracket η ^ b ≤ bracket η ^ 6 := by
    have := Real.rpow_le_rpow_of_exponent_le (one_le_bracket η) hb6
    rwa [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have hb6pos : 0 < bracket η ^ 6 := pow_pos (bracket_pos η) 6
  have hq1 : bracket η ^ b / bracket η ^ 6 ≤ 1 := (div_le_one hb6pos).mpr hb6'
  have hq2 : bracket η ^ b * w6 ≤ 1 := by rw [hw6, ← div_eq_mul_inv]; exact hq1
  have hq3 : bracket η ^ b * wb = 1 := mul_inv_cancel₀ hbpos.ne'
  have hB0 : bB 0 = bk 0 := (bk_eq_bB 0).symm
  have hN2 : 0 ≤ N ^ 2 * d * S / c₀ := by positivity
  clear_value Kg Rr w6 wb m S c₀
  have e1 : bracket η ^ b * (M₀ * d * (bB 0 / bracket η ^ 6)) ≤ M₀ * d * bk 0 := by
    have h0 : 0 ≤ M₀ * d * bB 0 := mul_nonneg hM₀ (bk_eq_bB 0 ▸ hbk0).le
    calc _ = M₀ * d * bB 0 * (bracket η ^ b / bracket η ^ 6) := by ring
      _ ≤ M₀ * d * bB 0 * 1 := mul_le_mul_of_nonneg_left hq1 h0
      _ = _ := by rw [mul_one, hB0]
  have e2 : bracket η ^ b * (1 / m * Kg) = 2 ^ (b / 2) * (θ + δ) * A * d := by
    rw [hKg]
    calc _ = 2 ^ (b / 2) * (A * d) * (bracket η ^ b * wb) * (m / m) * (θ + δ) := by ring
      _ = _ := by rw [hq3, div_self hmpos.ne']; ring
  have e3 : bracket η ^ b * (1 / m * Rr) ≤ 2 ^ 7 * S / c₀ * N ^ 2 * d := by
    rw [hRr, hm]
    have hdc : 0 < d * c₀ := by positivity
    have h0 : 0 ≤ 2 ^ 7 * N ^ 2 * d ^ 2 * S := by positivity
    calc bracket η ^ b * (1 / (d * c₀) * (2 ^ 7 * (N * d) ^ 2 * S * w6))
        = (2 ^ 7 * N ^ 2 * d ^ 2 * S) * (bracket η ^ b * w6) / (d * c₀) := by ring
      _ ≤ (2 ^ 7 * N ^ 2 * d ^ 2 * S) * 1 / (d * c₀) := by
          gcongr
      _ = 2 ^ 7 * S / c₀ * N ^ 2 * d := by field_simp
  have h1 : M₀ * d * bk 0 ≤ max M₀ 0 * bk 0 * d := by
    have : M₀ * d ≤ max M₀ 0 * d := mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le
    nlinarith
  have h3 : 0 ≤ max M₀ 0 * bk 0 * N ^ 2 * d :=
    mul_nonneg (mul_nonneg (mul_nonneg (le_max_right _ _) hbk0.le) (sq_nonneg _)) hd.le
  have h4 : 0 ≤ 2 ^ 7 * S / c₀ * d := by positivity
  calc bracket η ^ b * ‖F t 0 η‖
      ≤ bracket η ^ b * (M₀ * d * (bB 0 / bracket η ^ 6) + 1 / m * (Kg + Rr)) :=
        mul_le_mul_of_nonneg_left hreal hbpos.le
    _ = bracket η ^ b * (M₀ * d * (bB 0 / bracket η ^ 6)) + bracket η ^ b * (1 / m * Kg) +
          bracket η ^ b * (1 / m * Rr) := by ring
    _ ≤ M₀ * d * bk 0 + 2 ^ (b / 2) * (θ + δ) * A * d + 2 ^ 7 * S / c₀ * N ^ 2 * d :=
        add_le_add (add_le_add e1 (le_of_eq e2)) e3
    _ ≤ _ := by
        have hR : ((max M₀ 0 * bk 0 + 2 ^ 7 * S / c₀) * (1 + N ^ 2) +
            2 ^ (b / 2) * (θ + δ) * A) * d = max M₀ 0 * bk 0 * d + 2 ^ 7 * S / c₀ * d +
            max M₀ 0 * bk 0 * N ^ 2 * d + 2 ^ 7 * S / c₀ * N ^ 2 * d +
            2 ^ (b / 2) * (θ + δ) * A * d := by ring
        rw [hR]
        linarith

end BoltzmannBlowup.Torus
