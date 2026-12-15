module

public import BoltzmannBlowup.Torus.Global.BilinearHalfLine

/-!
# The non-zero spatial modes

The estimate `apriori_nonzero` of §5.3 (`sec:global`). For `k ≠ 0` the time
integrals of the gain and loss weights in the moving frame are `O(1/|k|)` and
`O(1/|j|)` on the whole half-line, and the convolution bound `eq:conv` (4.5)
gives `sup_{k≠0} ⟨ζ⟩⁶ |φ_k|/b_k ≤ C_in + ε C(N + A)²`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- (§5.3, non-zero modes). In the moving frame, Duhamel's formula for
`k ≠ 0` with the damping `e^{-m_ε(t-s)} ≤ 1` from the loss term `j = 0`: the
initial term is at most `M₀ ε b_k ⟨ζ⟩^{-6}`; with inputs bounded by `N` (non-zero
modes) and `A` (zero mode), multiplication by `⟨ζ⟩⁶` costs `C ε² (N+A)² b_p b_j`
times `⟨ζ+τK_k⟩^{-2}` (gain) or `⟨ζ+τK_j⟩^{-6} + ⟨τK_j⟩^{-6}` (loss, `j ≠ 0`),
whose time integrals on the half-line are `O(1/|k|)`, `O(1/|j|)`; conclude
with (4.5). -/
theorem apriori_nonzero (M₀ : ℝ) : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ d : ℝ, 0 < d →
    ∀ f₂ : Vel → Vel → ℝ, StartData d M₀ f₂ → ∀ (T : ℝ) (G : Gas),
      SolBetween d 2 T (datumEntropy d) f₂ G → ∀ s ≤ T, ∀ N A : ℝ, 0 ≤ N → 0 ≤ A →
      (∀ t ∈ Icc 2 s, aprioriNz (N * d) (G t) t) →
      (∀ t ∈ Icc 2 s, ∀ η : Vel, bracket η ^ 6 * ‖fourierSlice (G t) 0 η‖ ≤ A * d) →
      ∀ t ∈ Icc 2 s, aprioriNz ((M₀ + d * C₂ * (N + A) ^ 2) * d) (G t) t := by
  obtain ⟨C, hC, hhalf⟩ := bobylev_halfline
  set c : ℝ := max 1 (1 / bk 0) with hcdef
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc2 : 1 / bk 0 ≤ c := le_max_right _ _
  refine ⟨c ^ 2 * C, by positivity, fun d hd f₂ hf₂ T G hG s hsT N A hN hA hnz hzero t ht k hk
    η => ?_⟩
  have h2s : 2 ≤ s := ht.1.trans ht.2
  set ζ := η - (τ t * (2 * Real.pi)) • lat k with hζ
  have hη : η = ζ + τ t • Kf k := by rw [hζ, bobylev_smul_lat]; abel
  rw [hη]
  set F := bobylevCoef G with hFdef
  set m := aprioriMass d with hmdef
  have hm : 0 ≤ m := bobylev_mass_nonneg hd
  set X : ℝ := c * (N + A) * d with hXdef
  have hX : 0 ≤ X := by positivity
  -- the bounds on the inputs at times of `[2,s]`
  have hin : ∀ u ∈ Icc 2 s, ∀ p ζ', bracket ζ' ^ 6 * ‖F u p (ζ' + τ u • Kf p)‖ ≤ X * bB p := by
    intro u hu p ζ'
    have hb0 : 0 ≤ bracket ζ' ^ 6 := by have := bracket_pos ζ'; positivity
    have hBp : 0 < bB p := bk_eq_bB p ▸ bk_pos p
    by_cases hp : p = 0
    · subst hp
      have h0 := hzero u hu ζ'
      rw [bobylev_Kf_zero, smul_zero, add_zero]
      refine h0.trans ?_
      have hB0 := bk_pos 0
      rw [← bk_eq_bB]
      have : A ≤ c * (N + A) * bk 0 := by
        have h1 : A = A * (1 / bk 0) * bk 0 := by field_simp
        have h2 : A * (1 / bk 0) ≤ c * (N + A) := by
          calc A * (1 / bk 0) ≤ (N + A) * c := mul_le_mul (by linarith) hc2 (by positivity)
                (by positivity)
            _ = c * (N + A) := by ring
        calc A = A * (1 / bk 0) * bk 0 := h1
          _ ≤ c * (N + A) * bk 0 := mul_le_mul_of_nonneg_right h2 hB0.le
      calc A * d ≤ c * (N + A) * bk 0 * d := by gcongr
        _ = X * bk 0 := by rw [hXdef]; ring
    · have h1 := hnz u hu p hp (ζ' + τ u • Kf p)
      rw [bobylev_smul_lat, add_sub_cancel_right] at h1
      refine h1.trans ?_
      gcongr
      calc N * d ≤ c * (N + A) * d := by
            gcongr
            nlinarith
        _ = X := rfl
  -- Bobylev's formula along the moving frame
  obtain ⟨hR, -⟩ := bobylev_bobylev hd le_rfl hG k ζ le_rfl h2s hsT
  have hψ : ∀ s' t', 2 ≤ s' → s' ≤ t' → t' ≤ s →
      F t' k (ζ + τ t' • Kf k) - F s' k (ζ + τ s' • Kf k) =
        ∫ u in Icc s' t', bobylevRhs F k u (ζ + τ u • Kf k) := fun s' t' h1 h2 h3 =>
    (bobylev_bobylev hd le_rfl hG k ζ h1 h2 (h3.trans hsT)).2
  have hD := bobylev_duhamel_enorm (m := m) hR hψ ht.1 ht.2
  -- the initial term
  have hinit : ‖F 2 k (ζ + τ 2 • Kf k)‖ₑ ≤ ENNReal.ofReal (M₀ * d) * supWeight k ζ := by
    have hG2 : G 2 = f₂ := funext fun x => funext fun v => hG.init x v
    have h1 := hf₂.fourier k (ζ + τ 2 • Kf k)
    rw [bobylev_smul_lat, add_sub_cancel_right] at h1
    refine bobylev_enorm_le ?_
    simpa [hFdef, bobylevCoef, hG2] using h1
  have hM₀ : 0 ≤ M₀ * d := by
    have h1 := hf₂.fourier k (ζ + τ 2 • Kf k)
    have hBk : 0 < bB k := bk_eq_bB k ▸ bk_pos k
    have : 0 ≤ M₀ * d * bB k := le_trans (by positivity) h1
    exact nonneg_of_mul_nonneg_left this hBk
  -- the source term
  have hsrc : ∫⁻ u in Icc 2 t, ENNReal.ofReal (Real.exp (-(m * (t - u)))) *
      ‖bobylevRhs F k u (ζ + τ u • Kf k) + (m : ℂ) * F u k (ζ + τ u • Kf k)‖ₑ ≤
      ENNReal.ofReal X ^ 2 * ENNReal.ofReal (C * bk k * bracket ζ ^ (-6 : ℝ)) := by
    calc _ ≤ ∫⁻ u in Icc 2 t, ENNReal.ofReal X ^ 2 *
            bobylevMajorantND supWeight k u (ζ + τ u • Kf k) := by
          refine setLIntegral_mono' measurableSet_Icc fun u hu => ?_
          have hu' : u ∈ Icc 2 s := ⟨hu.1, hu.2.trans ht.2⟩
          have hexp : ENNReal.ofReal (Real.exp (-(m * (t - u)))) ≤ 1 := by
            rw [← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr ?_)
            have : 0 ≤ m * (t - u) := mul_nonneg hm (by linarith [hu.2])
            linarith
          have hm0 : F u 0 0 = (m : ℂ) := bobylev_slice_zero (hG.conserved u ⟨hu.1, hu.2.trans
            (ht.2.trans hsT)⟩)
          have heq : bobylevRhs F k u (ζ + τ u • Kf k) + (m : ℂ) * F u k (ζ + τ u • Kf k) =
              bobylevRhs F k u (ζ + τ u • Kf k) + F u k (ζ + τ u • Kf k) * F u 0 0 := by
            rw [hm0]; ring
          rw [heq, ← bobylev_majorantND_smul _ ENNReal.ofReal_ne_top]
          refine (mul_le_of_le_one_left (by simp) hexp).trans ?_
          refine bobylev_rhs_damped_le_majorant (fun p ζ' => bobylev_enorm_le (hin u hu' p ζ')) ?_
          refine bobylev_loss_summable (c := X) fun p ξ => ?_
          have := bobylev_norm_le (hin u hu' p (ξ - τ u • Kf p))
          rwa [sub_add_cancel] at this
      _ = ENNReal.ofReal X ^ 2 * ∫⁻ u in Icc 2 t,
            bobylevMajorantND supWeight k u (ζ + τ u • Kf k) :=
          lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      _ ≤ _ := by gcongr; exact hhalf 2 t k hk ζ
  -- assembly
  have hw : 0 ≤ bracket ζ ^ (-6 : ℝ) := by have := bracket_pos ζ; positivity
  have hbk := bk_pos k
  have htot : ‖F t k (ζ + τ t • Kf k)‖ₑ ≤
      ENNReal.ofReal (M₀ * d * (bk k * bracket ζ ^ (-6 : ℝ)) +
        X ^ 2 * (C * bk k * bracket ζ ^ (-6 : ℝ))) := by
    refine hD.trans ?_
    have hexp : ENNReal.ofReal (Real.exp (-(m * (t - 2)))) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr ?_)
      have : 0 ≤ m * (t - 2) := mul_nonneg hm (by linarith [ht.1])
      linarith
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hM₀,
      ENNReal.ofReal_mul (p := X ^ 2) (by positivity), ENNReal.ofReal_pow hX]
    refine add_le_add ?_ hsrc
    refine (mul_le_of_le_one_left (by simp) hexp).trans ?_
    exact hinit
  have hreal := bobylev_le_of_enorm (by positivity) htot
  have hb0 : 0 ≤ bracket ζ ^ 6 := by have := bracket_pos ζ; positivity
  show bracket ζ ^ 6 * ‖F t k (ζ + τ t • Kf k)‖ ≤ _
  calc bracket ζ ^ 6 * ‖F t k (ζ + τ t • Kf k)‖
      ≤ bracket ζ ^ 6 * (M₀ * d * (bk k * bracket ζ ^ (-6 : ℝ)) +
        X ^ 2 * (C * bk k * bracket ζ ^ (-6 : ℝ))) := mul_le_mul_of_nonneg_left hreal hb0
    _ = (M₀ * d + X ^ 2 * C) * bk k * (bracket ζ ^ 6 * bracket ζ ^ (-6 : ℝ)) := by ring
    _ = _ := by rw [bobylev_weight_cancel, hXdef, bk_eq_bB]; ring

end BoltzmannBlowup.Torus
