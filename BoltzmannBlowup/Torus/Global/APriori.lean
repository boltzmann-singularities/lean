module

public import BoltzmannBlowup.Torus.Global.ZeroDuhamel
public import BoltzmannBlowup.Torus.Global.CharFunction
public import BoltzmannBlowup.Torus.Global.Nonzero
public import BoltzmannBlowup.Torus.Global.Increment
public import BoltzmannBlowup.Torus.Global.Sup
public import BoltzmannBlowup.Torus.Global.Weighted

/-!
# The a priori bounds of §5

This file proves `a_priori_proof`, the statement `APrioriStatement` of
`Global.Continuation`, for the global continuation of §5 (`sec:global`). The
analytic estimates of §5.1–§5.3 are proved in separate files:

* `apriori_zero_duhamel`: the Duhamel inequality for the zero mode with
  damping `e^{-εm(t-s)}` (§5.2), with the sphere fraction `2ρ²/|η|²`;
* `apriori_char_fn`: the characteristic function estimate `|φ₀(η)| ≤ θm` for
  `|η| ≥ 1` from conservation of energy and the entropy bound (§5.2);
* `apriori_nonzero`: the improvement `C_in + εC(N+A)²` for the non-zero modes
  (§5.3, time integrals `O(1/|k|)` on the half-line and `eq:conv` (4.5));
* `apriori_increment`: the local increment bound `Cε√h N²` of the moving
  profile (the bilinear estimate of §4.2 without damping);
* `apriori_sup`: the uniform bound `‖g‖_∞ ≲ 1` (end of §5.3);
* `apriori_weighted`: the two Gronwall bounds of §5.1, first for `A_B` and
  then for `A_W`.

Proved here are the absorption arguments of §5.2, first at a small exponent
`a` and then at exponent six (`apriori_zero_bound`), and the bootstrap of §5.3
by induction over time steps of uniform length (`apriori_bootstrap`). The
bootstrap replaces the continuity of the running supremum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-! ### Elementary facts -/

private theorem apriori_one_le_bracket (v : Vel) : 1 ≤ bracket v := by
  unfold bracket
  rw [Real.one_le_sqrt]
  nlinarith [sq_nonneg ‖v‖]

private theorem apriori_bracket_nonneg (v : Vel) : 0 ≤ bracket v :=
  zero_le_one.trans (apriori_one_le_bracket v)

private theorem apriori_norm_le_bracket (v : Vel) : ‖v‖ ≤ bracket v := by
  unfold bracket
  exact Real.le_sqrt_of_sq_le (by linarith)

private theorem apriori_bracket_le (v : Vel) : bracket v ≤ 1 + ‖v‖ := by
  unfold bracket
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [norm_nonneg v]

private theorem apriori_lat_zero : lat 0 = 0 := by
  unfold lat
  ext i
  simp

/-- The mass is linear in the amplitude. -/
private theorem apriori_mass_scale (d : ℝ) : aprioriMass d = d * aprioriMass 1 := by
  unfold aprioriMass
  rw [← integral_const_mul]
  congr 1
  funext z
  unfold datum
  rw [← tsum_mul_left]
  congr 1
  funext k
  ring

/-- `|φ_k(η)| ≤ ∬ g` for `g ≥ 0`. -/
private theorem apriori_norm_fourierSlice_le (g : Vel → Vel → ℝ) (hg : ∀ x v, 0 ≤ g x v)
    (k : Lattice) (η : Vel) : ‖fourierSlice g k η‖ ≤ ∫ z, g z.1 z.2 ∂phase := by
  unfold fourierSlice
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1
  funext z
  rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (hg _ _)]

/-- For a conservative slice, `|φ_k(η)| ≤ aprioriMass d`. -/
private theorem apriori_norm_le_mass {d t : ℝ} {G : Gas} (hpos : ∀ x v, 0 < G t x v)
    (hc : Conserved d G t) (k : Lattice) (η : Vel) :
    ‖fourierSlice (G t) k η‖ ≤ aprioriMass d := by
  refine (apriori_norm_fourierSlice_le _ (fun x v => (hpos x v).le) k η).trans (le_of_eq ?_)
  have h := hc.1.2
  simp only [one_mul] at h
  exact h

/-- `FourierBound` is monotone in the constant. -/
private theorem apriori_fourierBound_mono {M M' : ℝ} {g : Vel → Vel → ℝ} {t : ℝ}
    (h : FourierBound M g t) (hM : M ≤ M') : FourierBound M' g t := fun k η =>
  (h k η).trans (mul_le_mul_of_nonneg_right hM (B_pos _).le)

/-! ### Absorption -/

/-- Absorption: if a bounded family satisfies `F ≤ max c₀ (K + λA)` whenever
`F ≤ A`, with `0 ≤ λ < 1`, then `F ≤ max c₀ (K/(1-λ))`. -/
private theorem apriori_absorb {ι : Type*} (F : ι → ℝ) {A₀ c₀ K l : ℝ} (hl : l < 1)
    (h0 : ∀ i, F i ≤ A₀) (hstep : ∀ A, (∀ i, F i ≤ A) → ∀ i, F i ≤ max c₀ (K + l * A)) :
    ∀ i, F i ≤ max c₀ (K / (1 - l)) := by
  intro i
  have hne : Nonempty ι := ⟨i⟩
  have hbdd : BddAbove (range F) := ⟨A₀, by rintro _ ⟨j, rfl⟩; exact h0 j⟩
  set S := ⨆ j, F j with hS
  have hFS : ∀ j, F j ≤ S := fun j => le_ciSup hbdd j
  have hS' : S ≤ max c₀ (K + l * S) := ciSup_le (hstep S hFS)
  refine (hFS i).trans ?_
  rcases le_max_iff.mp hS' with h | h
  · exact le_max_of_le_left h
  · refine le_max_of_le_right ?_
    rw [le_div_iff₀ (by linarith)]
    linarith

/-- The coefficient of the absorption at the small exponent `a = (1-θ)/2`:
`2^{a/2}(θ + 2/|η|²) ≤ 1 - 5(1-θ)/8` for `|η| ≥ 4/(1-θ)`. -/
private theorem apriori_coef_small {θ x : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hx : 4 / (1 - θ) ≤ x) :
    (2 : ℝ) ^ ((1 - θ) / 2 / 2) * (θ + 2 * 1 ^ 2 / x ^ 2) ≤ 1 - 5 * (1 - θ) / 8 := by
  set u := 1 - θ with hu
  have hu0 : 0 < u := by linarith
  have hu1 : u ≤ 1 := by linarith
  have h2 : (2 : ℝ) ^ (u / 2 / 2) ≤ 1 + u / 4 := by
    have := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) (p := u / 2 / 2)
      (by positivity) (by linarith)
    norm_num at this ⊢
    linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hx2 : 2 * 1 ^ 2 / x ^ 2 ≤ u / 8 := by
    rw [div_le_iff₀ (by positivity)]
    have h4 : 4 ≤ x * u := by rwa [div_le_iff₀ hu0] at hx
    nlinarith
  have hpos : 0 ≤ θ + 2 * 1 ^ 2 / x ^ 2 := by positivity
  calc (2 : ℝ) ^ (u / 2 / 2) * (θ + 2 * 1 ^ 2 / x ^ 2)
      ≤ (1 + u / 4) * (θ + u / 8) :=
        mul_le_mul h2 (by linarith) hpos (by positivity)
    _ ≤ 1 - 5 * u / 8 := by nlinarith

/-- The coefficient of the absorption at exponent six:
`2³(1/32 + 2ρ²/|η|²) ≤ 1/2` for `|η| ≥ 8ρ`. -/
private theorem apriori_coef_six {ρ x : ℝ} (hρ : 0 < ρ) (hx : 8 * ρ ≤ x) :
    (2 : ℝ) ^ ((6 : ℝ) / 2) * (1 / 32 + 2 * ρ ^ 2 / x ^ 2) ≤ 1 / 2 := by
  have h8 : (2 : ℝ) ^ ((6 : ℝ) / 2) = 8 := by
    rw [show (6 : ℝ) / 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hx2 : 2 * ρ ^ 2 / x ^ 2 ≤ 1 / 32 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [h8]
  linarith

/-- The zero mode (§5.2): a bound `N` on the non-zero modes on `[2,s]` gives
`⟨η⟩⁶|φ₀| ≤ A ε` there, with `A` depending only on `M₀` and `N`. Absorption at
the exponent `a = (1-θ)/2` with the characteristic function estimate, then at
exponent six with the decay `⟨η⟩^{-a}` of the first step. -/
theorem apriori_zero_bound (M₀ : ℝ) : ∀ N : ℝ, 0 ≤ N → ∃ A : ℝ, 0 ≤ A ∧ ∀ d : ℝ, 0 < d →
    ∀ f₂ : Vel → Vel → ℝ, StartData d M₀ f₂ → ∀ (T : ℝ) (G : Gas),
      SolBetween d 2 T (datumEntropy d) f₂ G → ∀ s ≤ T,
      (∀ t ∈ Icc 2 s, aprioriNz (N * d) (G t) t) →
      ∀ t ∈ Icc 2 s, ∀ η : Vel, bracket η ^ 6 * ‖fourierSlice (G t) 0 η‖ ≤ A * d := by
  intro N hN
  obtain ⟨C₁, hC₁, hZ⟩ := apriori_zero_duhamel M₀
  obtain ⟨θ, hθ0, hθ1, hCF⟩ := apriori_char_fn
  set m₁ := aprioriMass 1 with hm₁
  by_cases hm : m₁ ≤ 0
  · refine ⟨0, le_rfl, ?_⟩
    intro d hd f₂ _ T G hG s hs _ t ht η
    have hts : t ∈ Icc 2 T := ⟨ht.1, ht.2.trans hs⟩
    have h1 := apriori_norm_le_mass (hG.pos t hts) (hG.conserved t hts) 0 η
    rw [apriori_mass_scale] at h1
    have h2 : ‖fourierSlice (G t) 0 η‖ = 0 :=
      le_antisymm (h1.trans (mul_nonpos_of_nonneg_of_nonpos hd.le hm)) (norm_nonneg _)
    rw [h2]; simp
  push Not at hm
  set u := 1 - θ with hu
  have hu0 : 0 < u := by linarith
  set a := u / 2 with ha
  have ha0 : 0 < a := by positivity
  set r₀ := 4 / u with hr₀
  set K := C₁ * (1 + N ^ 2) with hK
  set l₁ := 1 - 5 * u / 8 with hl₁
  set Aa := max ((1 + r₀) ^ a * m₁) (K / (1 - l₁)) with hAa
  have hAa0 : 0 ≤ Aa := le_max_of_le_left (by positivity)
  set ρ := (32 * Aa / m₁ + 1) ^ (1 / a) with hρ
  have hρa : ρ ^ a = 32 * Aa / m₁ + 1 := by
    rw [hρ, ← Real.rpow_mul (by positivity), one_div_mul_cancel ha0.ne', Real.rpow_one]
  have hρ0 : 0 < ρ := by positivity
  set R := 8 * ρ with hR
  refine ⟨max ((1 + R) ^ (6 : ℝ) * m₁) (K / (1 - 1 / 2)), le_max_of_le_left (by positivity), ?_⟩
  intro d hd f₂ hf₂ T G hG s hs hnz
  have hsub : ∀ t ∈ Icc (2 : ℝ) s, t ∈ Icc 2 T := fun t ht => ⟨ht.1, ht.2.trans hs⟩
  have hmass : ∀ t ∈ Icc (2 : ℝ) s, ∀ η, ‖fourierSlice (G t) 0 η‖ ≤ d * m₁ := fun t ht η => by
    have := apriori_norm_le_mass (hG.pos t (hsub t ht)) (hG.conserved t (hsub t ht)) 0 η
    rwa [apriori_mass_scale] at this
  obtain ⟨NG, hNG⟩ := hG.normF
  have hb6 : ∀ b : ℝ, b ≤ 6 → ∀ t ∈ Icc (2 : ℝ) s, ∀ η,
      bracket η ^ b * ‖fourierSlice (G t) 0 η‖ ≤ NG * bB 0 * d := by
    intro b hb t ht η
    have h6 := hNG t (hsub t ht) 0 η
    rw [apriori_lat_zero, smul_zero, sub_zero] at h6
    have h1 : bracket η ^ b ≤ bracket η ^ (6 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (apriori_one_le_bracket η) (by norm_num; linarith)
    calc _ ≤ bracket η ^ (6 : ℕ) * ‖fourierSlice (G t) 0 η‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ _ := h6.trans (le_of_eq (by ring))
  have hcf : ∀ t ∈ Icc (2 : ℝ) s, ∀ η : Vel, 1 ≤ ‖η‖ →
      ‖fourierSlice (G t) 0 η‖ ≤ θ * aprioriMass d := fun t ht η hη =>
    hCF d hd (G t) (hG.pos t (hsub t ht)) (hG.conserved t (hsub t ht))
      (hG.entropy t (hsub t ht)) (hG.entropy_le t (hsub t ht)) η hη
  -- the generic absorption over `[2,s] × ℝ³`
  have habs : ∀ (b c₀ l B₀ : ℝ), l < 1 →
      (∀ t ∈ Icc (2 : ℝ) s, ∀ η, bracket η ^ b * ‖fourierSlice (G t) 0 η‖ ≤ B₀ * d) →
      (∀ A' : ℝ, 0 ≤ A' →
        (∀ t ∈ Icc (2 : ℝ) s, ∀ η, bracket η ^ b * ‖fourierSlice (G t) 0 η‖ ≤ A' * d) →
        ∀ t ∈ Icc (2 : ℝ) s, ∀ η,
          bracket η ^ b * ‖fourierSlice (G t) 0 η‖ ≤ max c₀ (K + l * A') * d) →
      ∀ t ∈ Icc (2 : ℝ) s, ∀ η,
        bracket η ^ b * ‖fourierSlice (G t) 0 η‖ ≤ max c₀ (K / (1 - l)) * d := by
    intro b c₀ l B₀ hl h0 hstep
    let F : Icc (2 : ℝ) s × Vel → ℝ := fun i =>
      bracket i.2 ^ b * ‖fourierSlice (G i.1) 0 i.2‖ / d
    have hF : ∀ A' : ℝ, (∀ i, F i ≤ A') ↔ ∀ t ∈ Icc (2 : ℝ) s, ∀ η,
        bracket η ^ b * ‖fourierSlice (G t) 0 η‖ ≤ A' * d := by
      intro A'
      constructor
      · intro h t ht η
        have := h (⟨t, ht⟩, η)
        simp only [F] at this
        rwa [div_le_iff₀ hd] at this
      · rintro h ⟨⟨t, ht⟩, η⟩
        simp only [F]
        rw [div_le_iff₀ hd]
        exact h t ht η
    refine (hF _).mp (apriori_absorb F hl ((hF B₀).mpr h0) ?_)
    intro A' hA'
    by_cases hne : Nonempty (Icc (2 : ℝ) s × Vel)
    · obtain ⟨⟨⟨t, ht⟩, η⟩⟩ := hne
      have hA'0 : 0 ≤ A' := by
        have h1 := ((hF A').mp hA') t ht η
        exact nonneg_of_mul_nonneg_left (le_trans (mul_nonneg (Real.rpow_nonneg
          (apriori_bracket_nonneg η) _) (norm_nonneg _)) h1) hd
      exact (hF _).mpr (hstep A' hA'0 ((hF A').mp hA'))
    · exact fun i => (hne ⟨i⟩).elim
  -- step 1: small exponent `a`
  have hstepa : ∀ t ∈ Icc (2 : ℝ) s, ∀ η,
      bracket η ^ a * ‖fourierSlice (G t) 0 η‖ ≤ Aa * d := by
    refine habs a ((1 + r₀) ^ a * m₁) l₁ (NG * bB 0) (by linarith)
      (hb6 a (by linarith)) ?_
    intro A' hA'0 hA' t ht η
    by_cases hη : ‖η‖ < r₀
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le)
      calc bracket η ^ a * ‖fourierSlice (G t) 0 η‖ ≤ (1 + r₀) ^ a * (d * m₁) :=
            mul_le_mul (Real.rpow_le_rpow (apriori_bracket_nonneg η)
              ((apriori_bracket_le η).trans (by linarith)) ha0.le) (hmass t ht η)
              (norm_nonneg _) (by positivity)
        _ = (1 + r₀) ^ a * m₁ * d := by ring
    · push Not at hη
      have hη0 : η ≠ 0 := by
        intro h; rw [h, norm_zero] at hη; exact absurd hη (not_le.mpr (by positivity))
      refine (hZ d hd f₂ hf₂ T G hG s hs N hN hnz 1 θ one_pos hθ0 hcf a ha0 (by linarith)
        A' hA' t ht η hη0).trans (mul_le_mul_of_nonneg_right ?_ hd.le)
      refine le_trans ?_ (le_max_right _ _)
      have hc := apriori_coef_small hθ0 hθ1 hη
      have : (2 : ℝ) ^ (a / 2) * (θ + 2 * 1 ^ 2 / ‖η‖ ^ 2) * A' ≤ l₁ * A' :=
        mul_le_mul_of_nonneg_right hc hA'0
      linarith
  -- step 2: exponent six
  have hdecay : ∀ t ∈ Icc (2 : ℝ) s, ∀ η : Vel, ρ ≤ ‖η‖ →
      ‖fourierSlice (G t) 0 η‖ ≤ 1 / 32 * aprioriMass d := by
    intro t ht η hη
    rw [apriori_mass_scale]
    have h1 := hstepa t ht η
    have h2 : ρ ^ a ≤ bracket η ^ a :=
      Real.rpow_le_rpow hρ0.le (hη.trans (apriori_norm_le_bracket η)) ha0.le
    have h3 : ρ ^ a * ‖fourierSlice (G t) 0 η‖ ≤ Aa * d :=
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans h1
    rw [hρa] at h3
    have h4 : (32 * Aa / m₁ + 1) * (1 / 32 * (d * m₁)) = Aa * d + 1 / 32 * (d * m₁) := by
      field_simp
    have h5 : (32 * Aa / m₁ + 1) * ‖fourierSlice (G t) 0 η‖ ≤
        (32 * Aa / m₁ + 1) * (1 / 32 * (d * m₁)) := by
      rw [h4]
      have : 32 * Aa / m₁ * ‖fourierSlice (G t) 0 η‖ ≤ Aa * d := by
        have hn := hmass t ht η
        nlinarith [hm, norm_nonneg (fourierSlice (G t) 0 η)]
      nlinarith [hmass t ht η, norm_nonneg (fourierSlice (G t) 0 η)]
    exact le_of_mul_le_mul_left h5 (by positivity)
  intro t ht η
  have hfin := habs 6 ((1 + R) ^ (6 : ℝ) * m₁) (1 / 2) (NG * bB 0) (by norm_num)
    (hb6 6 le_rfl) ?_ t ht η
  · rwa [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hfin
  intro A' hA'0 hA' t ht η
  by_cases hη : ‖η‖ < R
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le)
    calc bracket η ^ (6 : ℝ) * ‖fourierSlice (G t) 0 η‖ ≤ (1 + R) ^ (6 : ℝ) * (d * m₁) :=
          mul_le_mul (Real.rpow_le_rpow (apriori_bracket_nonneg η)
            ((apriori_bracket_le η).trans (by linarith)) (by norm_num)) (hmass t ht η)
            (norm_nonneg _) (by positivity)
      _ = (1 + R) ^ (6 : ℝ) * m₁ * d := by ring
  · push Not at hη
    have hη0 : η ≠ 0 := by
      intro h; rw [h, norm_zero] at hη; exact absurd hη (not_le.mpr (by positivity))
    refine (hZ d hd f₂ hf₂ T G hG s hs N hN hnz ρ (1 / 32) hρ0 (by norm_num) hdecay 6
      (by norm_num) le_rfl A' hA' t ht η hη0).trans (mul_le_mul_of_nonneg_right ?_ hd.le)
    refine le_trans ?_ (le_max_right _ _)
    have hc := apriori_coef_six hρ0 hη
    have : (2 : ℝ) ^ ((6 : ℝ) / 2) * (1 / 32 + 2 * ρ ^ 2 / ‖η‖ ^ 2) * A' ≤ 1 / 2 * A' :=
      mul_le_mul_of_nonneg_right hc hA'0
    linarith

/-! ### The bootstrap of §5.3 -/

/-- `aprioriNz` is monotone in the constant. -/
private theorem apriori_nz_mono {N N' : ℝ} {g : Vel → Vel → ℝ} {t : ℝ} (h : aprioriNz N g t) (hN : N ≤ N') :
    aprioriNz N' g t := fun k hk η =>
  (h k hk η).trans (mul_le_mul_of_nonneg_right hN (B_pos _).le)

/-- The bootstrap of §5.3. If on every `[2,s]` a bound `N` on the non-zero
modes improves to `N - 1/2` (`himp`, from `apriori_zero_bound` and `apriori_nonzero`
with `ε` small), and increments over time steps `h` cost at most `ε/2` in the
moving profile (`hinc`, from `apriori_increment` with the finite norm of the
solution), then the bound `N` holds on all of `[2,T]`. Induction over the
steps `[2, 2 + nh]` replaces the continuity of the running supremum. -/
theorem apriori_bootstrap {d N h T : ℝ} {G : Gas} (hd : 0 < d) (hh : 0 < h)
    (h2 : aprioriNz (N * d) (G 2) 2)
    (himp : ∀ s ≤ T, (∀ t ∈ Icc 2 s, aprioriNz (N * d) (G t) t) →
      ∀ t ∈ Icc 2 s, aprioriNz ((N - 1 / 2) * d) (G t) t)
    (hinc : ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ T → t ≤ s + h → ∀ (k : Lattice) (ζ : Vel),
      bracket ζ ^ 6 * ‖fourierSlice (G t) k (ζ + (τ t * (2 * Real.pi)) • lat k) -
        fourierSlice (G s) k (ζ + (τ s * (2 * Real.pi)) • lat k)‖ ≤ 1 / 2 * d * bB k) :
    ∀ t ∈ Icc 2 T, aprioriNz (N * d) (G t) t := by
  have hQ : ∀ n : ℕ, ∀ t ∈ Icc 2 T, t ≤ 2 + n * h → aprioriNz (N * d) (G t) t := by
    intro n
    induction n with
    | zero =>
      intro t ht htn
      have : t = 2 := le_antisymm (by simpa using htn) ht.1
      subst this; exact h2
    | succ n ih =>
      intro t ht htn
      set s := min (2 + n * h) T with hs
      have hsT : s ≤ T := min_le_right _ _
      have hQs : ∀ t' ∈ Icc 2 s, aprioriNz (N * d) (G t') t' := fun t' ht' =>
        ih t' ⟨ht'.1, ht'.2.trans hsT⟩ (ht'.2.trans (min_le_left _ _))
      have himps := himp s hsT hQs
      by_cases hts : t ≤ s
      · exact apriori_nz_mono (himps t ⟨ht.1, hts⟩) (mul_le_mul_of_nonneg_right (by linarith) hd.le)
      · push Not at hts
        have hsn : s = 2 + n * h := by
          rcases min_choice (2 + n * h) T with h' | h'
          · exact h'
          · exfalso; rw [← hs] at h'; rw [h'] at hts; linarith [ht.2]
        have hnh : (0 : ℝ) ≤ n * h := by positivity
        have h2s : 2 ≤ s := by rw [hsn]; linarith
        have hs_mem : s ∈ Icc 2 s := ⟨h2s, le_rfl⟩
        intro k hk η
        set ζ := η - (τ t * (2 * Real.pi)) • lat k with hζ
        have hη : η = ζ + (τ t * (2 * Real.pi)) • lat k := by rw [hζ, sub_add_cancel]
        have hst : t ≤ s + h := by rw [hsn]; push_cast at htn; linarith
        have hi := hinc s t h2s hts.le ht.2 hst k ζ
        rw [← hη] at hi
        have hb := himps s hs_mem k hk (ζ + (τ s * (2 * Real.pi)) • lat k)
        rw [add_sub_cancel_right] at hb
        have htri := norm_sub_norm_le (fourierSlice (G t) k η)
          (fourierSlice (G s) k (ζ + (τ s * (2 * Real.pi)) • lat k))
        have hbr : 0 ≤ bracket ζ ^ 6 := pow_nonneg (apriori_bracket_nonneg ζ) 6
        have := mul_le_mul_of_nonneg_left htri hbr
        nlinarith
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_ge ((t - 2) / h)
  refine hQ n t ht ?_
  rw [div_le_iff₀ hh] at hn
  linarith

/-- The a priori bounds of §5.1–§5.3: the statement `APrioriStatement`. The
constants `C`, `M` and `Γ T₁` do not depend on the amplitude. -/
theorem a_priori_proof (M₀ : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ∃ C M : ℝ, ∃ Γ : ℝ → ℝ,
    ∀ d : ℝ, 0 < d → d ≤ ε →
    ∀ f₂ : Vel → Vel → ℝ, StartData d M₀ f₂ → ∀ T₁ : ℝ, ∀ T ≤ T₁, ∀ G : Gas,
      SolBetween d 2 T (datumEntropy d) f₂ G → ∀ t ∈ Icc 2 T,
        (∀ x v, G t x v ≤ C * d ∧ G t x v ≤ Γ T₁ * d * W t x v) ∧
        FourierBound (M * d) (G t) t := by
  obtain ⟨C₂, hC₂, hNZ⟩ := apriori_nonzero M₀
  obtain ⟨C₃, hC₃, hInc⟩ := apriori_increment
  set N := 2 * max M₀ 0 + 1 with hNdef
  have hN : 0 ≤ N := by positivity
  obtain ⟨A, hA, hZB⟩ := apriori_zero_bound M₀ N hN
  set c := C₂ * (N + A) ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  set ε := min 1 (1 / (2 * c + 1)) with hε
  have hb0 : 0 < bB 0 := B_pos _
  set M := max N (A / bB 0) with hM
  obtain ⟨C, hC⟩ := apriori_sup M₀ M
  refine ⟨ε, by positivity, C, M, fun T₁ => Classical.choose (apriori_weighted M₀ M ε T₁), ?_⟩
  intro d hd hdε f₂ hf₂ T₁ T hT G hG
  have hΓ := fun T hT G hG =>
    Classical.choose_spec (apriori_weighted M₀ M ε T₁) d hd hdε f₂ hf₂ T hT G hG
  have hd1 : d ≤ 1 := hdε.trans (min_le_left _ _)
  have hdc : d * c ≤ 1 / 2 := by
    have h1 : d ≤ 1 / (2 * c + 1) := hdε.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  -- the finite norm of the solution
  obtain ⟨NG, hNG⟩ := hG.normF
  set NG' := max NG 0 with hNG'
  have hFG : ∀ t ∈ Icc 2 T, FourierBound (NG' * d) (G t) t := fun t ht =>
    apriori_fourierBound_mono (hNG t ht) (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le)
  set e := C₃ * NG' ^ 2 * d with he
  have he0 : 0 ≤ e := by positivity
  set h := min 2 (1 / (4 * e ^ 2 + 1)) with hh
  have hh0 : 0 < h := by positivity
  -- the bootstrap
  have hG2 : G 2 = f₂ := funext fun x => funext fun v => hG.init x v
  have hnzT : ∀ t ∈ Icc 2 T, aprioriNz (N * d) (G t) t := by
    refine apriori_bootstrap hd hh0 ?_ ?_ ?_
    · rw [hG2]
      intro k _ η
      refine (hf₂.fourier k η).trans (mul_le_mul_of_nonneg_right ?_ (B_pos _).le)
      refine mul_le_mul_of_nonneg_right ?_ hd.le
      have := le_max_left M₀ 0
      have := le_max_right M₀ 0
      linarith
    · intro s hs hQs t ht
      have hz := hZB d hd f₂ hf₂ T G hG s hs hQs
      refine apriori_nz_mono (hNZ d hd f₂ hf₂ T G hG s hs N A hN hA hQs hz t ht)
        (mul_le_mul_of_nonneg_right ?_ hd.le)
      have h1 : d * C₂ * (N + A) ^ 2 = d * c := by rw [hc]; ring
      rw [h1]
      have := le_max_left M₀ 0
      have := le_max_right M₀ 0
      linarith
    · intro s t h2s hst htT hth k ζ
      have hth2 : t ≤ s + 2 := hth.trans (by linarith [min_le_left 2 (1 / (4 * e ^ 2 + 1))])
      refine (hInc d hd T _ f₂ G hG NG' (le_max_right _ _) hFG s t h2s hst htT hth2 k ζ).trans ?_
      -- `C₃ √(t-s) NG'² d² ≤ d/2`
      have hsq : e * Real.sqrt (t - s) ≤ 1 / 2 := by
        have hts0 : 0 ≤ t - s := by linarith
        have hle : t - s ≤ 1 / (4 * e ^ 2 + 1) :=
          by linarith [min_le_right 2 (1 / (4 * e ^ 2 + 1))]
        have h1 : e ^ 2 * (t - s) ≤ 1 / 4 := by
          rw [le_div_iff₀ (by positivity)] at hle
          nlinarith
        have h2 := Real.sq_sqrt hts0
        have h3 := Real.sqrt_nonneg (t - s)
        nlinarith [mul_nonneg he0 h3]
      have hbk := (B_pos (lat k)).le
      have : C₃ * Real.sqrt (t - s) * NG' ^ 2 * d ^ 2 = (e * Real.sqrt (t - s)) * d := by
        rw [he]; ring
      rw [this]
      unfold bB
      have := mul_le_mul_of_nonneg_right hsq hd.le
      nlinarith
  have hFB : ∀ t ∈ Icc 2 T, FourierBound (M * d) (G t) t := by
    intro t ht k η
    by_cases hk : k = 0
    · subst hk
      rw [apriori_lat_zero, smul_zero, sub_zero]
      have hz := hZB d hd f₂ hf₂ T G hG T le_rfl hnzT t ht η
      refine hz.trans ?_
      have : A ≤ M * bB 0 := by
        rw [← div_le_iff₀ hb0]; exact le_max_right _ _
      nlinarith
    · exact apriori_nz_mono (hnzT t ht) (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le) k hk η
  intro t ht
  exact ⟨fun x v => ⟨hC d hd hd1 f₂ hf₂ T G hG hFB t ht x v, hΓ T hT G hG hFB t ht x v⟩,
    hFB t ht⟩

end BoltzmannBlowup.Torus
