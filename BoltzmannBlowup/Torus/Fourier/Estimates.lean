module

public import BoltzmannBlowup.Torus.Fourier.Free
public import BoltzmannBlowup.Torus.Fourier.SignedClass
public import BoltzmannBlowup.Torus.Fourier.SignedInput
public import BoltzmannBlowup.Torus.Fourier.BobylevInput
public import BoltzmannBlowup.Torus.Fourier.LinesInput

/-!
# The four Fourier estimates (§§4.1–4.3, `eq:four`)

We prove (4.3), `eq:four`, for the slab solution, `slab_fourierBounds`: for small
amplitude `d` the moving-frame coefficients of `g = f/d` have a measurable
majorant satisfying the weighted supremum, line, `L¹` and `L²` bounds with
a constant independent of `d`.

Structure of the proof.
* `psi_signedMap` and `psi_source` (Bobylev's formula (4.1) in integrated
  form): the moving-frame coefficient of the signed map (2.9), `eq:signed`, is the free
  coefficient plus the time integral of `bobylevRhs`.
* `bobylevRhs_enorm_le` replaces the inputs by majorants, giving `bobylevMajorant`.
* `bilinear_sup` is the weighted supremum estimate of §4.2 with the
  convolution bound (4.5), `eq:conv`, stated for the explicit weights `b_p ⟨ζ⟩^{-6}` on
  any time interval of length `h ≤ 2` (it is reused in §5 on later
  intervals). `bilinear_lines` is the line, volume and `L²` estimate of §4.3.
  Together they give `sourceMajorant_bounds`, the bilinear estimate on the
  four bounds.
* `free_decay` is (4.4), `eq:initfour`, with `N = 6`, giving `free_fourierBounds`
  (`Torus/Fourier/Free.lean`).
* The bounds `M_{n+1} ≤ C₀ + C d M_n²` close on the signed iterates
  (`signedIter_fourierBounds`), and pass to the limit by dominated
  convergence and Fatou's lemma (`fourierBounds_of_tendsto`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-! ### Algebra of majorant bounds -/

private theorem ofReal_add_mul {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ENNReal.ofReal (a * c) + ENNReal.ofReal (b * c) = ENNReal.ofReal ((a + b) * c) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

/-- The sum of two majorants satisfies the four estimates with the sum of
the constants (Minkowski for `L²`). -/
theorem MajorantBounds.add {M₁ M₂ : ℝ} {Ψ₁ Ψ₂ : Lattice → Vel → ℝ≥0∞}
    (h₁ : MajorantBounds M₁ Ψ₁) (h₂ : MajorantBounds M₂ Ψ₂) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    MajorantBounds (M₁ + M₂) (fun k ζ => Ψ₁ k ζ + Ψ₂ k ζ) where
  measurable k := (h₁.measurable k).add (h₂.measurable k)
  sup k ζ := by
    have := bk_pos k
    have : 0 ≤ bracket ζ ^ (-6 : ℝ) := by
      have := bracket_pos ζ
      positivity
    refine (add_le_add (h₁.sup k ζ) (h₂.sup k ζ)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    ring_nf
  line k a u hu := by
    have := ck_pos k
    have hm : Measurable (fun r : ℝ => Ψ₁ k (a + r • u)) := (h₁.measurable k).comp (by fun_prop)
    rw [lintegral_add_left hm]
    refine (add_le_add (h₁.line k a u hu) (h₂.line k a u hu)).trans (le_of_eq ?_)
    exact ofReal_add_mul hM₁ hM₂ (ck_pos k).le
  l1 k := by
    rw [lintegral_add_left (h₁.measurable k)]
    refine (add_le_add (h₁.l1 k) (h₂.l1 k)).trans (le_of_eq ?_)
    exact ofReal_add_mul hM₁ hM₂ (dk_pos k).le
  l2 k := by
    have hmin := ENNReal.lintegral_Lp_add_le (μ := volume) (p := 2)
      (h₁.measurable k).aemeasurable (h₂.measurable k).aemeasurable one_le_two
    simp only [Pi.add_apply, ENNReal.rpow_two] at hmin
    have e1 : (∫⁻ a, Ψ₁ k a ^ 2) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (M₁ * ek k) := by
      have := h₁.l2 k
      calc (∫⁻ a, Ψ₁ k a ^ 2) ^ (1 / 2 : ℝ) ≤ (ENNReal.ofReal (M₁ * ek k) ^ 2) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow this (by norm_num)
        _ = _ := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    have e2 : (∫⁻ a, Ψ₂ k a ^ 2) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (M₂ * ek k) := by
      have := h₂.l2 k
      calc (∫⁻ a, Ψ₂ k a ^ 2) ^ (1 / 2 : ℝ) ≤ (ENNReal.ofReal (M₂ * ek k) ^ 2) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow this (by norm_num)
        _ = _ := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    have key : (∫⁻ a, (Ψ₁ k a + Ψ₂ k a) ^ 2) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal ((M₁ + M₂) * ek k) := by
      refine hmin.trans ((add_le_add e1 e2).trans (le_of_eq ?_))
      exact ofReal_add_mul hM₁ hM₂ (ek_pos k).le
    calc (∫⁻ a, (Ψ₁ k a + Ψ₂ k a) ^ 2) =
          ((∫⁻ a, (Ψ₁ k a + Ψ₂ k a) ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
      _ ≤ _ := by gcongr

/-- Scaling a majorant by `c ≥ 0` scales the constant. -/
theorem MajorantBounds.smul {M c : ℝ} {Ψ : Lattice → Vel → ℝ≥0∞} (h : MajorantBounds M Ψ)
    (hc : 0 ≤ c) : MajorantBounds (c * M) (fun k ζ => ENNReal.ofReal c * Ψ k ζ) where
  measurable k := (h.measurable k).const_mul _
  sup k ζ := by
    refine (mul_le_mul' le_rfl (h.sup k ζ)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hc]
    ring_nf
  line k a u hu := by
    have hm : Measurable (fun r : ℝ => Ψ k (a + r • u)) := (h.measurable k).comp (by fun_prop)
    rw [lintegral_const_mul _ hm]
    refine (mul_le_mul' le_rfl (h.line k a u hu)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hc]
    ring_nf
  l1 k := by
    rw [lintegral_const_mul _ (h.measurable k)]
    refine (mul_le_mul' le_rfl (h.l1 k)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hc]
    ring_nf
  l2 k := by
    simp_rw [mul_pow]
    rw [lintegral_const_mul _ ((h.measurable k).pow_const 2)]
    refine (mul_le_mul' le_rfl (h.l2 k)).trans (le_of_eq ?_)
    rw [← mul_pow, ← ENNReal.ofReal_mul hc]
    ring_nf

/-! ### Majorising Bobylev's formula -/

/-- The right side of (4.1) is bounded by the majorant expression when the
inputs at time `s` are majorised in the moving frame. -/
theorem bobylevRhs_enorm_le {F : ℝ → Lattice → Vel → ℂ} {Ψ : Lattice → Vel → ℝ≥0∞} {s : ℝ}
    (hF : ∀ p ζ, ‖F s p (ζ + τ s • Kf p)‖ₑ ≤ Ψ p ζ) (k : Lattice) (η : Vel) :
    ‖bobylevRhs F k s η‖ₑ ≤ bobylevMajorant Ψ k s η := by
  have hF' : ∀ p η, ‖F s p η‖ₑ ≤ Ψ p (η - τ s • Kf p) := fun p η => by
    simpa using hF p (η - τ s • Kf p)
  unfold bobylevRhs bobylevGain bobylevLoss bobylevMajorant
  refine (eNorm_sub_le).trans ?_
  rw [tsum_add]
  refine add_le_add ?_ ?_
  · refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun p => ?_)
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun σ => ?_)
    rw [eNorm_mul]
    refine mul_le_mul' (hF' _ _) ?_
    simpa using hF' (k - p) (postW η 0 σ.val)
  · refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun p => ?_)
    rw [eNorm_mul]
    refine mul_le_mul' (hF' _ _) ?_
    simpa using hF' (k - p) 0

private theorem bobylevMajorant_mono {Ψ Ψ' : Lattice → Vel → ℝ≥0∞} (h : ∀ p ζ, Ψ p ζ ≤ Ψ' p ζ)
    (k : Lattice) (s : ℝ) (η : Vel) : bobylevMajorant Ψ k s η ≤ bobylevMajorant Ψ' k s η := by
  unfold bobylevMajorant
  refine tsum_le_tsum fun p => add_le_add ?_ (mul_le_mul' (h _ _) (h _ _))
  exact lintegral_mono fun σ => mul_le_mul' (h _ _) (h _ _)

/-- The majorant expression of Bobylev's formula is quadratic: scaling the inputs by `c`
scales it by `c²`. -/
theorem bobylevMajorant_smul (c : ℝ≥0∞) (hc : c ≠ ⊤) (Ψ : Lattice → Vel → ℝ≥0∞) (k : Lattice)
    (s : ℝ) (η : Vel) :
    bobylevMajorant (fun p ζ => c * Ψ p ζ) k s η = c ^ 2 * bobylevMajorant Ψ k s η := by
  unfold bobylevMajorant
  rw [← ENNReal.tsum_mul_left]
  congr 1
  funext p
  have : ∀ a b : ℝ≥0∞, c * a * (c * b) = c ^ 2 * (a * b) := fun a b => by ring
  simp_rw [this]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc), mul_add]

/-- Measurability of the source majorant. -/
private theorem sourceMajorant_measurable {Ψ : Lattice → Vel → ℝ≥0∞} (hΨ : ∀ k, Measurable (Ψ k))
    (k : Lattice) : Measurable (sourceMajorant Ψ k) := by
  have hm : Measurable (fun q : Vel × ℝ => bobylevMajorant Ψ k q.2 (q.1 + τ q.2 • Kf k)) := by
    unfold bobylevMajorant τ
    refine Measurable.tsum fun p => Measurable.add ?_ ?_
    · have h2 : Measurable (fun r : (Vel × ℝ) × Metric.sphere (0 : Vel) 1 =>
          Ψ p (postV (r.1.1 + (1 - r.1.2) • Kf k) 0 r.2.val - (1 - r.1.2) • Kf p) *
          Ψ (k - p) (postW (r.1.1 + (1 - r.1.2) • Kf k) 0 r.2.val - (1 - r.1.2) • Kf (k - p))) := by
        refine ((hΨ p).comp ?_).mul ((hΨ (k - p)).comp ?_)
        · unfold postV; fun_prop
        · unfold postW; fun_prop
      exact h2.lintegral_prod_right'
    · exact ((hΨ p).comp (by fun_prop)).mul ((hΨ (k - p)).comp (by fun_prop))
  unfold sourceMajorant
  exact hm.lintegral_prod_right'

/-- The bilinear estimate on the four bounds (§§4.2–4.3). -/
theorem sourceMajorant_bounds : ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℝ) (Ψ : Lattice → Vel → ℝ≥0∞),
    0 ≤ M → MajorantBounds M Ψ → MajorantBounds (C * M ^ 2) (sourceMajorant Ψ) := by
  obtain ⟨C₁, hC₁, h₁⟩ := bilinear_sup
  obtain ⟨C₂, hC₂, h₂⟩ := bilinear_lines
  refine ⟨C₁ * Real.sqrt 2 + C₂, by positivity, fun M Ψ hM hΨ => ?_⟩
  have hmono : MajorantBounds ((C₁ * Real.sqrt 2 + C₂) * M ^ 2) (sourceMajorant Ψ) →
      MajorantBounds ((C₁ * Real.sqrt 2 + C₂) * M ^ 2) (sourceMajorant Ψ) := id
  refine hmono ⟨sourceMajorant_measurable hΨ.measurable, fun k ζ => ?_, fun k a u hu => ?_,
    fun k => ?_, fun k => ?_⟩
  · -- the weighted supremum, by `bilinear_sup` on `[0,2]`
    have hle : ∀ p ζ, Ψ p ζ ≤ ENNReal.ofReal M * supWeight p ζ := fun p ζ => by
      refine (hΨ.sup p ζ).trans (le_of_eq ?_)
      rw [supWeight, ← ENNReal.ofReal_mul hM, mul_assoc]
    have hb := bk_pos k
    have hζ : 0 ≤ bracket ζ ^ (-6 : ℝ) := by have := bracket_pos ζ; positivity
    calc sourceMajorant Ψ k ζ
        ≤ ∫⁻ s in Icc (0 : ℝ) (0 + 2), ENNReal.ofReal M ^ 2 *
            bobylevMajorant supWeight k s (ζ + τ s • Kf k) := by
          rw [zero_add]
          refine lintegral_mono fun s => ?_
          rw [← bobylevMajorant_smul _ ENNReal.ofReal_ne_top]
          exact bobylevMajorant_mono hle k s _
      _ = ENNReal.ofReal M ^ 2 * ∫⁻ s in Icc (0 : ℝ) (0 + 2),
            bobylevMajorant supWeight k s (ζ + τ s • Kf k) :=
          lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal M ^ 2 *
            ENNReal.ofReal (C₁ * Real.sqrt 2 * bk k * bracket ζ ^ (-6 : ℝ)) :=
          mul_le_mul' le_rfl (h₁ 0 2 two_pos le_rfl k ζ)
      _ ≤ _ := by
          rw [← ENNReal.ofReal_pow hM, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have : 0 ≤ M ^ 2 * (bk k * bracket ζ ^ (-6 : ℝ)) := by positivity
          nlinarith
  · refine ((h₂ M Ψ hM hΨ k).1 a u hu).trans (ENNReal.ofReal_le_ofReal ?_)
    have := ck_pos k
    have : 0 ≤ C₁ * Real.sqrt 2 * M ^ 2 * ck k := by positivity
    nlinarith
  · refine (h₂ M Ψ hM hΨ k).2.1.trans (ENNReal.ofReal_le_ofReal ?_)
    have := dk_pos k
    have : 0 ≤ C₁ * Real.sqrt 2 * M ^ 2 * dk k := by positivity
    nlinarith
  · refine (h₂ M Ψ hM hΨ k).2.2.trans ?_
    have := ek_pos k
    have : 0 ≤ C₁ * Real.sqrt 2 := by positivity
    have : 0 ≤ M ^ 2 * ek k := by positivity
    gcongr
    nlinarith

/-! ### Iteration and passage to the limit -/

/-- One step of the scaled signed iteration: `M_{n+1} ≤ C₀ + C d M_n²`. -/
private theorem signedMap_fourierBounds {C₀ C : ℝ} (hC₀ : 0 ≤ C₀) (hC : 0 ≤ C)
    (hfree : FourierBounds C₀ (free 1))
    (hsrc : ∀ (M : ℝ) (Ψ : Lattice → Vel → ℝ≥0∞), 0 ≤ M → MajorantBounds M Ψ →
      MajorantBounds (C * M ^ 2) (sourceMajorant Ψ))
    {d A M : ℝ} (hd : 0 < d) (hM : 0 ≤ M) {g : Gas} (hg : SignedClass A g)
    (hgM : FourierBounds M (scale d⁻¹ g)) :
    FourierBounds (C₀ + d * (C * M ^ 2)) (scale d⁻¹ (signedMap d g)) := by
  obtain ⟨Ψ₀, hΨ₀, hdom₀⟩ := hfree
  obtain ⟨Ψ, hΨ, hdom⟩ := hgM
  refine ⟨fun k ζ => Ψ₀ k ζ + ENNReal.ofReal d * sourceMajorant Ψ k ζ,
    hΨ₀.add ((hsrc M Ψ hM hΨ).smul hd.le) hC₀ (by positivity), ?_⟩
  intro k t ht ζ
  -- the coefficients of `g` are `d` times those of `g/d`
  have hg' : Dominates (coef g) (fun p ζ => ENNReal.ofReal d * Ψ p ζ) := by
    intro p s hs ζ
    have : coef g s p (ζ + τ s • Kf p) = d * coef (scale d⁻¹ g) s p (ζ + τ s • Kf p) := by
      rw [coef_scale]
      push_cast
      rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hd.ne'), one_mul]
    rw [this, eNorm_mul]
    refine mul_le_mul' (le_of_eq ?_) (hdom p s hs ζ)
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hd.le]
  change ‖psi (scale d⁻¹ (signedMap d g)) k t ζ‖ₑ ≤ _
  rw [psi_scale, psi_signedMap hg d k ht, mul_add, ← mul_assoc]
  push_cast
  rw [inv_mul_cancel₀ (by exact_mod_cast hd.ne'), one_mul]
  refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact hdom₀ k t ht ζ
  · rw [psi_source hg k ht, eNorm_mul]
    have hint : ‖∫ s in Icc 0 t, bobylevRhs (coef g) k s (ζ + τ s • Kf k)‖ₑ ≤
        ENNReal.ofReal d ^ 2 * sourceMajorant Ψ k ζ := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      calc ∫⁻ s in Icc 0 t, ‖bobylevRhs (coef g) k s (ζ + τ s • Kf k)‖ₑ
          ≤ ∫⁻ s in Icc 0 t, bobylevMajorant (fun p ζ => ENNReal.ofReal d * Ψ p ζ) k s
              (ζ + τ s • Kf k) := by
            refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
            exact bobylevRhs_enorm_le (fun p ζ => hg' p s ⟨hs.1, hs.2.trans ht.2⟩ ζ) k _
        _ ≤ ∫⁻ s in Icc 0 2, bobylevMajorant (fun p ζ => ENNReal.ofReal d * Ψ p ζ) k s
              (ζ + τ s • Kf k) := lintegral_mono_set (Icc_subset_Icc le_rfl ht.2)
        _ = ENNReal.ofReal d ^ 2 * sourceMajorant Ψ k ζ := by
            unfold sourceMajorant
            simp_rw [bobylevMajorant_smul _ ENNReal.ofReal_ne_top]
            exact lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    calc ‖((d : ℂ))⁻¹‖ₑ * ‖∫ s in Icc 0 t, bobylevRhs (coef g) k s (ζ + τ s • Kf k)‖ₑ
        ≤ ENNReal.ofReal d⁻¹ * (ENNReal.ofReal d ^ 2 * sourceMajorant Ψ k ζ) := by
          rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_of_nonneg hd.le]
          exact mul_le_mul' le_rfl hint
      _ = ENNReal.ofReal d * sourceMajorant Ψ k ζ := by
          rw [← mul_assoc, ← ENNReal.ofReal_pow hd.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          field_simp

/-- If gases of a signed class with Fourier bounds `M` converge pointwise on
the slab, the limit has Fourier bounds `M` (Fatou's lemma). -/
theorem fourierBounds_of_tendsto {C M : ℝ} {G : ℕ → Gas} {g : Gas}
    (hG : ∀ n, SignedClass C (G n)) (hg : SignedClass C g)
    (hlim : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, Tendsto (fun n => G n t x v) atTop (𝓝 (g t x v)))
    (hM : ∀ n, FourierBounds M (G n)) : FourierBounds M g := by
  choose Ψ hΨ hdom using hM
  have hle : ∀ (u : ℕ → ℝ≥0∞) (c : ℝ≥0∞), (∀ n, u n ≤ c) → liminf u atTop ≤ c :=
    fun u c h => liminf_le_of_frequently_le' (Frequently.of_forall h)
  have hsq : ∀ k ζ, liminf (fun n => Ψ n k ζ) atTop ^ 2 = liminf (fun n => Ψ n k ζ ^ 2) atTop :=
    fun k ζ => (Monotone.map_liminf_of_continuousAt (f := fun a : ℝ≥0∞ => a ^ 2)
      (fun a b hab => pow_le_pow_left' hab 2) _ (ENNReal.continuous_pow 2).continuousAt)
  refine ⟨fun k ζ => liminf (fun n => Ψ n k ζ) atTop, ⟨fun k => ?_, fun k ζ => ?_,
    fun k a u hu => ?_, fun k => ?_, fun k => ?_⟩, fun k t ht ζ => ?_⟩
  · exact Measurable.liminf fun n => (hΨ n).measurable k
  · exact hle _ _ fun n => (hΨ n).sup k ζ
  · refine (lintegral_liminf_le fun n => ((hΨ n).measurable k).comp (by fun_prop)).trans ?_
    exact hle _ _ fun n => (hΨ n).line k a u hu
  · refine (lintegral_liminf_le fun n => (hΨ n).measurable k).trans ?_
    exact hle _ _ fun n => (hΨ n).l1 k
  · simp_rw [hsq]
    refine (lintegral_liminf_le fun n => ((hΨ n).measurable k).pow_const 2).trans ?_
    exact hle _ _ fun n => (hΨ n).l2 k
  · have hlim' := (psi_tendsto hG hg hlim k ht ζ).eNorm
    change ‖psi g k t ζ‖ₑ ≤ _
    rw [← hlim'.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n => hdom n k t ht ζ)

/-- The four estimates (4.3) with constant `M` imply them with any larger constant. -/
theorem FourierBounds.mono {M M' : ℝ} {g : Gas} (h : FourierBounds M g) (hMM : M ≤ M') :
    FourierBounds M' g := by
  obtain ⟨Ψ, hΨ, hd⟩ := h
  exact ⟨Ψ, hΨ.mono hMM, hd⟩

/-- A signed class is stable under scaling by a non-negative constant. -/
theorem SignedClass.scale {C c : ℝ} {g : Gas} (hg : SignedClass C g) (hc : 0 ≤ c) :
    SignedClass (c * C) (scale c g) where
  borel := by
    have : Measurable (fun p : ℝ × Vel × Vel => g p.1 p.2.1 p.2.2) := hg.borel
    exact this.const_mul c
  periodic t x v k := by simp only [Torus.scale, hg.periodic t x v k]
  bound t ht x v := by
    simp only [Torus.scale, abs_mul, abs_of_nonneg hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg.bound t ht x v) hc

/-- The zero gas has Fourier bounds with any constant. -/
private theorem fourierBounds_zero (M : ℝ) :
    FourierBounds M (fun _ _ _ => 0) := by
  refine ⟨fun _ _ => 0, ⟨fun _ => measurable_const, fun _ _ => by simp,
    fun _ _ _ _ => by simp, fun _ => by simp, fun _ => by simp⟩, fun k t _ ζ => ?_⟩
  simp [coef, phi, xCoeff]

/-- The four estimates hold uniformly on the scaled signed iterates. -/
private theorem signedIter_fourierBounds : ∃ ε₃ : ℝ, 0 < ε₃ ∧ ε₃ ≤ ε₁ ∧ ∃ M : ℝ, 0 ≤ M ∧
    ∀ d : ℝ, 0 < d → d ≤ ε₃ →
      (∀ n, SignedClass (2 * d) (fSignedIter d n)) ∧
      (∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
        Tendsto (fun n => fSignedIter d n t x v) atTop (𝓝 (slabSol d t x v))) ∧
      ∀ n, FourierBounds M (scale d⁻¹ (fSignedIter d n)) := by
  obtain ⟨ε₂, hε₂, hε₂₁, hsig⟩ := signed_iteration
  obtain ⟨C₀, hC₀, hfree⟩ := free_fourierBounds
  obtain ⟨C, hC, hsrc⟩ := sourceMajorant_bounds
  set M := 2 * C₀ + 1 with hMdef
  have hMpos : 0 < M := by positivity
  refine ⟨min ε₂ (1 / ((C + 1) * M ^ 2)), lt_min hε₂ (by positivity),
    (min_le_left _ _).trans hε₂₁, M, hMpos.le, fun d hd hdε => ?_⟩
  obtain ⟨hcl, hconv⟩ := hsig d hd (hdε.trans (min_le_left _ _))
  refine ⟨hcl, hconv, fun n => ?_⟩
  induction n with
  | zero =>
    have : scale d⁻¹ (fSignedIter d 0) = fun _ _ _ => 0 := by
      funext t x v; simp [scale, fSignedIter, picard]
    rw [this]
    exact fourierBounds_zero M
  | succ n ih =>
    have hstep := signedMap_fourierBounds hC₀ hC hfree hsrc hd hMpos.le (hcl n) ih
    refine hstep.mono ?_
    have hd' : d ≤ 1 / ((C + 1) * M ^ 2) := hdε.trans (min_le_right _ _)
    have h1 : d * (C * M ^ 2) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hd'
      nlinarith [sq_nonneg M, mul_nonneg hd.le (sq_nonneg M)]
    linarith

/-- **The four estimates (4.3)** for the slab solution: for small amplitude
the moving-frame coefficients of `g = f/d` have a measurable majorant with
`Φ_k ≤ M b_k ⟨ζ⟩^{-6}`, `∫_ℓ Φ_k ≤ M c_k`, `‖Φ_k‖₁ ≤ M d_k`, `‖Φ_k‖₂ ≤ M e_k`,
with `M` independent of `d`. -/
theorem slab_fourierBounds : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ∃ M : ℝ, 0 ≤ M ∧
    ∀ d : ℝ, 0 < d → d ≤ ε → FourierBounds M (scale d⁻¹ (slabSol d)) := by
  obtain ⟨ε, hε, hε₁, M, hM, h⟩ := signedIter_fourierBounds
  refine ⟨ε, hε, hε₁, M, hM, fun d hd hdε => ?_⟩
  obtain ⟨hcl, hconv, hF⟩ := h d hd hdε
  obtain ⟨hb, -, -, hper, hbd⟩ := slabSol_spec hd (hdε.trans hε₁)
  have hsol : SignedClass (2 * d) (slabSol d) :=
    ⟨hb, hper, fun t ht x v => by
      rw [abs_of_nonneg (hbd t ht x v).1]; exact (hbd t ht x v).2.1⟩
  have hdi : 0 ≤ d⁻¹ := inv_nonneg.mpr hd.le
  refine fourierBounds_of_tendsto (fun n => (hcl n).scale hdi) (hsol.scale hdi)
    (fun t ht x v => ?_) hF
  exact (hconv t ht x v).const_mul d⁻¹

end BoltzmannBlowup.Torus
