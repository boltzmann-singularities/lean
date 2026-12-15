module

public import BoltzmannBlowup.Torus.Losses.SignInput
public import BoltzmannBlowup.Torus.Fourier.Inversion
public import BoltzmannBlowup.Torus.Fourier.LinesGeometry
public import BoltzmannBlowup.Torus.Fourier.LinesSequence
public import BoltzmannBlowup.Torus.Regularity.Signed
public import BoltzmannBlowup.Torus.Fourier.SignedSource
public import BoltzmannBlowup.Torus.Global.Bobylev
public import BoltzmannBlowup.Torus.Fourier.Endpoints

/-!
# The expansion of the leading coefficient

This file proves `eq:leading` (4.7) for the slab solution `f = slabSol d`:
in the moving frame,
`e^{-iτK_k·v} f_k(t,v) = d F_k(v) - d² ∑_{p+j=k} F_p(v) J_j(t,v) + O(d³ d_k + d² d_k n_k^{-3/10})`
with `F_p = amp(π²|p|², ·)` and `J_j = leadSignJ j` (`leadSign_expansion`).

Velocity Fourier inversion writes the left side as the inverse transform of
`ψ_k(t,·)`. By the fixed point property and Bobylev's formula `eq:bob` (4.1)
(`psi_signedMap`, `psi_source`), `ψ_k(t,ζ) = d ψ^fr_k(ζ) + ∫₀ᵗ (4.1)`. The free
part inverts to `d F_k(v)`. In the loss we replace both factors by their free
values. The inverse transform of the free loss is computed exactly by Fubini
and inversion of the free coefficients, which gives the sum. The gain is
bounded by its volume estimate (`leadSign_gain_volume`). The error of the
replacement is bounded by the `L¹` bound of the source majorant, the time
integral `∫₀² Ψ_j(-τK_j) ≲ d_j` of the density (`eq:time`) and `d * d ≲ d`
(`freqLines_conv`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Torus

/-! ### Measurability of the coefficients -/

/-- The coefficients of a Borel gas are jointly measurable in time and frequency. -/
private theorem leadSign_coef_measurable {g : Gas} (hg : BorelGas g) (p : Lattice) :
    Measurable (fun q : ℝ × Vel => coef g q.1 p q.2) := by
  have h1 : Measurable fun z : (ℝ × Vel) × Vel =>
      Complex.exp (-(2 * Real.pi * ⟪lat p, z.2⟫ : ℝ) * Complex.I) * (g z.1.1 z.2 z.1.2 : ℂ) := by
    refine Measurable.mul ?_ (Complex.measurable_ofReal.comp ?_)
    · exact (by fun_prop : Continuous fun z : (ℝ × Vel) × Vel =>
        Complex.exp (-(2 * Real.pi * ⟪lat p, z.2⟫ : ℝ) * Complex.I)).measurable
    · exact hg.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
  have h2 : StronglyMeasurable fun q : ℝ × Vel => xCoeff (g q.1) p q.2 :=
    h1.stronglyMeasurable.integral_prod_right' (ν := volume.restrict cell)
  have h3 : Measurable fun z : (ℝ × Vel) × Vel =>
      Complex.exp (-((⟪z.1.2, z.2⟫ : ℝ) : ℂ) * Complex.I) * xCoeff (g z.1.1) p z.2 := by
    refine Measurable.mul ?_ ?_
    · exact (by fun_prop : Continuous fun z : (ℝ × Vel) × Vel =>
        Complex.exp (-((⟪z.1.2, z.2⟫ : ℝ) : ℂ) * Complex.I)).measurable
    · exact h2.measurable.comp (measurable_fst.fst.prodMk measurable_snd)
  exact (h3.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- Measurability of `x ↦ φ_p(u(x), w(x))` for measurable `u, w`. -/
theorem leadSign_coef_comp {g : Gas} (hg : BorelGas g) (p : Lattice) {α : Type*} [MeasurableSpace α]
    {u : α → ℝ} {w : α → Vel} (hu : Measurable u) (hw : Measurable w) :
    Measurable fun x => coef g (u x) p (w x) := by
  have := (leadSign_coef_measurable hg p).comp (hu.prodMk hw)
  simp only [Function.comp_def] at this
  exact this

/-! ### Velocity Fourier inversion -/

/-- Velocity Fourier inversion of a spatial coefficient, in the normalisation
`η = 2πξ` and with an arbitrary shift `a` of the frequency. -/
private theorem leadSign_inversion {h : Vel → Vel → ℝ} (hc : Continuous fun z : Vel × Vel => h z.1 z.2)
    {A t : ℝ} (hb : SliceBound A t h) (p : Lattice) {G : Vel → ℝ≥0∞} (hG : Measurable G)
    (hGi : ∫⁻ ζ, G ζ ≠ ⊤) (c : Vel) (hdom : ∀ η, ‖phi h p η‖ₑ ≤ G (η - c)) (a v : Vel) :
    Integrable (fun ξ : Vel => phi h p ((2 * Real.pi) • ξ + a)) ∧
    ∫ ξ : Vel, Complex.exp (((⟪(2 * Real.pi) • ξ + a, v⟫ : ℝ) : ℂ) * Complex.I) *
      phi h p ((2 * Real.pi) • ξ + a) = xCoeff h p v := by
  set u : Vel → ℂ := fun v => xCoeff h p v with hu
  have hu_cont : Continuous u := xCoeff_continuous hc p
  have hu_int : Integrable u := by
    refine Integrable.mono' ((W_cell_integrable t).2.const_mul A)
      (xCoeff_measurable hb.measurable p).aestronglyMeasurable
      (Eventually.of_forall fun v => hb.xCoeff_norm_le p v)
  have hF : ∀ ξ, 𝓕 u ξ = phi h p ((2 * Real.pi) • ξ) := fun ξ => fourier_xCoeff h p ξ
  have hlint : ∫⁻ ξ, ‖𝓕 u ξ‖ₑ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun ξ => (hF ξ ▸ hdom _ : ‖𝓕 u ξ‖ₑ ≤ _))
    rw [lintegral_comp_two_pi_sub hG]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGi
  have hFu_int : Integrable (𝓕 u) :=
    ⟨(slice_fourier_continuous hu_int).aestronglyMeasurable, lt_top_iff_ne_top.mpr hlint⟩
  have hinv := hu_cont.fourierInv_fourier_eq hu_int hFu_int
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  set b : Vel := (2 * Real.pi)⁻¹ • a
  have hab : ∀ ξ : Vel, (2 * Real.pi) • ξ + a = (2 * Real.pi) • (ξ + b) := by
    intro ξ
    rw [smul_add, smul_smul, mul_inv_cancel₀ hπ, one_smul]
  refine ⟨?_, ?_⟩
  · have := hFu_int.comp_add_right b
    refine this.congr (Eventually.of_forall fun ξ => ?_)
    simp only [hF, hab]
  · have h2 : u v = ∫ ξ, Complex.exp (((⟪(2 * Real.pi) • ξ, v⟫ : ℝ) : ℂ) * Complex.I) *
        phi h p ((2 * Real.pi) • ξ) := by
      rw [← hinv, Real.fourierInv_eq']
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [hF, smul_eq_mul, real_inner_smul_left]
    rw [show xCoeff h p v = u v from rfl, h2]
    set F : Vel → ℂ := fun η => Complex.exp (((⟪η, v⟫ : ℝ) : ℂ) * Complex.I) * phi h p η
    change ∫ ξ, F ((2 * Real.pi) • ξ + a) = ∫ ξ, F ((2 * Real.pi) • ξ)
    simp_rw [hab]
    exact integral_add_right_eq_self (fun ξ => F ((2 * Real.pi) • ξ)) b

/-- The free solution with unit amplitude is continuous in phase. -/
private theorem leadSign_free_continuous (t : ℝ) : Continuous fun z : Vel × Vel => free 1 t z.1 z.2 := by
  have h := (datum_continuous 1).comp (f := fun z : Vel × Vel => (z.1 - t • z.2, z.2))
    (by fun_prop)
  exact h.congr fun z => rfl

/-- Bound for the inverse transform by the `L¹` norm. -/
private theorem leadSign_inv_enorm_le (Λ : Vel → ℂ) (a v : Vel) {G : Vel → ℝ≥0∞} (hG : Measurable G)
    (c : Vel) (hdom : ∀ ζ, ‖Λ ζ‖ₑ ≤ G (ζ - c)) :
    ‖∫ ξ : Vel, Complex.exp (((⟪(2 * Real.pi) • ξ + a, v⟫ : ℝ) : ℂ) * Complex.I) *
      Λ ((2 * Real.pi) • ξ + a)‖ₑ ≤
      ENNReal.ofReal (((2 * Real.pi) ^ 3)⁻¹) * ∫⁻ ζ, G ζ := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  calc ∫⁻ ξ, ‖Complex.exp (((⟪(2 * Real.pi) • ξ + a, v⟫ : ℝ) : ℂ) * Complex.I) *
        Λ ((2 * Real.pi) • ξ + a)‖ₑ
      ≤ ∫⁻ ξ, G ((2 * Real.pi) • ξ - (c - a)) := by
        refine lintegral_mono fun ξ => ?_
        rw [eNorm_mul, Complex.eNorm_exp_ofReal_mul_I, one_mul]
        refine (hdom _).trans (le_of_eq ?_)
        congr 1; abel
    _ = _ := lintegral_comp_two_pi_sub hG _

/-! ### The gain majorant -/

/-- The gain of (4.1) is bounded by the gain majorant. -/
private theorem leadSign_bobylevGain_enorm_le {F : ℝ → Lattice → Vel → ℂ} {Ψ : Lattice → Vel → ℝ≥0∞} {s : ℝ}
    (hF : ∀ p ζ, ‖F s p (ζ + τ s • Kf p)‖ₑ ≤ Ψ p ζ) (k : Lattice) (η : Vel) :
    ‖bobylevGain F k s η‖ₑ ≤ leadSignGainMaj Ψ k s η := by
  have hF' : ∀ p η, ‖F s p η‖ₑ ≤ Ψ p (η - τ s • Kf p) := fun p η => by
    simpa using hF p (η - τ s • Kf p)
  unfold bobylevGain leadSignGainMaj
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun p => ?_)
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun σ => ?_)
  rw [eNorm_mul]
  exact mul_le_mul' (hF' _ _) (hF' _ _)

private theorem leadSign_gainMaj_smul (c : ℝ≥0∞) (hc : c ≠ ⊤) (Ψ : Lattice → Vel → ℝ≥0∞) (k : Lattice)
    (s : ℝ) (η : Vel) :
    leadSignGainMaj (fun p ζ => c * Ψ p ζ) k s η = c ^ 2 * leadSignGainMaj Ψ k s η := by
  unfold leadSignGainMaj
  rw [← ENNReal.tsum_mul_left]
  congr 1
  funext p
  have : ∀ a b : ℝ≥0∞, c * a * (c * b) = c ^ 2 * (a * b) := fun a b => by ring
  simp_rw [this]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc)]

/-- Measurability of the gain majorant in the moving frame. -/
private theorem leadSign_gainMaj_measurable {Ψ : Lattice → Vel → ℝ≥0∞} (hΨ : ∀ k, Measurable (Ψ k))
    (k : Lattice) : Measurable (fun q : Vel × ℝ => leadSignGainMaj Ψ k q.2 (q.1 + τ q.2 • Kf k)) := by
  unfold leadSignGainMaj τ
  refine Measurable.tsum fun p => ?_
  have h2 : Measurable (fun r : (Vel × ℝ) × Metric.sphere (0 : Vel) 1 =>
      Ψ p (postV (r.1.1 + (1 - r.1.2) • Kf k) 0 r.2.val - (1 - r.1.2) • Kf p) *
      Ψ (k - p) (postW (r.1.1 + (1 - r.1.2) • Kf k) 0 r.2.val - (1 - r.1.2) • Kf (k - p))) := by
    refine ((hΨ p).comp ?_).mul ((hΨ (k - p)).comp ?_)
    · unfold postV; fun_prop
    · unfold postW; fun_prop
  exact h2.lintegral_prod_right'

/-! ### The time integral of the density -/

/-- `b_k ≤ 1`. -/
theorem leadSign_bk_le_one (k : Lattice) : bk k ≤ 1 := by
  unfold bk
  have h1 : nk k ^ (-3 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_nk k) (by norm_num)
  have h2 : Lk k ^ (-(9 / 10 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_lt_Lk k).le (by norm_num)
  have : 0 ≤ Lk k ^ (-(9 / 10 : ℝ)) := by have := Lk_pos k; positivity
  nlinarith

/-- A majorant bounded by `M b_p ⟨ζ⟩^{-6}` is bounded by `M b_p`. -/
theorem leadSign_sup_le {M : ℝ} {Ψ : Lattice → Vel → ℝ≥0∞} (hΨ : MajorantBounds M Ψ) (hM : 0 ≤ M)
    (k : Lattice) (x : Vel) : Ψ k x ≤ ENNReal.ofReal (M * bk k) := by
  refine (hΨ.sup k x).trans (ENNReal.ofReal_le_ofReal ?_)
  have := bk_pos k
  have h1 := freqLines_bracket_rpow_le_one x
  have h0 : 0 ≤ M * bk k := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h0]

/-- `∫₀² Ψ_j(-τK_j) ≲ M d_j` (4.7 of §4.3): the line bound for `j ≠ 0`, the
supremum bound for `j = 0`. -/
private theorem leadSign_loss_time : ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℝ) (Ψ : Lattice → Vel → ℝ≥0∞),
    0 ≤ M → MajorantBounds M Ψ → ∀ j : Lattice,
    ∫⁻ s in Icc (0 : ℝ) 2, Ψ j (-(τ s • Kf j)) ≤ ENNReal.ofReal (C * M * dk j) := by
  refine ⟨1 + 2 * (bk 0 / dk 0), by have := bk_pos 0; have := dk_pos 0; positivity, ?_⟩
  intro M Ψ hM hΨ j
  have hdj := dk_pos j
  have hb0 := bk_pos 0
  have hd0 := dk_pos 0
  by_cases hj : j = 0
  · subst hj
    calc ∫⁻ s in Icc (0 : ℝ) 2, Ψ 0 (-(τ s • Kf 0))
        ≤ ∫⁻ s in Icc (0 : ℝ) 2, ENNReal.ofReal (M * bk 0) :=
          lintegral_mono fun s => leadSign_sup_le hΨ hM 0 _
      _ = ENNReal.ofReal (M * bk 0 * 2) := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
          norm_num
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 : M * bk 0 * 2 = 2 * (bk 0 / dk 0) * M * dk 0 := by field_simp
          rw [h2]
          nlinarith [mul_nonneg hM hd0.le]
  · have hK := freqLines_nk_le_norm_Kf hj
    have hn := nk_pos j
    have hcj := ck_pos j
    calc ∫⁻ s in Icc (0 : ℝ) 2, Ψ j (-(τ s • Kf j))
        ≤ ∫⁻ s, Ψ j (-(Kf j) + s • Kf j) := by
          refine (lintegral_mono fun s => le_of_eq ?_).trans (setLIntegral_le_lintegral _ _)
          congr 1
          simp only [τ]
          module
      _ ≤ (ENNReal.ofReal ‖Kf j‖)⁻¹ * ENNReal.ofReal (M * ck j) := by
          rcases hM.lt_or_eq with hMp | hM0
          · exact freqLines_line_scale (hΨ.measurable j) (by
              rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity) (hΨ.line j) _ _
          · have h0 : ∀ x, Ψ j x = 0 := fun x => le_antisymm
              ((leadSign_sup_le hΨ hM j x).trans (by rw [← hM0, zero_mul, ENNReal.ofReal_zero]))
              (zero_le)
            simp only [h0, lintegral_zero, zero_le]
      _ = ENNReal.ofReal (M * ck j / ‖Kf j‖) := by
          rw [← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_mul (by positivity),
            div_eq_mul_inv, mul_comm]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : M * ck j / ‖Kf j‖ ≤ M * dk j := by
            rw [div_le_iff₀ (by linarith), dk, mul_div_assoc', div_mul_eq_mul_div,
              le_div_iff₀ hn]
            exact mul_le_mul_of_nonneg_left hK (by positivity)
          have : 0 ≤ 2 * (bk 0 / dk 0) * M * dk j := by positivity
          nlinarith

/-! ### The setting for the slab solution -/

/-- The data of §4.5 for the amplitude `d`: majorants `Ψ` of the coefficients
of `f/d` and `Ψ₀` of the free coefficients satisfying (4.3), and continuity. -/
structure LeadSignSetting (d M C₀ : ℝ) (Ψ Ψ₀ : Lattice → Vel → ℝ≥0∞) : Prop where
  /-- Positive amplitude. -/
  pos : 0 < d
  /-- Small amplitude. -/
  small : d ≤ ε₁
  /-- Non-negative constant. -/
  hM : 0 ≤ M
  /-- Non-negative free constant. -/
  hC₀ : 0 ≤ C₀
  /-- The four estimates for `Ψ`. -/
  maj : MajorantBounds M Ψ
  /-- `Ψ` majorises `f/d`. -/
  dom : Dominates (coef (scale d⁻¹ (slabSol d))) Ψ
  /-- The four estimates for `Ψ₀`. -/
  maj₀ : MajorantBounds C₀ Ψ₀
  /-- `Ψ₀` majorises the free solution. -/
  dom₀ : Dominates (coef (free 1)) Ψ₀
  /-- Continuity of the slab solution. -/
  cont : ContinuousOn (fun p : ℝ × Vel × Vel => slabSol d p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ)

namespace LeadSignSetting

variable {d M C₀ : ℝ} {Ψ Ψ₀ : Lattice → Vel → ℝ≥0∞}

private theorem signedClass (h : LeadSignSetting d M C₀ Ψ Ψ₀) : SignedClass (2 * d) (slabSol d) := by
  obtain ⟨hb, -, -, hper, hbd⟩ := slabSol_spec h.pos h.small
  exact ⟨hb, hper, fun t ht x v => by
    rw [abs_of_nonneg (hbd t ht x v).1]; exact (hbd t ht x v).2.1⟩

/-- The coefficients of `f` are majorised by `d Ψ`. -/
private theorem dom_f (h : LeadSignSetting d M C₀ Ψ Ψ₀) :
    Dominates (coef (slabSol d)) (fun p ζ => ENNReal.ofReal d * Ψ p ζ) := by
  intro p s hs ζ
  have : coef (slabSol d) s p (ζ + τ s • Kf p) =
      d * coef (scale d⁻¹ (slabSol d)) s p (ζ + τ s • Kf p) := by
    rw [coef_scale]
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast h.pos.ne'), one_mul]
  rw [this, eNorm_mul]
  refine mul_le_mul' (le_of_eq ?_) (h.dom p s hs ζ)
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h.pos.le]

/-- The fixed point and Bobylev's formula: `ψ_k(t) = d ψ^fr_k(t) + ∫₀ᵗ (4.1)`. -/
private theorem psi_eq (h : LeadSignSetting d M C₀ Ψ Ψ₀) (k : Lattice) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2)
    (ζ : Vel) : psi (slabSol d) k t ζ = d * psi (free 1) k t ζ +
      ∫ s in Icc 0 t, bobylevRhs (coef (slabSol d)) k s (ζ + τ s • Kf k) := by
  have hfix : signedMap d (slabSol d) = slabSol d := by
    rw [fourierSigned_signedMap_eq]; exact slabSol_signed_fixed h.pos h.small
  conv_lhs => rw [← hfix]
  rw [psi_signedMap h.signedClass d k ht, psi_source h.signedClass k ht]

/-- The time integral of (4.1) is majorised by `d²` times the source majorant. -/
private theorem source_le (h : LeadSignSetting d M C₀ Ψ Ψ₀) (k : Lattice) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 2) (ζ : Vel) :
    ∫⁻ s in Icc 0 t, ‖bobylevRhs (coef (slabSol d)) k s (ζ + τ s • Kf k)‖ₑ ≤
      ENNReal.ofReal d ^ 2 * sourceMajorant Ψ k ζ := by
  calc ∫⁻ s in Icc 0 t, ‖bobylevRhs (coef (slabSol d)) k s (ζ + τ s • Kf k)‖ₑ
      ≤ ∫⁻ s in Icc 0 t, bobylevMajorant (fun p ζ => ENNReal.ofReal d * Ψ p ζ) k s
          (ζ + τ s • Kf k) := by
        refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
        exact bobylevRhs_enorm_le (fun p ζ => h.dom_f p s ⟨hs.1, hs.2.trans ht.2⟩ ζ) k _
    _ ≤ ∫⁻ s in Icc 0 2, bobylevMajorant (fun p ζ => ENNReal.ofReal d * Ψ p ζ) k s
          (ζ + τ s • Kf k) := lintegral_mono_set (Icc_subset_Icc le_rfl ht.2)
    _ = ENNReal.ofReal d ^ 2 * sourceMajorant Ψ k ζ := by
        unfold sourceMajorant
        simp_rw [bobylevMajorant_smul _ ENNReal.ofReal_ne_top]
        exact lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

/-- The remainder `f_p - d f^fr_p` in the moving frame is `O(d²)` times the
source majorant. -/
private theorem rem_le (h : LeadSignSetting d M C₀ Ψ Ψ₀) (p : Lattice) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 2) (ζ : Vel) :
    ‖coef (slabSol d) s p (ζ + τ s • Kf p) - d * coef (free 1) s p (ζ + τ s • Kf p)‖ₑ ≤
      ENNReal.ofReal d ^ 2 * sourceMajorant Ψ p ζ := by
  have e := h.psi_eq p hs ζ
  have e' : coef (slabSol d) s p (ζ + τ s • Kf p) - d * coef (free 1) s p (ζ + τ s • Kf p) =
      ∫ u in Icc 0 s, bobylevRhs (coef (slabSol d)) p u (ζ + τ u • Kf p) := by
    change psi (slabSol d) p s ζ - d * psi (free 1) p s ζ = _
    rw [e]; ring
  rw [e']
  exact (eNorm_integral_le_lintegral_eNorm _).trans (h.source_le p hs ζ)

end LeadSignSetting

/-! ### Measurability of Bobylev's right side along the moving frame -/

/-- The time to focus `τ(t) = 1 - t` is measurable. -/
theorem leadSign_tau_measurable : Measurable τ := by
  unfold τ; fun_prop

/-- Measurability in time of the right side of (4.1) in the moving frame. -/
private theorem leadSign_bobylevRhs_measurable {g : Gas} (hg : BorelGas g) (k : Lattice) (ζ : Vel) :
    Measurable fun s => bobylevRhs (coef g) k s (ζ + τ s • Kf k) := by
  have hη : Measurable fun s : ℝ => ζ + τ s • Kf k :=
    measurable_const.add (leadSign_tau_measurable.smul_const _)
  unfold bobylevRhs bobylevGain bobylevLoss
  refine Measurable.sub (Measurable.tsum fun p => ?_) (Measurable.tsum fun p => ?_)
  · have hpv : Measurable fun r : ℝ × Metric.sphere (0 : Vel) 1 =>
        postV (ζ + τ r.1 • Kf k) 0 r.2.val := by
      unfold postV τ; fun_prop
    have hpw : Measurable fun r : ℝ × Metric.sphere (0 : Vel) 1 =>
        postW (ζ + τ r.1 • Kf k) 0 r.2.val := by
      unfold postW τ; fun_prop
    have h2 : Measurable fun r : ℝ × Metric.sphere (0 : Vel) 1 =>
        coef g r.1 p (postV (ζ + τ r.1 • Kf k) 0 r.2.val) *
          coef g r.1 (k - p) (postW (ζ + τ r.1 • Kf k) 0 r.2.val) :=
      (leadSign_coef_comp hg p measurable_fst hpv).mul
        (leadSign_coef_comp hg (k - p) measurable_fst hpw)
    exact (h2.stronglyMeasurable.integral_prod_right' (ν := scattering)).measurable
  · exact (leadSign_coef_comp hg p measurable_id hη).mul
      (leadSign_coef_comp hg (k - p) measurable_id measurable_const)

/-! ### The free loss -/

/-- The integrand of the free loss at moving-frame frequency `ζ`. -/
private def leadSign_Lint (k : Lattice) (s : ℝ) (ζ : Vel) : ℂ :=
  ∑' p, coef (free 1) s p (ζ + τ s • Kf k) * coef (free 1) s (k - p) 0

/-- The free loss `∫₀ᵗ ∑_{p+j=k} φ^fr_p(s, ζ+τ(s)K_k) φ^fr_j(s,0) ds`. -/
private def leadSign_Lfr (k : Lattice) (t : ℝ) (ζ : Vel) : ℂ := ∫ s in Icc 0 t, leadSign_Lint k s ζ

/-- One term of the free loss in the variables `(ξ, s)`, `ζ = 2πξ + a`. -/
private def leadSign_T (k : Lattice) (a : Vel) (p : Lattice) (q : Vel × ℝ) : ℂ :=
  coef (free 1) q.2 p ((2 * Real.pi) • q.1 + a + τ q.2 • Kf k) * coef (free 1) q.2 (k - p) 0

/-- The majorant of the error made by replacing both loss factors by their free
values: `∑_{p+j=k} (S_p(ζ+τK_j) Ψ_j(-τK_j) + Ψ₀_p(ζ+τK_j) S_j(-τK_j))`. -/
private def leadSign_errMaj (Ψ S Ψ₀ : Lattice → Vel → ℝ≥0∞) (k : Lattice) (s : ℝ) (ζ : Vel) : ℝ≥0∞ :=
  ∑' p, (S p (ζ + τ s • Kf (k - p)) * Ψ (k - p) (-(τ s • Kf (k - p))) +
    Ψ₀ p (ζ + τ s • Kf (k - p)) * S (k - p) (-(τ s • Kf (k - p))))

private theorem leadSign_errMaj_measurable {Ψ S Ψ₀ : Lattice → Vel → ℝ≥0∞} (hΨ : ∀ k, Measurable (Ψ k))
    (hS : ∀ k, Measurable (S k)) (hΨ₀ : ∀ k, Measurable (Ψ₀ k)) (k : Lattice) :
    Measurable fun q : Vel × ℝ => leadSign_errMaj Ψ S Ψ₀ k q.2 q.1 := by
  unfold leadSign_errMaj τ
  refine Measurable.tsum fun p => Measurable.add ?_ ?_
  · exact ((hS p).comp (by fun_prop)).mul ((hΨ (k - p)).comp (by fun_prop))
  · exact ((hΨ₀ p).comp (by fun_prop)).mul ((hS (k - p)).comp (by fun_prop))

/-- A bound on the extended norm gives the same bound on the norm. -/
theorem leadSign_norm_le_of_enorm {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : ‖z‖ₑ ≤ ENNReal.ofReal r) :
    ‖z‖ ≤ r := by
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff hr).mp h

private theorem leadSign_T_measurable (k : Lattice) (a : Vel) (p : Lattice) :
    Measurable (leadSign_T k a p) := by
  have hη : Measurable fun q : Vel × ℝ => (2 * Real.pi) • q.1 + a + τ q.2 • Kf k :=
    ((measurable_fst.const_smul (2 * Real.pi)).add_const a).add
      ((leadSign_tau_measurable.comp measurable_snd).smul_const _)
  exact (leadSign_coef_comp free_class.borel p measurable_snd hη).mul
    (leadSign_coef_comp free_class.borel (k - p) measurable_snd measurable_const)

namespace LeadSignSetting

variable {d M C₀ : ℝ} {Ψ Ψ₀ : Lattice → Vel → ℝ≥0∞}

/-- The free coefficients are bounded by the free majorant. -/
private theorem free_le (h : LeadSignSetting d M C₀ Ψ Ψ₀) (p : Lattice) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2)
    (η : Vel) : ‖coef (free 1) s p η‖ₑ ≤ Ψ₀ p (η - τ s • Kf p) := by
  simpa using h.dom₀ p s hs (η - τ s • Kf p)

private theorem free_le' (h : LeadSignSetting d M C₀ Ψ Ψ₀) (p : Lattice) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2)
    (η : Vel) : ‖coef (free 1) s p η‖ₑ ≤ ENNReal.ofReal C₀ :=
  (h.free_le p hs η).trans ((leadSign_sup_le h.maj₀ h.hC₀ p _).trans
    (ENNReal.ofReal_le_ofReal (by
      have := leadSign_bk_le_one p; have := bk_pos p
      nlinarith [h.hC₀])))

/-- The `L¹` norm of one free loss term on `ℝ³ × [0,t]`. -/
private theorem T_lintegral_le (h : LeadSignSetting d M C₀ Ψ Ψ₀) (k : Lattice) (a : Vel) (p : Lattice)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    ∫⁻ q, ‖leadSign_T k a p q‖ₑ ∂((volume : Measure Vel).prod (volume.restrict (Icc 0 t))) ≤
      ENNReal.ofReal (2 * ((2 * Real.pi) ^ 3)⁻¹ * C₀ * C₀ * dk p) := by
  have hm := (leadSign_T_measurable k a p).eNorm
  rw [lintegral_prod _ hm.aemeasurable]
  have hΨm := h.maj₀.measurable p
  have hle : ∀ ξ, ∫⁻ s in Icc 0 t, ‖leadSign_T k a p (ξ, s)‖ₑ ≤
      ∫⁻ s in Icc 0 t, Ψ₀ p ((2 * Real.pi) • ξ - (τ s • Kf p - a - τ s • Kf k)) *
        ENNReal.ofReal C₀ := by
    intro ξ
    refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
    have hs2 : s ∈ Icc (0 : ℝ) 2 := ⟨hs.1, hs.2.trans ht.2⟩
    unfold leadSign_T
    rw [eNorm_mul]
    refine mul_le_mul' ((h.free_le p hs2 _).trans (le_of_eq ?_)) (h.free_le' (k - p) hs2 _)
    congr 1; abel
  refine (lintegral_mono hle).trans ?_
  have hjm : Measurable (Function.uncurry fun (ξ : Vel) (s : ℝ) =>
      Ψ₀ p ((2 * Real.pi) • ξ - (τ s • Kf p - a - τ s • Kf k)) * ENNReal.ofReal C₀) := by
    refine Measurable.mul_const (hΨm.comp ?_) _
    exact (measurable_fst.const_smul (2 * Real.pi)).sub
      ((((leadSign_tau_measurable.comp measurable_snd).smul_const _).sub_const a).sub
        ((leadSign_tau_measurable.comp measurable_snd).smul_const _))
  rw [lintegral_lintegral_swap hjm.aemeasurable]
  calc ∫⁻ s in Icc 0 t, ∫⁻ ξ, Ψ₀ p ((2 * Real.pi) • ξ - (τ s • Kf p - a - τ s • Kf k)) *
        ENNReal.ofReal C₀
      = ∫⁻ s in Icc 0 t, ENNReal.ofReal (((2 * Real.pi) ^ 3)⁻¹) * (∫⁻ ζ, Ψ₀ p ζ) *
          ENNReal.ofReal C₀ := by
        refine lintegral_congr fun s => ?_
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_comp_two_pi_sub hΨm]
    _ ≤ ∫⁻ s in Icc 0 t, ENNReal.ofReal (((2 * Real.pi) ^ 3)⁻¹ * (C₀ * dk p) * C₀) := by
        refine lintegral_mono fun s => ?_
        have := dk_pos p; have := h.hC₀
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul' (mul_le_mul' le_rfl (h.maj₀.l1 p)) le_rfl
    _ = ENNReal.ofReal (((2 * Real.pi) ^ 3)⁻¹ * (C₀ * dk p) * C₀) * ENNReal.ofReal (t - 0) := by
        rw [setLIntegral_const, Real.volume_Icc]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by have := dk_pos p; have := h.hC₀; positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := dk_pos p; have := h.hC₀
        have h0 : 0 ≤ ((2 * Real.pi) ^ 3)⁻¹ * (C₀ * dk p) * C₀ := by positivity
        have : t - 0 ≤ 2 := by linarith [ht.2]
        nlinarith

private theorem T_summable (h : LeadSignSetting d M C₀ Ψ Ψ₀) (k : Lattice) (a : Vel) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 2) :
    ∑' p, ∫⁻ q, ‖leadSign_T k a p q‖ₑ ∂((volume : Measure Vel).prod (volume.restrict (Icc 0 t)))
      ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun p => h.T_lintegral_le k a p ht)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun p => by
    have := dk_pos p; have := h.hC₀; positivity)
    (freqLines_dk_summable.mul_left _)]
  exact ENNReal.ofReal_ne_top

/-- The inner velocity integral of one free loss term: inversion of the free
coefficient, `∫ e^{i⟨2πξ+a,v⟩} φ^fr_p(s, 2πξ+a+τK_k) dξ φ^fr_j(s,0) = F_p(v) e^{-iτK_j·v} φ^fr_j(s,0)`. -/
private theorem T_inner (h : LeadSignSetting d M C₀ Ψ Ψ₀) (k : Lattice) (a v : Vel) (p : Lattice)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) :
    ∫ ξ : Vel, Complex.exp (((⟪(2 * Real.pi) • ξ + a, v⟫ : ℝ) : ℂ) * Complex.I) *
      leadSign_T k a p (ξ, s) =
      (amp (Real.pi ^ 2 * ‖lat p‖ ^ 2) v : ℂ) *
        (Complex.exp (-((τ s * ⟪Kf (k - p), v⟫ : ℝ) : ℂ) * Complex.I) *
          coef (free 1) s (k - p) 0) := by
  set a' : Vel := a + τ s • Kf k
  have hinv := (leadSign_inversion (leadSign_free_continuous s) (free_class.slice hs) p
    (h.maj₀.measurable p) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.maj₀.l1 p))
    (τ s • Kf p) (fun η => h.free_le p hs η) a' v).2
  have he : ∀ ξ : Vel, Complex.exp (((⟪(2 * Real.pi) • ξ + a, v⟫ : ℝ) : ℂ) * Complex.I) *
      leadSign_T k a p (ξ, s) =
      (Complex.exp (-((τ s * ⟪Kf k, v⟫ : ℝ) : ℂ) * Complex.I) * coef (free 1) s (k - p) 0) *
      (Complex.exp (((⟪(2 * Real.pi) • ξ + a', v⟫ : ℝ) : ℂ) * Complex.I) *
        phi (free 1 s) p ((2 * Real.pi) • ξ + a')) := by
    intro ξ
    have h1 : (2 * Real.pi) • ξ + a + τ s • Kf k = (2 * Real.pi) • ξ + a' := by
      simp only [a', add_assoc]
    unfold leadSign_T
    simp only [h1]
    have h2 : Complex.exp (((⟪(2 * Real.pi) • ξ + a, v⟫ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-((τ s * ⟪Kf k, v⟫ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((⟪(2 * Real.pi) • ξ + a', v⟫ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [a', inner_add_left, inner_smul_left, RCLike.conj_to_real]
      push_cast
      ring
    rw [h2]
    change _ = _ * (_ * coef (free 1) s p ((2 * Real.pi) • ξ + a'))
    ring
  simp_rw [he]
  rw [integral_const_mul, hinv, fourierFree_xCoeff_free]
  have h3 : Complex.exp (-((τ s * ⟪Kf k, v⟫ : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((2 * Real.pi * ⟪lat p, τ s • v⟫ : ℝ) * Complex.I) =
      Complex.exp (-((τ s * ⟪Kf (k - p), v⟫ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    rw [freqLines_Kf_sub, inner_sub_left, Kf, Kf, inner_smul_left, inner_smul_left,
      real_inner_smul_right]
    simp only [RCLike.conj_to_real]
    push_cast
    ring
  rw [← h3]
  ring

/-- The inverse transform of the free loss is `∑_{p+j=k} F_p(v) J_j(t,v)` (Fubini). -/
private theorem Lfr_inv (h : LeadSignSetting d M C₀ Ψ Ψ₀) (k : Lattice) (a v : Vel) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 2) :
    Integrable (fun ξ : Vel => leadSign_Lfr k t ((2 * Real.pi) • ξ + a)) ∧
    ∫ ξ : Vel, Complex.exp (((⟪(2 * Real.pi) • ξ + a, v⟫ : ℝ) : ℂ) * Complex.I) *
      leadSign_Lfr k t ((2 * Real.pi) • ξ + a) =
      ∑' p, (amp (Real.pi ^ 2 * ‖lat p‖ ^ 2) v : ℂ) * leadSignJ (k - p) t v := by
  set μ := (volume : Measure Vel).prod (volume.restrict (Icc (0 : ℝ) t))
  have hTm := leadSign_T_measurable k a
  have hsum := h.T_summable k a ht
  have hGi : Integrable (fun q => ∑' p, leadSign_T k a p q) μ := by
    refine ⟨(Measurable.tsum hTm).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    calc ∫⁻ q, ‖∑' p, leadSign_T k a p q‖ₑ ∂μ ≤ ∫⁻ q, ∑' p, ‖leadSign_T k a p q‖ₑ ∂μ :=
          lintegral_mono fun q => eNorm_tsum_le_tsum_eNorm
      _ = ∑' p, ∫⁻ q, ‖leadSign_T k a p q‖ₑ ∂μ :=
          lintegral_tsum fun p => (hTm p).eNorm.aemeasurable
      _ < ⊤ := lt_top_iff_ne_top.mpr hsum
  have hLfr : ∀ ξ, leadSign_Lfr k t ((2 * Real.pi) • ξ + a) =
      ∫ s in Icc 0 t, ∑' p, leadSign_T k a p (ξ, s) := fun ξ => rfl
  refine ⟨?_, ?_⟩
  · simp_rw [hLfr]; exact hGi.integral_prod_left
  set e : Vel → ℂ := fun ξ => Complex.exp (((⟪(2 * Real.pi) • ξ + a, v⟫ : ℝ) : ℂ) * Complex.I)
    with he_def
  have he : ∀ ξ, ‖e ξ‖ₑ = 1 := fun ξ => Complex.eNorm_exp_ofReal_mul_I _
  have hem : Measurable e := by
    have : Continuous e := by simp only [he_def]; fun_prop
    exact this.measurable
  have hGe : Integrable (fun q : Vel × ℝ => e q.1 * ∑' p, leadSign_T k a p q) μ := by
    refine hGi.bdd_mul (c := 1) (hem.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    exact (Complex.norm_exp_ofReal_mul_I _).le
  have hTe : ∀ p, ∫⁻ q, ‖e q.1 * leadSign_T k a p q‖ₑ ∂μ = ∫⁻ q, ‖leadSign_T k a p q‖ₑ ∂μ := by
    intro p; congr 1; funext q; rw [eNorm_mul, he, one_mul]
  have hTi : ∀ p, Integrable (fun q : Vel × ℝ => e q.1 * leadSign_T k a p q) μ := by
    intro p
    refine ⟨((hem.comp measurable_fst).mul (hTm p)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, hTe p]
    exact lt_of_le_of_lt (le_tsum (fun p => ∫⁻ q, ‖leadSign_T k a p q‖ₑ ∂μ) p) (lt_top_iff_ne_top.mpr hsum)
  calc ∫ ξ, e ξ * leadSign_Lfr k t ((2 * Real.pi) • ξ + a)
      = ∫ ξ, ∫ s in Icc 0 t, e ξ * ∑' p, leadSign_T k a p (ξ, s) := by
        congr 1; funext ξ; rw [hLfr, ← integral_const_mul]
    _ = ∫ q, e q.1 * ∑' p, leadSign_T k a p q ∂μ := (integral_prod _ hGe).symm
    _ = ∫ q, ∑' p, e q.1 * leadSign_T k a p q ∂μ := by
        congr 1; funext q; rw [tsum_mul_left]
    _ = ∑' p, ∫ q, e q.1 * leadSign_T k a p q ∂μ := by
        refine integral_tsum (fun p => (hTi p).aestronglyMeasurable) ?_
        simp_rw [hTe]; exact hsum
    _ = ∑' p, ∫ s in Icc 0 t, ∫ ξ, e ξ * leadSign_T k a p (ξ, s) := by
        congr 1; funext p; exact integral_prod_symm _ (hTi p)
    _ = ∑' p, ∫ s in Icc 0 t, (amp (Real.pi ^ 2 * ‖lat p‖ ^ 2) v : ℂ) *
          (Complex.exp (-((τ s * ⟪Kf (k - p), v⟫ : ℝ) : ℂ) * Complex.I) *
            coef (free 1) s (k - p) 0) := by
        congr 1; funext p
        exact setIntegral_congr_fun measurableSet_Icc fun s hs =>
          h.T_inner k a v p ⟨hs.1, hs.2.trans ht.2⟩
    _ = _ := by
        congr 1; funext p; rw [integral_const_mul]; rfl

/-- Real form of the supremum bound for `f`. -/
private theorem f_norm_le (h : LeadSignSetting d M C₀ Ψ Ψ₀) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) (p : Lattice)
    (η : Vel) : ‖coef (slabSol d) s p η‖ ≤ (d * M) * bk p := by
  refine leadSign_norm_le_of_enorm (by have := bk_pos p; have := h.hM; have := h.pos; positivity) ?_
  have := h.dom_f p s hs (η - τ s • Kf p)
  rw [sub_add_cancel] at this
  refine this.trans ?_
  rw [mul_assoc, ENNReal.ofReal_mul h.pos.le]
  exact mul_le_mul' le_rfl (leadSign_sup_le h.maj h.hM p _)

/-- Real form of the supremum bound for the free solution. -/
private theorem free_norm_le (h : LeadSignSetting d M C₀ Ψ Ψ₀) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2)
    (p : Lattice) (η : Vel) : ‖coef (free 1) s p η‖ ≤ C₀ * bk p :=
  leadSign_norm_le_of_enorm (by have := bk_pos p; have := h.hC₀; positivity)
    ((h.free_le p hs η).trans (leadSign_sup_le h.maj₀ h.hC₀ p _))

private theorem shift_eq (ζ : Vel) (s : ℝ) (k p : Lattice) :
    ζ + τ s • Kf k = (ζ + τ s • Kf (k - p)) + τ s • Kf p := by
  rw [freqLines_Kf_sub, smul_sub]; abel

/-- The error of the free loss: `‖loss - d² loss^fr‖ ≤ d³ errMaj`. -/
private theorem loss_err (h : LeadSignSetting d M C₀ Ψ Ψ₀) (k : Lattice) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 2) (ζ : Vel) :
    ‖bobylevLoss (coef (slabSol d)) k s (ζ + τ s • Kf k) - d ^ 2 * leadSign_Lint k s ζ‖ₑ ≤
      ENNReal.ofReal d ^ 3 * leadSign_errMaj Ψ (sourceMajorant Ψ) Ψ₀ k s ζ := by
  set η := ζ + τ s • Kf k
  set c : Lattice → Vel → ℂ := fun p ξ => coef (slabSol d) s p ξ
  set F : Lattice → Vel → ℂ := fun p ξ => coef (free 1) s p ξ
  have hs1 : Summable fun p => c p η * c (k - p) 0 :=
    bobylev_loss_summable (F := coef (slabSol d)) (u := s) (fun p ξ => h.f_norm_le hs p ξ)
  have hs2 : Summable fun p => F p η * F (k - p) 0 :=
    bobylev_loss_summable (F := coef (free 1)) (u := s) (fun p ξ => h.free_norm_le hs p ξ)
  have he : bobylevLoss (coef (slabSol d)) k s η - d ^ 2 * leadSign_Lint k s ζ =
      ∑' p, (c p η * c (k - p) 0 - d ^ 2 * (F p η * F (k - p) 0)) := by
    unfold bobylevLoss leadSign_Lint
    rw [← tsum_mul_left, ← hs1.tsum_sub (hs2.mul_left _)]
  rw [he]
  refine eNorm_tsum_le_tsum_eNorm.trans ?_
  unfold leadSign_errMaj
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun p => ?_
  have hd : ‖((d : ℝ) : ℂ)‖ₑ = ENNReal.ofReal d := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h.pos.le]
  have e1 : c p η * c (k - p) 0 - d ^ 2 * (F p η * F (k - p) 0) =
      (c p η - d * F p η) * c (k - p) 0 + d * F p η * (c (k - p) 0 - d * F (k - p) 0) := by ring
  rw [e1]
  have h0 : (0 : Vel) = -(τ s • Kf (k - p)) + τ s • Kf (k - p) := by abel
  have hη := shift_eq ζ s k p
  have r1 : ‖c p η - d * F p η‖ₑ ≤
      ENNReal.ofReal d ^ 2 * sourceMajorant Ψ p (ζ + τ s • Kf (k - p)) := by
    simp only [c, F, η]; rw [hη]; exact h.rem_le p hs _
  have r2 : ‖c (k - p) 0‖ₑ ≤ ENNReal.ofReal d * Ψ (k - p) (-(τ s • Kf (k - p))) := by
    simp only [c]; rw [h0]; exact h.dom_f (k - p) s hs _
  have r3 : ‖F p η‖ₑ ≤ Ψ₀ p (ζ + τ s • Kf (k - p)) := by
    simp only [F, η]; rw [hη]; exact h.dom₀ p s hs _
  have r4 : ‖c (k - p) 0 - d * F (k - p) 0‖ₑ ≤
      ENNReal.ofReal d ^ 2 * sourceMajorant Ψ (k - p) (-(τ s • Kf (k - p))) := by
    simp only [c, F]; rw [h0]; exact h.rem_le (k - p) hs _
  refine (eNorm_add_le _ _).trans ?_
  rw [eNorm_mul, eNorm_mul, eNorm_mul, hd]
  calc ‖c p η - d * F p η‖ₑ * ‖c (k - p) 0‖ₑ +
        ENNReal.ofReal d * ‖F p η‖ₑ * ‖c (k - p) 0 - d * F (k - p) 0‖ₑ
      ≤ (ENNReal.ofReal d ^ 2 * sourceMajorant Ψ p (ζ + τ s • Kf (k - p))) *
          (ENNReal.ofReal d * Ψ (k - p) (-(τ s • Kf (k - p)))) +
        ENNReal.ofReal d * Ψ₀ p (ζ + τ s • Kf (k - p)) *
          (ENNReal.ofReal d ^ 2 * sourceMajorant Ψ (k - p) (-(τ s • Kf (k - p)))) := by
        gcongr
    _ = _ := by ring

/-- The pointwise majorant of the remainder: gain plus loss error. -/
private theorem rhs_err (h : LeadSignSetting d M C₀ Ψ Ψ₀) (k : Lattice) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 2) (ζ : Vel) :
    ‖bobylevRhs (coef (slabSol d)) k s (ζ + τ s • Kf k) + d ^ 2 * leadSign_Lint k s ζ‖ₑ ≤
      ENNReal.ofReal d ^ 2 * leadSignGainMaj Ψ k s (ζ + τ s • Kf k) +
        ENNReal.ofReal d ^ 3 * leadSign_errMaj Ψ (sourceMajorant Ψ) Ψ₀ k s ζ := by
  have e : bobylevRhs (coef (slabSol d)) k s (ζ + τ s • Kf k) + d ^ 2 * leadSign_Lint k s ζ =
      bobylevGain (coef (slabSol d)) k s (ζ + τ s • Kf k) -
        (bobylevLoss (coef (slabSol d)) k s (ζ + τ s • Kf k) - d ^ 2 * leadSign_Lint k s ζ) := by
    unfold bobylevRhs; ring
  rw [e]
  refine eNorm_sub_le.trans (add_le_add ?_ (h.loss_err k hs ζ))
  rw [← leadSign_gainMaj_smul _ ENNReal.ofReal_ne_top]
  exact leadSign_bobylevGain_enorm_le (fun p ζ => h.dom_f p s hs ζ) k _

/-- The remainder `Q = ψ_k(t) - d ψ^fr_k(t) + d² L^fr_k(t)` is majorised by the
gain and the loss error. -/
private theorem Q_le (h : LeadSignSetting d M C₀ Ψ Ψ₀) (k : Lattice) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2)
    (ζ : Vel) :
    ‖psi (slabSol d) k t ζ - d * psi (free 1) k t ζ + d ^ 2 * leadSign_Lfr k t ζ‖ₑ ≤
      ∫⁻ s in Icc (0 : ℝ) 2, (ENNReal.ofReal d ^ 2 * leadSignGainMaj Ψ k s (ζ + τ s • Kf k) +
        ENNReal.ofReal d ^ 3 * leadSign_errMaj Ψ (sourceMajorant Ψ) Ψ₀ k s ζ) := by
  obtain ⟨Cs, hCs, hsrc⟩ := sourceMajorant_bounds
  have hSb := hsrc M Ψ h.hM h.maj
  have hη : Measurable fun s : ℝ => ζ + τ s • Kf k :=
    measurable_const.add (leadSign_tau_measurable.smul_const _)
  have hi1 : IntegrableOn (fun s => bobylevRhs (coef (slabSol d)) k s (ζ + τ s • Kf k)) (Icc 0 t) := by
    refine ⟨(leadSign_bobylevRhs_measurable h.signedClass.borel k ζ).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (h.source_le k ht ζ) (ENNReal.mul_lt_top
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) (lt_of_le_of_lt (hSb.sup k ζ) ENNReal.ofReal_lt_top))
  have hi2 : IntegrableOn (fun s => leadSign_Lint k s ζ) (Icc 0 t) := by
    have hm : Measurable fun s => leadSign_Lint k s ζ := by
      unfold leadSign_Lint
      exact Measurable.tsum fun p => (leadSign_coef_comp free_class.borel p measurable_id hη).mul
        (leadSign_coef_comp free_class.borel (k - p) measurable_id measurable_const)
    refine Measure.integrableOn_of_bounded (M := ∑' p, C₀ ^ 2 * (bk p * bk (k - p)))
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) hm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun s hs => ?_)
    have hs2 : s ∈ Icc (0 : ℝ) 2 := ⟨hs.1, hs.2.trans ht.2⟩
    unfold leadSign_Lint
    refine tsum_of_norm_bounded ((bobylev_summable_conv k).mul_left (C₀ ^ 2)).hasSum fun p => ?_
    rw [norm_mul]
    have h1 := h.free_norm_le hs2 p (ζ + τ s • Kf k)
    have h2 := h.free_norm_le hs2 (k - p) 0
    calc ‖coef (free 1) s p (ζ + τ s • Kf k)‖ * ‖coef (free 1) s (k - p) 0‖
        ≤ (C₀ * bk p) * (C₀ * bk (k - p)) :=
          mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = C₀ ^ 2 * (bk p * bk (k - p)) := by ring
  rw [h.psi_eq k ht ζ]
  have e : (d * psi (free 1) k t ζ + ∫ s in Icc 0 t, bobylevRhs (coef (slabSol d)) k s (ζ + τ s • Kf k))
      - d * psi (free 1) k t ζ + d ^ 2 * leadSign_Lfr k t ζ =
      ∫ s in Icc 0 t, (bobylevRhs (coef (slabSol d)) k s (ζ + τ s • Kf k) +
        d ^ 2 * leadSign_Lint k s ζ) := by
    rw [integral_add hi1 (hi2.const_mul _), integral_const_mul, leadSign_Lfr]; ring
  rw [e]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  refine le_trans ?_ (lintegral_mono_set (Icc_subset_Icc le_rfl ht.2))
  exact setLIntegral_mono' measurableSet_Icc fun s hs =>
    h.rhs_err k ⟨hs.1, hs.2.trans ht.2⟩ ζ

end LeadSignSetting

/-! ### Integrated error bounds -/

/-- Velocity Fourier inversion in the moving frame:
`∫ e^{i⟨2πξ+a,v⟩} φ(2πξ+a+c) dξ = e^{-i⟨c,v⟩} f_p(v)`. -/
private theorem leadSign_inversion_frame {h : Vel → Vel → ℝ}
    (hc : Continuous fun z : Vel × Vel => h z.1 z.2) {A t : ℝ} (hb : SliceBound A t h)
    (p : Lattice) {G : Vel → ℝ≥0∞} (hG : Measurable G) (hGi : ∫⁻ ζ, G ζ ≠ ⊤) (c₀ : Vel)
    (hdom : ∀ η, ‖phi h p η‖ₑ ≤ G (η - c₀)) (a c v : Vel) :
    Integrable (fun ξ : Vel => phi h p ((2 * Real.pi) • ξ + a + c)) ∧
    ∫ ξ : Vel, Complex.exp (((⟪(2 * Real.pi) • ξ + a, v⟫ : ℝ) : ℂ) * Complex.I) *
      phi h p ((2 * Real.pi) • ξ + a + c) =
      Complex.exp (-((⟪c, v⟫ : ℝ) : ℂ) * Complex.I) * xCoeff h p v := by
  obtain ⟨hi, he⟩ := leadSign_inversion hc hb p hG hGi c₀ hdom (a + c) v
  simp_rw [← add_assoc] at hi he
  refine ⟨hi, ?_⟩
  rw [← he, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [inner_add_left (x := (2 * Real.pi) • ξ + a)]
  push_cast; ring

/-- One term of the integrated error: `∫∫ U(ζ+τw) V(-τw) = ‖U‖₁ ∫ V(-τw)`. -/
private theorem leadSign_term_lintegral {U V : Vel → ℝ≥0∞} (hU : Measurable U) (hV : Measurable V)
    (w : Vel) :
    ∫⁻ ζ, ∫⁻ s in Icc (0 : ℝ) 2, U (ζ + τ s • w) * V (-(τ s • w)) =
      (∫⁻ ζ, U ζ) * ∫⁻ s in Icc (0 : ℝ) 2, V (-(τ s • w)) := by
  have hm : Measurable (Function.uncurry fun (ζ : Vel) (s : ℝ) =>
      U (ζ + τ s • w) * V (-(τ s • w))) := by
    unfold τ
    exact (hU.comp (by fun_prop)).mul (hV.comp (by fun_prop))
  have hVm : Measurable fun s : ℝ => V (-(τ s • w)) := by
    unfold τ; exact hV.comp (by fun_prop)
  rw [lintegral_lintegral_swap hm.aemeasurable, ← lintegral_const_mul _ hVm]
  refine lintegral_congr fun s => ?_
  rw [lintegral_mul_const (f := fun ζ => U (ζ + τ s • w)) _
    (hU.comp (measurable_id.add_const _)), lintegral_add_right_eq_self (fun ζ => U ζ) (τ s • w)]

/-- The integrated loss error: `∫∫ errMaj ≤ K ∑_{p+j=k} d_p d_j`. -/
private theorem leadSign_err_lintegral {Ψ S Ψ₀ : Lattice → Vel → ℝ≥0∞} {M₁ M₂ M₃ Ct : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hCt : 0 ≤ Ct)
    (hΨ : MajorantBounds M₁ Ψ) (hS : MajorantBounds M₂ S) (hΨ₀ : MajorantBounds M₃ Ψ₀)
    (htime : ∀ (M : ℝ) (Φ : Lattice → Vel → ℝ≥0∞), 0 ≤ M → MajorantBounds M Φ → ∀ j,
      ∫⁻ s in Icc (0 : ℝ) 2, Φ j (-(τ s • Kf j)) ≤ ENNReal.ofReal (Ct * M * dk j))
    (k : Lattice) (hsum : Summable fun p => dk p * dk (k - p)) :
    ∫⁻ ζ, ∫⁻ s in Icc (0 : ℝ) 2, leadSign_errMaj Ψ S Ψ₀ k s ζ ≤
      ENNReal.ofReal ((M₂ * (Ct * M₁) + M₃ * (Ct * M₂)) * ∑' p, dk p * dk (k - p)) := by
  set A : Lattice → Vel × ℝ → ℝ≥0∞ := fun p q =>
    S p (q.1 + τ q.2 • Kf (k - p)) * Ψ (k - p) (-(τ q.2 • Kf (k - p)))
  set B : Lattice → Vel × ℝ → ℝ≥0∞ := fun p q =>
    Ψ₀ p (q.1 + τ q.2 • Kf (k - p)) * S (k - p) (-(τ q.2 • Kf (k - p)))
  have hA : ∀ p, Measurable (A p) := fun p => by
    simp only [A]; unfold τ
    exact ((hS.measurable p).comp (by fun_prop)).mul ((hΨ.measurable (k - p)).comp (by fun_prop))
  have hB : ∀ p, Measurable (B p) := fun p => by
    simp only [B]; unfold τ
    exact ((hΨ₀.measurable p).comp (by fun_prop)).mul ((hS.measurable (k - p)).comp (by fun_prop))
  have hAs : ∀ p ζ, Measurable fun s : ℝ => A p (ζ, s) := fun p ζ =>
    (hA p).comp (measurable_const.prodMk measurable_id)
  have hBs : ∀ p ζ, Measurable fun s : ℝ => B p (ζ, s) := fun p ζ =>
    (hB p).comp (measurable_const.prodMk measurable_id)
  have hAζ : ∀ p, Measurable fun ζ : Vel => ∫⁻ s in Icc (0 : ℝ) 2, A p (ζ, s) := fun p =>
    (hA p).lintegral_prod_right'
  have hBζ : ∀ p, Measurable fun ζ : Vel => ∫⁻ s in Icc (0 : ℝ) 2, B p (ζ, s) := fun p =>
    (hB p).lintegral_prod_right'
  have e1 : ∀ ζ, ∫⁻ s in Icc (0 : ℝ) 2, leadSign_errMaj Ψ S Ψ₀ k s ζ =
      ∑' p, ((∫⁻ s in Icc (0 : ℝ) 2, A p (ζ, s)) + ∫⁻ s in Icc (0 : ℝ) 2, B p (ζ, s)) := by
    intro ζ
    unfold leadSign_errMaj
    have := lintegral_tsum (μ := volume.restrict (Icc (0 : ℝ) 2))
      (f := fun p s => A p (ζ, s) + B p (ζ, s)) fun p => ((hAs p ζ).add (hBs p ζ)).aemeasurable
    exact this.trans (tsum_congr fun p => lintegral_add_left (hAs p ζ) _)
  simp_rw [e1]
  refine (le_of_eq (lintegral_tsum (μ := volume)
    (f := fun p ζ => (∫⁻ s in Icc (0 : ℝ) 2, A p (ζ, s)) + ∫⁻ s in Icc (0 : ℝ) 2, B p (ζ, s))
    fun p => ((hAζ p).add (hBζ p)).aemeasurable)).trans ?_
  have hb : ∀ p, ∫⁻ ζ, ((∫⁻ s in Icc (0 : ℝ) 2, A p (ζ, s)) + ∫⁻ s in Icc (0 : ℝ) 2, B p (ζ, s)) ≤
      ENNReal.ofReal ((M₂ * (Ct * M₁) + M₃ * (Ct * M₂)) * (dk p * dk (k - p))) := by
    intro p
    have hp := dk_pos p; have hj := dk_pos (k - p)
    rw [lintegral_add_left (hAζ p)]
    simp only [A, B]
    rw [leadSign_term_lintegral (hS.measurable p) (hΨ.measurable (k - p)),
      leadSign_term_lintegral (hΨ₀.measurable p) (hS.measurable (k - p))]
    calc (∫⁻ ζ, S p ζ) * (∫⁻ s in Icc (0 : ℝ) 2, Ψ (k - p) (-(τ s • Kf (k - p)))) +
          (∫⁻ ζ, Ψ₀ p ζ) * ∫⁻ s in Icc (0 : ℝ) 2, S (k - p) (-(τ s • Kf (k - p)))
        ≤ ENNReal.ofReal (M₂ * dk p) * ENNReal.ofReal (Ct * M₁ * dk (k - p)) +
          ENNReal.ofReal (M₃ * dk p) * ENNReal.ofReal (Ct * M₂ * dk (k - p)) := by
          gcongr
          · exact hS.l1 p
          · exact htime M₁ Ψ hM₁ hΨ (k - p)
          · exact hΨ₀.l1 p
          · exact htime M₂ S hM₂ hS (k - p)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  refine (tsum_le_tsum hb).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun p => by
      have := dk_pos p; have := dk_pos (k - p); positivity) (hsum.mul_left _), tsum_mul_left]

/-- **The expansion (4.7)**: in the moving frame
`e^{-iτK_k·v} f_k(t,v) = d F_k(v) - d² ∑_{p+j=k} F_p(v) J_j(t,v) + O(d²(d + n_k^{-3/10}) d_k)`
with `F_p = amp(π²|p|², ·)`. -/
theorem leadSign_expansion : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℝ, 0 < d → d ≤ ε →
    ∀ t ∈ Icc (0 : ℝ) 2, ∀ (k : Lattice) (v : Vel),
      ‖Complex.exp (-(2 * Real.pi * ((1 - t) * ⟪lat k, v⟫) : ℝ) * Complex.I) *
          xCoeff (slabSol d t) k v - d * amp (Real.pi ^ 2 * ‖lat k‖ ^ 2) v +
        d ^ 2 * ∑' p, (amp (Real.pi ^ 2 * ‖lat p‖ ^ 2) v : ℂ) * leadSignJ (k - p) t v‖ ≤
      C * d ^ 2 * (d + nk k ^ (-(3 / 10 : ℝ))) * dk k := by
  obtain ⟨εF, hεF, hεF₁, M, hM, hF⟩ := slab_fourierBounds
  obtain ⟨εC, hεC, -, hcont⟩ := slab_continuousOn_exists
  obtain ⟨C₀, hC₀, Ψ₀, hΨ₀, hdom₀⟩ := free_fourierBounds
  obtain ⟨Cs, hCs, hsrc⟩ := sourceMajorant_bounds
  obtain ⟨CG, hCG, hgain⟩ := leadSign_gain_volume
  obtain ⟨Ct, hCt, htime⟩ := leadSign_loss_time
  set Cq : ℝ := 2 ^ ((11 / 2 : ℝ) + 67 / 80) with hCq
  set Ds : ℝ := ∑' p, dk p
  have hDs : 0 ≤ Ds := tsum_nonneg fun p => (dk_pos p).le
  set K : ℝ := Cs * M ^ 2 * (Ct * M) + C₀ * (Ct * (Cs * M ^ 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hCq0 : 0 ≤ Cq := by positivity
  refine ⟨min εF εC, lt_min hεF hεC, (min_le_left _ _).trans hεF₁,
    CG * M ^ 2 + K * (Cq * (2 * Ds)), by positivity, fun d hd hdε t ht k v => ?_⟩
  obtain ⟨Ψ, hΨ, hdom⟩ := hF d hd (hdε.trans (min_le_left _ _))
  have h : LeadSignSetting d M C₀ Ψ Ψ₀ := ⟨hd, (hdε.trans (min_le_left _ _)).trans hεF₁, hM, hC₀,
    hΨ, hdom, hΨ₀, hdom₀, hcont d hd (hdε.trans (min_le_right _ _))⟩
  have hd1 : d ≤ ε₁ := (hdε.trans (min_le_left _ _)).trans hεF₁
  -- inversion for `f(t)` and for the free solution
  have hfc : Continuous (fun z : Vel × Vel => slabSol d t z.1 z.2) :=
    h.cont.comp_continuous (f := fun z : Vel × Vel => (t, z.1, z.2)) (by fun_prop)
      (fun z => ⟨ht, mem_univ _⟩)
  have hdomf : ∀ η, ‖phi (slabSol d t) k η‖ₑ ≤ ENNReal.ofReal d * Ψ k (η - τ t • Kf k) := by
    intro η
    have := h.dom_f k t ht (η - τ t • Kf k)
    rwa [sub_add_cancel] at this
  have hGi : ∫⁻ ζ, ENNReal.ofReal d * Ψ k ζ ≠ ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hΨ.l1 k))
  obtain ⟨hPi, hP⟩ := leadSign_inversion_frame hfc (h.signedClass.slice ht) k
    ((hΨ.measurable k).const_mul _) hGi (τ t • Kf k) hdomf 0 (τ t • Kf k) v
  obtain ⟨hAi, hA⟩ := leadSign_inversion_frame (leadSign_free_continuous t) (free_class.slice ht) k
    (hΨ₀.measurable k) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hΨ₀.l1 k)) (τ t • Kf k)
    (fun η => h.free_le k ht η) 0 (τ t • Kf k) v
  obtain ⟨hLi, hL⟩ := h.Lfr_inv k 0 v ht
  set e : Vel → ℂ := fun ξ => Complex.exp (((⟪(2 * Real.pi) • ξ + 0, v⟫ : ℝ) : ℂ) * Complex.I)
    with he_def
  have he1 : ∀ᵐ ξ ∂(volume : Measure Vel), ‖e ξ‖ ≤ 1 :=
    ae_of_all _ fun ξ => (Complex.norm_exp_ofReal_mul_I _).le
  have hem : AEStronglyMeasurable e volume := by
    have : Continuous e := by simp only [he_def]; fun_prop
    exact this.aestronglyMeasurable
  have hpref : Complex.exp (-(2 * Real.pi * ((1 - t) * ⟪lat k, v⟫) : ℝ) * Complex.I) =
      Complex.exp (-((⟪τ t • Kf k, v⟫ : ℝ) : ℂ) * Complex.I) := by
    congr 1
    rw [real_inner_smul_left, Kf, real_inner_smul_left, τ]
    push_cast; ring
  have hamp : ((amp (Real.pi ^ 2 * ‖lat k‖ ^ 2) v : ℝ) : ℂ) =
      Complex.exp (-((⟪τ t • Kf k, v⟫ : ℝ) : ℂ) * Complex.I) * xCoeff (free 1 t) k v := by
    rw [fourierFree_xCoeff_free, mul_left_comm, ← Complex.exp_add]
    have : -((⟪τ t • Kf k, v⟫ : ℝ) : ℂ) * Complex.I +
        ((2 * Real.pi * ⟪lat k, τ t • v⟫ : ℝ) : ℂ) * Complex.I = 0 := by
      rw [real_inner_smul_left, Kf, real_inner_smul_left, real_inner_smul_right]
      push_cast; ring
    rw [this, Complex.exp_zero, mul_one]
  -- the three pieces
  set P : Vel → ℂ := fun ξ => phi (slabSol d t) k ((2 * Real.pi) • ξ + 0 + τ t • Kf k)
  set A : Vel → ℂ := fun ξ => phi (free 1 t) k ((2 * Real.pi) • ξ + 0 + τ t • Kf k)
  set L : Vel → ℂ := fun ξ => leadSign_Lfr k t ((2 * Real.pi) • ξ + 0)
  have i1 : Integrable (fun ξ => e ξ * P ξ) := hPi.bdd_mul hem he1
  have i2 : Integrable (fun ξ => e ξ * A ξ) := hAi.bdd_mul hem he1
  have i3 : Integrable (fun ξ => e ξ * L ξ) := hLi.bdd_mul hem he1
  have hkey : Complex.exp (-(2 * Real.pi * ((1 - t) * ⟪lat k, v⟫) : ℝ) * Complex.I) *
          xCoeff (slabSol d t) k v - d * amp (Real.pi ^ 2 * ‖lat k‖ ^ 2) v +
        d ^ 2 * ∑' p, (amp (Real.pi ^ 2 * ‖lat p‖ ^ 2) v : ℂ) * leadSignJ (k - p) t v =
      ∫ ξ, e ξ * (P ξ - d * A ξ + d ^ 2 * L ξ) := by
    have hsplit : ∫ ξ, e ξ * (P ξ - d * A ξ + d ^ 2 * L ξ) =
        (∫ ξ, e ξ * P ξ) - d * (∫ ξ, e ξ * A ξ) + d ^ 2 * ∫ ξ, e ξ * L ξ := by
      have hfe : ∀ ξ, e ξ * (P ξ - d * A ξ + d ^ 2 * L ξ) =
          (e ξ * P ξ - d * (e ξ * A ξ)) + d ^ 2 * (e ξ * L ξ) := fun ξ => by ring
      simp_rw [hfe]
      rw [integral_add (f := fun ξ => e ξ * P ξ - d * (e ξ * A ξ))
        (g := fun ξ => (d : ℂ) ^ 2 * (e ξ * L ξ)) (i1.sub (i2.const_mul _)) (i3.const_mul _),
        integral_sub (f := fun ξ => e ξ * P ξ) (g := fun ξ => (d : ℂ) * (e ξ * A ξ)) i1
          (i2.const_mul _), integral_const_mul, integral_const_mul]
    rw [hsplit, hpref, hamp]
    change _ = (∫ ξ, e ξ * P ξ) - d * (∫ ξ, e ξ * A ξ) + d ^ 2 * ∫ ξ, e ξ * L ξ
    rw [show (∫ ξ, e ξ * P ξ) = _ from hP, show (∫ ξ, e ξ * A ξ) = _ from hA,
      show (∫ ξ, e ξ * L ξ) = _ from hL]
  -- the remainder
  set Λ : Vel → ℂ := fun ζ =>
    psi (slabSol d) k t ζ - d * psi (free 1) k t ζ + d ^ 2 * leadSign_Lfr k t ζ
  set G : Vel → ℝ≥0∞ := fun ζ =>
    ∫⁻ s in Icc (0 : ℝ) 2, (ENNReal.ofReal d ^ 2 * leadSignGainMaj Ψ k s (ζ + τ s • Kf k) +
        ENNReal.ofReal d ^ 3 * leadSign_errMaj Ψ (sourceMajorant Ψ) Ψ₀ k s ζ)
  have hSb := hsrc M Ψ hM hΨ
  have hgm := leadSign_gainMaj_measurable hΨ.measurable k
  have hemm := leadSign_errMaj_measurable hΨ.measurable hSb.measurable hΨ₀.measurable k
  have hGm : Measurable G := by
    refine Measurable.lintegral_prod_right' (f := fun q : Vel × ℝ =>
      ENNReal.ofReal d ^ 2 * leadSignGainMaj Ψ k q.2 (q.1 + τ q.2 • Kf k) +
        ENNReal.ofReal d ^ 3 * leadSign_errMaj Ψ (sourceMajorant Ψ) Ψ₀ k q.2 q.1) ?_
    exact (hgm.const_mul _).add (hemm.const_mul _)
  have hΛ : ∀ ζ, ‖Λ ζ‖ₑ ≤ G (ζ - 0) := fun ζ => by
    rw [sub_zero]; exact h.Q_le k ht ζ
  have hbound := leadSign_inv_enorm_le Λ 0 v hGm 0 hΛ
  have hΛe : ∫ ξ, e ξ * (P ξ - d * A ξ + d ^ 2 * L ξ) =
      ∫ ξ : Vel, Complex.exp (((⟪(2 * Real.pi) • ξ + 0, v⟫ : ℝ) : ℂ) * Complex.I) *
        Λ ((2 * Real.pi) • ξ + 0) := rfl
  -- the integral of `G`
  have hconv := freqLines_conv (X := dk) (Y := dk) (u := fun p => dk p * dk (k - p)) k hCq0
    freqLines_qm_dk (fun p => (dk_pos p).le) freqLines_dk_summable
    (fun p => by have := dk_pos p; have := dk_pos (k - p); positivity)
    (fun p => ⟨fun _ => le_rfl, fun _ => le_of_eq (mul_comm _ _)⟩) (fun p => (dk_pos p).le)
  have herr := leadSign_err_lintegral (M₁ := M) (M₂ := Cs * M ^ 2) (M₃ := C₀) hM (by positivity)
    hC₀ hCt hΨ hSb hΨ₀ htime k hconv.1
  have hG : ∫⁻ ζ, G ζ ≤ ENNReal.ofReal d ^ 2 * ENNReal.ofReal (CG * M ^ 2 * dk k *
      nk k ^ (-(3 / 10 : ℝ))) + ENNReal.ofReal d ^ 3 *
      ENNReal.ofReal (K * ∑' p, dk p * dk (k - p)) := by
    have e1 : ∀ ζ, G ζ = ENNReal.ofReal d ^ 2 * (∫⁻ s in Icc (0 : ℝ) 2,
        leadSignGainMaj Ψ k s (ζ + τ s • Kf k)) + ENNReal.ofReal d ^ 3 *
        ∫⁻ s in Icc (0 : ℝ) 2, leadSign_errMaj Ψ (sourceMajorant Ψ) Ψ₀ k s ζ := by
      intro ζ
      have m1 : Measurable fun s : ℝ => leadSignGainMaj Ψ k s (ζ + τ s • Kf k) := by
        have := hgm.comp (measurable_const.prodMk measurable_id : Measurable fun s : ℝ => (ζ, s))
        simp only [Function.comp_def] at this
        exact this
      have m2 : Measurable fun s : ℝ => leadSign_errMaj Ψ (sourceMajorant Ψ) Ψ₀ k s ζ := by
        have := hemm.comp (measurable_const.prodMk measurable_id : Measurable fun s : ℝ => (ζ, s))
        simp only [Function.comp_def] at this
        exact this
      simp only [G]
      rw [lintegral_add_left (m1.const_mul _), lintegral_const_mul _ m1,
        lintegral_const_mul _ m2]
    simp_rw [e1]
    have m3 : Measurable fun ζ : Vel => ∫⁻ s in Icc (0 : ℝ) 2,
        leadSignGainMaj Ψ k s (ζ + τ s • Kf k) := hgm.lintegral_prod_right'
    have m4 : Measurable fun ζ : Vel => ∫⁻ s in Icc (0 : ℝ) 2,
        leadSign_errMaj Ψ (sourceMajorant Ψ) Ψ₀ k s ζ := hemm.lintegral_prod_right'
    rw [lintegral_add_left (m3.const_mul _), lintegral_const_mul _ m3, lintegral_const_mul _ m4]
    refine add_le_add (mul_le_mul' le_rfl (hgain M Ψ hM hΨ k)) (mul_le_mul' le_rfl ?_)
    refine herr.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    simp only [hK]
  -- conclusion
  rw [hkey]
  refine leadSign_norm_le_of_enorm (by have := dk_pos k; have := nk_pos k; positivity) ?_
  rw [hΛe]
  refine hbound.trans ?_
  have hn := nk_pos k
  have hdk := dk_pos k
  have hn3 : 0 ≤ nk k ^ (-(3 / 10 : ℝ)) := by positivity
  have hS : ∑' p, dk p * dk (k - p) ≤ Cq * dk k * (2 * Ds) := hconv.2
  have hS0 : 0 ≤ ∑' p, dk p * dk (k - p) :=
    tsum_nonneg fun p => by have := dk_pos p; have := dk_pos (k - p); positivity
  have hπ : ((2 * Real.pi) ^ 3)⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
    nlinarith [Real.two_le_pi]
  refine (mul_le_mul' le_rfl hG).trans ?_
  rw [← ENNReal.ofReal_pow hd.le, ← ENNReal.ofReal_pow hd.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set a := d ^ 2 * (CG * M ^ 2 * dk k * nk k ^ (-(3 / 10 : ℝ)))
  set b := d ^ 3 * (K * ∑' p, dk p * dk (k - p))
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hb' : b ≤ d ^ 3 * (K * (Cq * dk k * (2 * Ds))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hK0) (by positivity)
  calc ((2 * Real.pi) ^ 3)⁻¹ * (a + b) ≤ a + b := by
        have : 0 ≤ a + b := by positivity
        nlinarith
    _ ≤ a + d ^ 3 * (K * (Cq * dk k * (2 * Ds))) := by linarith
    _ ≤ _ := by
        have h1 : 0 ≤ CG * M ^ 2 * d ^ 3 * dk k := by positivity
        have h2 : 0 ≤ K * (Cq * (2 * Ds)) * d ^ 2 * nk k ^ (-(3 / 10 : ℝ)) * dk k := by
          positivity
        simp only [a]
        nlinarith

end BoltzmannBlowup.Torus
