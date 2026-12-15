module

public import BoltzmannBlowup.Torus.Fourier.CutoffBase

/-!
# Coefficients of a product with a cutoff (§4.4, `sec:trace`)

For a smooth cutoff `χ` with the Fourier facts `PhaseCutoffChi χ R C` and a slice `u`
bounded by `B W(t)`, the coefficients of `χ u` are convolutions:

* `phaseCutoff_xCoeff_mul`: `(χu)_k(v) = ∑_m χ_m(v) u_{k-m}(v)` (position inversion of `χ`);
* `phaseCutoff_phaseCoeff_mul`: `(χu)^(k,η) = ∑_m ∫ χ̂(m,μ) û(k-m,η-μ) dμ`
  (velocity inversion of `χ_m` and Fubini).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Torus

variable {χ : Vel → Vel → ℝ} {R Cχ : ℝ}

private theorem phaseCutoff_xCoeff_chi_zero (hχ : PhaseCutoffChi χ R Cχ) (m : Lattice) {v : Vel} (hv : R < ‖v‖) :
    xCoeff χ m v = 0 := by
  simp [xCoeff, hχ.zero _ v hv]

/-- The constant in the Fourier facts of a cutoff is non-negative. -/
theorem phaseCutoff_C_nonneg (hχ : PhaseCutoffChi χ R Cχ) : 0 ≤ Cχ :=
  (abs_nonneg _).trans (hχ.bound 0 0)

private theorem phaseCutoff_xCoeff_chi_integrable (hχ : PhaseCutoffChi χ R Cχ) (m : Lattice) :
    Integrable (fun v => xCoeff χ m v) := by
  refine (xCoeff_continuous hχ.cont m).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Vel) R) fun v hv => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hv
  exact phaseCutoff_xCoeff_chi_zero hχ m hv

/-- The phase coefficient is the velocity Fourier transform of the spatial coefficient. -/
theorem phaseCutoff_phaseCoeff_eq_fourier (f : Vel → Vel → ℝ) (m : Lattice) (μ : Vel) :
    phaseCoeff f m μ = 𝓕 (fun v => xCoeff f m v) μ := by
  rw [fourier_xCoeff, phaseCoeff_eq_phi]

private theorem phaseCutoff_phaseCoeff_chi_continuous (hχ : PhaseCutoffChi χ R Cχ) (m : Lattice) :
    Continuous (fun μ => phaseCoeff χ m μ) := by
  simp_rw [phaseCutoff_phaseCoeff_eq_fourier]
  exact slice_fourier_continuous (phaseCutoff_xCoeff_chi_integrable hχ m)

private theorem phaseCutoff_phaseCoeff_chi_integrable (hχ : PhaseCutoffChi χ R Cχ) (m : Lattice) :
    Integrable (fun μ => phaseCoeff χ m μ) := by
  refine ⟨(phaseCutoff_phaseCoeff_chi_continuous hχ m).aestronglyMeasurable, ?_⟩
  have hC := phaseCutoff_C_nonneg hχ
  have hle : ∀ μ, ‖phaseCoeff χ m μ‖ₑ ≤ ENNReal.ofReal Cχ * ENNReal.ofReal ((phaseCutoffWv μ ^ 2)⁻¹) := by
    intro μ
    rw [← ofReal_norm, ← ENNReal.ofReal_mul hC]
    refine ENNReal.ofReal_le_ofReal ((hχ.pdecay m μ).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ hC
    have h1 := phaseCutoff_wv_le_w m μ
    have h2 := phaseCutoff_one_le_wv μ
    have h3 : phaseCutoffWv μ ^ 2 ≤ phaseCutoffW m μ ^ 6 :=
      calc phaseCutoffWv μ ^ 2 ≤ phaseCutoffW m μ ^ 2 := by gcongr
        _ ≤ phaseCutoffW m μ ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact inv_anti₀ (by positivity) h3
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top phaseCutoff_wv_inv_sq_lintegral

private theorem phaseCutoff_xCoeff_chi_summable (hχ : PhaseCutoffChi χ R Cχ) (v : Vel) :
    ∑' m, ‖xCoeff χ m v‖ₑ ≠ ⊤ := by
  have hC := phaseCutoff_C_nonneg hχ
  refine ne_top_of_le_ne_top (b := ∑' m, ENNReal.ofReal (Cχ * (phaseCutoffWk m ^ 6)⁻¹)) ?_
    (tsum_le_tsum fun m => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hχ.xdecay m v))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by have := phaseCutoff_wk_pos m; positivity)
    ((phaseCutoff_wk_inv_summable (by norm_num)).mul_left Cχ)]
  exact ENNReal.ofReal_ne_top

/-- The cell integral of a slice bounded by the weight is finite. -/
private theorem phaseCutoff_cell_lintegral_lt_top {B t : ℝ} {u : Vel → Vel → ℝ} (hu : SliceBound B t u)
    (v : Vel) : ∫⁻ x in cell, ‖u x v‖ₑ < ⊤ := by
  have hi : Integrable (fun x => u x v) (volume.restrict cell) := by
    refine Integrable.mono' (((W_cell_integrable t).1 v).const_mul B)
      (hu.measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]; exact hu.bound x v
  exact hi.2

/-- The velocity integral of the cell integral of a slice bounded by the weight is finite. -/
private theorem phaseCutoff_phase_lintegral_le {B t : ℝ} {u : Vel → Vel → ℝ} (hu : SliceBound B t u) :
    ∫⁻ v, ∫⁻ x in cell, ‖u x v‖ₑ ≤ ENNReal.ofReal (B * ∫ v, ∫ x in cell, W t x v) := by
  have hB : 0 ≤ B := by
    have h1 := (abs_nonneg _).trans (hu.bound 0 0)
    have h2 := W_pos t 0 0
    by_contra hB; push Not at hB; nlinarith
  have hW := W_cell_integrable t
  calc ∫⁻ v, ∫⁻ x in cell, ‖u x v‖ₑ ≤ ∫⁻ v, ENNReal.ofReal (B * ∫ x in cell, W t x v) := by
        refine lintegral_mono fun v => ?_
        rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((hW.1 v).const_mul B)
          (Eventually.of_forall fun x => mul_nonneg hB (W_pos t x v).le)]
        refine lintegral_mono fun x => ?_
        rw [← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (hu.bound x v)
    _ = _ := by
        rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hW.2.const_mul B)
          (Eventually.of_forall fun v => mul_nonneg hB
            (integral_nonneg fun x => (W_pos t x v).le))]

private theorem phaseCutoff_xCoeff_enorm_le_cell (u : Vel → Vel → ℝ) (k : Lattice) (v : Vel) :
    ‖xCoeff u k v‖ₑ ≤ ∫⁻ x in cell, ‖u x v‖ₑ := by
  unfold xCoeff
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x => ?_)
  rw [eNorm_mul, ← ofReal_norm (Complex.exp _), norm_cexp_neg_mul_I, ENNReal.ofReal_one, one_mul,
    ← ofReal_norm, Complex.norm_real, ofReal_norm]

private theorem phaseCutoff_exp_k_m (k m : Lattice) (x : Vel) :
    Complex.exp (-((2 * Real.pi * ⟪lat k, x⟫ : ℝ) : ℂ) * Complex.I) * lossChar m x =
      Complex.exp (-((2 * Real.pi * ⟪lat (k - m), x⟫ : ℝ) : ℂ) * Complex.I) := by
  unfold lossChar
  rw [← Complex.exp_add, phaseCutoff_lat_sub, inner_sub_left]
  congr 1
  push_cast
  ring

/-- **Spatial coefficients of a product**: `(χu)_k(v) = ∑_m χ_m(v) u_{k-m}(v)`. -/
private theorem phaseCutoff_xCoeff_mul (hχ : PhaseCutoffChi χ R Cχ) {B t : ℝ} {u : Vel → Vel → ℝ}
    (hu : SliceBound B t u) (k : Lattice) (v : Vel) :
    xCoeff (fun x v => χ x v * u x v) k v = ∑' m, xCoeff χ m v * xCoeff u (k - m) v := by
  set e : Vel → ℂ := fun x => Complex.exp (-((2 * Real.pi * ⟪lat k, x⟫ : ℝ) : ℂ) * Complex.I)
  set f : Lattice → Vel → ℂ := fun m x =>
    xCoeff χ m v * (Complex.exp (-((2 * Real.pi * ⟪lat (k - m), x⟫ : ℝ) : ℂ) * Complex.I) *
      (u x v : ℂ))
  have hsum : ∀ x, HasSum (fun m => f m x) (e x * ((χ x v * u x v : ℝ) : ℂ)) := by
    intro x
    have h := ((hχ.xinv x v).mul_left (e x)).mul_right ((u x v : ℝ) : ℂ)
    convert h using 1
    · funext m
      simp only [f, e]
      rw [← phaseCutoff_exp_k_m k m x]
      ring
    · push_cast; ring
  have hum : Measurable (fun x => u x v) := hu.measurable.comp (measurable_id.prodMk measurable_const)
  have hmeas : ∀ m, AEStronglyMeasurable (f m) (volume.restrict cell) := by
    intro m
    refine (aestronglyMeasurable_const.mul ?_)
    refine (Continuous.aestronglyMeasurable ?_).mul
      (Complex.measurable_ofReal.comp hum).aestronglyMeasurable
    fun_prop
  have hnorm : ∀ m x, ‖f m x‖ₑ = ‖xCoeff χ m v‖ₑ * ‖u x v‖ₑ := by
    intro m x
    simp only [f]
    rw [eNorm_mul, eNorm_mul, ← ofReal_norm (Complex.exp _), norm_cexp_neg_mul_I,
      ENNReal.ofReal_one, one_mul, ← ofReal_norm ((u x v : ℝ) : ℂ), Complex.norm_real, ofReal_norm]
  have hfin : ∑' m, ∫⁻ x in cell, ‖f m x‖ₑ ≠ ⊤ := by
    simp_rw [hnorm]
    simp_rw [lintegral_const_mul' _ _ (eNorm_ne_top)]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top (phaseCutoff_xCoeff_chi_summable hχ v) (phaseCutoff_cell_lintegral_lt_top hu v).ne
  have h1 : xCoeff (fun x v => χ x v * u x v) k v = ∫ x in cell, ∑' m, f m x := by
    unfold xCoeff
    exact integral_congr_ae (ae_of_all _ fun x => (hsum x).tsum_eq.symm)
  rw [h1, integral_tsum hmeas hfin]
  congr 1
  funext m
  simp only [f]
  rw [integral_const_mul]
  rfl

private theorem phaseCutoff_xCoeff_measurable_u {B t : ℝ} {u : Vel → Vel → ℝ} (hu : SliceBound B t u)
    (j : Lattice) : Measurable (fun v => xCoeff u j v) :=
  (xCoeff_measurable hu.measurable j).measurable

private theorem phaseCutoff_exp_eta_mu (η μ v : Vel) :
    Complex.exp (-((⟪(2 * Real.pi) • η, v⟫ : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((2 * Real.pi * ⟪μ, v⟫ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-((⟪(2 * Real.pi) • (η - μ), v⟫ : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_add, real_inner_smul_left, real_inner_smul_left, inner_sub_left]
  congr 1
  push_cast
  ring

/-- **Phase coefficients of a product**: `(χu)^(k,η) = ∑_m ∫ χ̂(m,μ) û(k-m,η-μ) dμ`. -/
private theorem phaseCutoff_phaseCoeff_mul (hχ : PhaseCutoffChi χ R Cχ) {B t : ℝ} {u : Vel → Vel → ℝ}
    (hu : SliceBound B t u) (k : Lattice) (η : Vel) :
    phaseCoeff (fun x v => χ x v * u x v) k η =
      ∑' m, ∫ μ, phaseCoeff χ m μ * phaseCoeff u (k - m) (η - μ) := by
  have hC := phaseCutoff_C_nonneg hχ
  set E : Vel → ℂ := fun v => Complex.exp (-((⟪(2 * Real.pi) • η, v⟫ : ℝ) : ℂ) * Complex.I)
  set f : Lattice → Vel → ℂ := fun m v => E v * (xCoeff χ m v * xCoeff u (k - m) v)
  have hrw : phaseCoeff (fun x v => χ x v * u x v) k η = ∫ v, ∑' m, f m v := by
    rw [phaseCoeff_eq_phi]
    unfold phi
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [f, E]
    rw [phaseCutoff_xCoeff_mul hχ hu k v, tsum_mul_left]
  have hmeas : ∀ m, AEStronglyMeasurable (f m) volume := by
    intro m
    refine (Continuous.aestronglyMeasurable (by fun_prop)).mul ?_
    exact (xCoeff_continuous hχ.cont m).aestronglyMeasurable.mul
      (phaseCutoff_xCoeff_measurable_u hu (k - m)).aestronglyMeasurable
  have hnorm : ∀ m v, ‖f m v‖ₑ = ‖xCoeff χ m v‖ₑ * ‖xCoeff u (k - m) v‖ₑ := by
    intro m v
    simp only [f, E]
    rw [eNorm_mul, eNorm_mul, ← ofReal_norm (Complex.exp _), norm_cexp_neg_mul_I,
      ENNReal.ofReal_one, one_mul]
  have hL1 := phaseCutoff_phase_lintegral_le hu
  have hfin : ∑' m, ∫⁻ v, ‖f m v‖ₑ ≠ ⊤ := by
    simp_rw [hnorm]
    refine ne_top_of_le_ne_top (b := ∑' m : Lattice, ENNReal.ofReal (Cχ * (phaseCutoffWk m ^ 6)⁻¹) *
      ENNReal.ofReal (B * ∫ v, ∫ x in cell, W t x v)) ?_ (tsum_le_tsum fun m => ?_)
    · rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
        (fun m => by have := phaseCutoff_wk_pos m; positivity)
        ((phaseCutoff_wk_inv_summable (by norm_num)).mul_left Cχ)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    · calc ∫⁻ v, ‖xCoeff χ m v‖ₑ * ‖xCoeff u (k - m) v‖ₑ
          ≤ ∫⁻ v, ENNReal.ofReal (Cχ * (phaseCutoffWk m ^ 6)⁻¹) * ∫⁻ x in cell, ‖u x v‖ₑ := by
            refine lintegral_mono fun v => mul_le_mul' ?_ (phaseCutoff_xCoeff_enorm_le_cell u _ v)
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hχ.xdecay m v)
        _ ≤ _ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact mul_le_mul' le_rfl hL1
  rw [hrw, integral_tsum hmeas hfin]
  congr 1
  funext m
  -- a single term: velocity inversion of `χ_m` and Fubini
  set j := k - m
  have hχi := phaseCutoff_phaseCoeff_chi_integrable hχ m
  have hui : Integrable (fun v => xCoeff u j v) :=
    Integrable.mono' ((W_cell_integrable t).2.const_mul B)
      (phaseCutoff_xCoeff_measurable_u hu j).aestronglyMeasurable
      (Eventually.of_forall fun v => hu.xCoeff_norm_le j v)
  set F : Vel → Vel → ℂ := fun v μ => E v *
    (Complex.exp (((2 * Real.pi * ⟪μ, v⟫ : ℝ) : ℂ) * Complex.I) * phaseCoeff χ m μ) *
      xCoeff u j v
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hprod := hui.norm.mul_prod hχi.norm
    refine hprod.mono' ?_ (Eventually.of_forall fun z => ?_)
    · refine AEStronglyMeasurable.mul (AEStronglyMeasurable.mul ?_ ?_) ?_
      · exact (Continuous.aestronglyMeasurable (by fun_prop))
      · have := phaseCutoff_phaseCoeff_chi_continuous hχ m
        exact Continuous.aestronglyMeasurable (by fun_prop)
      · exact (phaseCutoff_xCoeff_measurable_u hu j).aestronglyMeasurable.comp_fst
    · obtain ⟨v, μ⟩ := z
      simp only [Function.uncurry_apply_pair, F, E]
      rw [norm_mul, norm_mul, norm_mul, norm_cexp_neg_mul_I,
        show (((2 * Real.pi * ⟪μ, v⟫ : ℝ) : ℂ) * Complex.I) =
          -(((-(2 * Real.pi * ⟪μ, v⟫) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        norm_cexp_neg_mul_I]
      simp only [one_mul]
      rw [mul_comm]
  calc ∫ v, f m v = ∫ v, ∫ μ, F v μ := by
        refine integral_congr_ae (ae_of_all _ fun v => ?_)
        simp only [f, F]
        rw [hχ.vinv m v, ← integral_mul_const, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun μ => ?_)
        ring
    _ = ∫ μ, ∫ v, F v μ := integral_integral_swap hF
    _ = ∫ μ, phaseCoeff χ m μ * phaseCoeff u j (η - μ) := by
        refine integral_congr_ae (ae_of_all _ fun μ => ?_)
        dsimp only
        rw [phaseCoeff_eq_phi u j (η - μ)]
        unfold phi
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun v => ?_)
        simp only [F, E]
        rw [← phaseCutoff_exp_eta_mu η μ v]
        ring

/-- The `ℝ≥0∞` bound of the phase coefficients of a product. -/
theorem phaseCutoff_phaseCoeff_mul_le (hχ : PhaseCutoffChi χ R Cχ) {B t : ℝ} {u : Vel → Vel → ℝ}
    (hu : SliceBound B t u) (k : Lattice) (η : Vel) :
    ‖phaseCoeff (fun x v => χ x v * u x v) k η‖ₑ ≤
      ∑' m, ∫⁻ μ, ‖phaseCoeff χ m μ‖ₑ * ‖phaseCoeff u (k - m) (η - μ)‖ₑ := by
  rw [phaseCutoff_phaseCoeff_mul hχ hu k η]
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun m => ?_)
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  simp_rw [eNorm_mul]

/-- The `ℝ≥0∞` bound of the spatial coefficients of a product. -/
theorem phaseCutoff_xCoeff_mul_le (hχ : PhaseCutoffChi χ R Cχ) {B t : ℝ} {u : Vel → Vel → ℝ}
    (hu : SliceBound B t u) (k : Lattice) (v : Vel) :
    ‖xCoeff (fun x v => χ x v * u x v) k v‖ₑ ≤
      ∑' m, ‖xCoeff χ m v‖ₑ * ‖xCoeff u (k - m) v‖ₑ := by
  rw [phaseCutoff_xCoeff_mul hχ hu k v]
  refine eNorm_tsum_le_tsum_eNorm.trans (le_of_eq ?_)
  simp_rw [eNorm_mul]

end BoltzmannBlowup.Torus
