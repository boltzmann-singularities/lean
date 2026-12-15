module

public import BoltzmannBlowup.Torus.Fourier.CutoffBase

/-!
# Fourier analysis of a smooth phase cutoff (§4.4, `sec:trace`)

A smooth cutoff `χ` (periodic in position, compactly supported in velocity) has
rapidly decaying spatial and phase Fourier coefficients and satisfies Fourier
inversion in position and in velocity (`phaseCutoff_chi`). The decay comes from twelve
integrations by parts in each coordinate direction: on the cell in position
(`loss_coeff_dir`) and on `ℝ³` in velocity (`Real.fourier_fderiv`). This is an input of
the local `H⁴` endpoint `χ f ∈ C([0,2], H⁴)` of Theorem 1 (`theo:main`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Torus

/-! ### Directional derivatives of smooth phase-space functions -/

/-- The derivative of a phase-space function in the `j`-th velocity direction. -/
private def phaseCutoff_Dv (j : Fin 3) (F : Vel × Vel → ℝ) : Vel × Vel → ℝ :=
  fun z => fderiv ℝ F z (0, lossE j)

/-- Iterated velocity derivatives. -/
private def phaseCutoff_Dvn (j : Fin 3) (n : ℕ) (F : Vel × Vel → ℝ) : Vel × Vel → ℝ := (phaseCutoff_Dv j)^[n] F

private theorem phaseCutoff_Dvn_succ (j : Fin 3) (n : ℕ) (F : Vel × Vel → ℝ) :
    phaseCutoff_Dvn j (n + 1) F = phaseCutoff_Dv j (phaseCutoff_Dvn j n F) :=
  Function.iterate_succ_apply' _ _ _

private theorem phaseCutoff_fderiv_apply_smooth {F : Vel × Vel → ℝ} (hF : ContDiff ℝ ∞ F) (d : Vel × Vel) :
    ContDiff ℝ ∞ (fun z => fderiv ℝ F z d) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem phaseCutoff_Dvn_smooth {F : Vel × Vel → ℝ} (hF : ContDiff ℝ ∞ F) (j : Fin 3) :
    ∀ n, ContDiff ℝ ∞ (phaseCutoff_Dvn j n F)
  | 0 => hF
  | n + 1 => by rw [phaseCutoff_Dvn_succ]; exact phaseCutoff_fderiv_apply_smooth (phaseCutoff_Dvn_smooth hF j n) _

private theorem phaseCutoff_Dxn_smooth {F : Vel × Vel → ℝ} (hF : ContDiff ℝ ∞ F) (i : Fin 3) :
    ∀ n, ContDiff ℝ ∞ (lossDerivIter i n F)
  | 0 => hF
  | n + 1 => by rw [loss_Dn_succ]; exact phaseCutoff_fderiv_apply_smooth (phaseCutoff_Dxn_smooth hF i n) _

private theorem phaseCutoff_Dv_periodic {F : Vel × Vel → ℝ}
    (hper : ∀ x v (k : Lattice), F (x + lat k, v) = F (x, v)) (j : Fin 3) :
    ∀ x v (k : Lattice), phaseCutoff_Dv j F (x + lat k, v) = phaseCutoff_Dv j F (x, v) := by
  intro x v k
  have hf : (fun z : Vel × Vel => F (z + (lat k, 0))) = F := by
    funext z; obtain ⟨a, b⟩ := z
    simp only [Prod.mk_add_mk, add_zero, hper]
  have := fderiv_comp_add_right (𝕜 := ℝ) (f := F) (x := (x, v)) (lat k, (0 : Vel))
  rw [hf] at this
  simp only [phaseCutoff_Dv]
  rw [show ((x + lat k, v) : Vel × Vel) = (x, v) + (lat k, 0) by simp, ← this]

private theorem phaseCutoff_Dv_zero {F : Vel × Vel → ℝ} {R : ℝ} (hz : ∀ x v, R < ‖v‖ → F (x, v) = 0)
    (j : Fin 3) : ∀ x v, R < ‖v‖ → phaseCutoff_Dv j F (x, v) = 0 := by
  intro x v hv
  have hopen : IsOpen {w : Vel × Vel | R < ‖w.2‖} :=
    isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
  have hev : F =ᶠ[𝓝 (x, v)] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds (show R < ‖(x, v).2‖ from hv)] with w hw
    exact hz w.1 w.2 hw
  simp [phaseCutoff_Dv, hev.fderiv_eq]

private theorem phaseCutoff_Dvn_periodic {F : Vel × Vel → ℝ}
    (hper : ∀ x v (k : Lattice), F (x + lat k, v) = F (x, v)) (j : Fin 3) :
    ∀ n, ∀ x v (k : Lattice), phaseCutoff_Dvn j n F (x + lat k, v) = phaseCutoff_Dvn j n F (x, v)
  | 0 => hper
  | n + 1 => by rw [phaseCutoff_Dvn_succ]; exact phaseCutoff_Dv_periodic (phaseCutoff_Dvn_periodic hper j n) j

private theorem phaseCutoff_Dvn_zero {F : Vel × Vel → ℝ} {R : ℝ} (hz : ∀ x v, R < ‖v‖ → F (x, v) = 0)
    (j : Fin 3) : ∀ n, ∀ x v, R < ‖v‖ → phaseCutoff_Dvn j n F (x, v) = 0
  | 0 => hz
  | n + 1 => by rw [phaseCutoff_Dvn_succ]; exact phaseCutoff_Dv_zero (phaseCutoff_Dvn_zero hz j n) j

private theorem phaseCutoff_Dxn_periodic {F : Vel × Vel → ℝ}
    (hper : ∀ x v (k : Lattice), F (x + lat k, v) = F (x, v)) (i : Fin 3) :
    ∀ n, ∀ x v (k : Lattice), lossDerivIter i n F (x + lat k, v) = lossDerivIter i n F (x, v)
  | 0 => hper
  | n + 1 => by rw [loss_Dn_succ]; exact loss_D_periodic (phaseCutoff_Dxn_periodic hper i n) i

private theorem phaseCutoff_Dxn_zero {F : Vel × Vel → ℝ} {R : ℝ} (hz : ∀ x v, R < ‖v‖ → F (x, v) = 0)
    (i : Fin 3) : ∀ n, ∀ x v, R < ‖v‖ → lossDerivIter i n F (x, v) = 0
  | 0 => hz
  | n + 1 => by rw [loss_Dn_succ]; exact loss_D_zero (phaseCutoff_Dxn_zero hz i n) i

/-! ### Integration by parts -/

/-- The spatial coefficients of the iterated position derivatives. -/
private theorem phaseCutoff_Dxn_coeff {F : Vel × Vel → ℝ} (hF : ContDiff ℝ ∞ F)
    (hper : ∀ x v (k : Lattice), F (x + lat k, v) = F (x, v)) (i : Fin 3) (k : Lattice)
    (v : Vel) : ∀ n, lossCoeff (fun x => lossDerivIter i n F (x, v)) k =
      (2 * Real.pi * k i * Complex.I) ^ n * lossCoeff (fun x => F (x, v)) k
  | 0 => by simp [lossDerivIter]
  | n + 1 => by
    have hc := phaseCutoff_Dxn_smooth hF i n
    have hc1 : ContDiff ℝ 1 (lossDerivIter i n F) := hc.of_le (by simp)
    have hsl : ContDiff ℝ 1 (fun x => lossDerivIter i n F (x, v)) :=
      hc1.comp (contDiff_id.prodMk contDiff_const)
    have h1 : (fun x => lossDerivIter i (n + 1) F (x, v)) =
        fun x => fderiv ℝ (fun x => lossDerivIter i n F (x, v)) x (lossE i) := by
      funext x
      rw [loss_slice_fderiv (hc1.differentiable (by norm_num)), loss_Dn_succ]
    rw [h1, loss_coeff_dir hsl (fun x m => phaseCutoff_Dxn_periodic hper i n x v m),
      phaseCutoff_Dxn_coeff hF hper i k v n, pow_succ]
    ring

/-- The derivative of a complexified velocity slice is the phase-space velocity derivative. -/
private theorem phaseCutoff_slice_fderiv_v {G : Vel × Vel → ℝ} (hG : Differentiable ℝ G) (j : Fin 3)
    (x v : Vel) :
    fderiv ℝ (fun v => ((G (x, v) : ℝ) : ℂ)) v (lossE j) = ((phaseCutoff_Dv j G (x, v) : ℝ) : ℂ) := by
  have h := (hG (x, v)).hasFDerivAt.comp v (hasFDerivAt_prodMk_right (𝕜 := ℝ) x v)
  have h2 := Complex.ofRealCLM.hasFDerivAt.comp v h
  rw [show (fun v => ((G (x, v) : ℝ) : ℂ)) = Complex.ofRealCLM ∘ G ∘ fun v => (x, v) from rfl,
    h2.fderiv]
  simp [phaseCutoff_Dv]

/-- One integration by parts in velocity: `𝓕(∂ⱼ G(x,·))(μ) = 2πi μⱼ 𝓕(G(x,·))(μ)`. -/
private theorem phaseCutoff_fourier_Dv {G : Vel × Vel → ℝ} (hG : ContDiff ℝ ∞ G) {R : ℝ}
    (hz : ∀ x v, R < ‖v‖ → G (x, v) = 0) (j : Fin 3) (x μ : Vel) :
    𝓕 (fun v => ((phaseCutoff_Dv j G (x, v) : ℝ) : ℂ)) μ =
      (2 * Real.pi * Complex.I * (μ j : ℂ)) * 𝓕 (fun v => ((G (x, v) : ℝ) : ℂ)) μ := by
  set f : Vel → ℂ := fun v => ((G (x, v) : ℝ) : ℂ)
  have hfs : ContDiff ℝ ∞ f :=
    Complex.ofRealCLM.contDiff.comp (hG.comp (contDiff_const.prodMk contDiff_id))
  have hfc : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Vel) R) fun v hv => ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hv
    simp [f, hz x v hv]
  have hf1 : ContDiff ℝ 1 f := hfs.of_le (by simp)
  have hfi : Integrable f := hfs.continuous.integrable_of_hasCompactSupport hfc
  have hfd : Differentiable ℝ f := hf1.differentiable (by norm_num)
  have hfdi : Integrable (fderiv ℝ f) :=
    (hf1.continuous_fderiv (by norm_num)).integrable_of_hasCompactSupport (hfc.fderiv ℝ)
  have hslice : (fun v => ((phaseCutoff_Dv j G (x, v) : ℝ) : ℂ)) = fun v => fderiv ℝ f v (lossE j) := by
    funext v
    rw [phaseCutoff_slice_fderiv_v (hG.differentiable (by simp)) j x v]
  have h1 : 𝓕 (fun v => fderiv ℝ f v (lossE j)) μ = 𝓕 (fderiv ℝ f) μ (lossE j) := by
    rw [Real.fourier_eq, Real.fourier_eq, ContinuousLinearMap.integral_apply]
    · rfl
    · exact (Real.fourierIntegral_convergent_iff (μ := volume) (f := fderiv ℝ f) μ).mpr hfdi
  rw [hslice, h1, Real.fourier_fderiv hfi hfd hfdi]
  have hin : ((-innerSL ℝ) μ) (lossE j) = -(μ j) := by
    simp [lossE, EuclideanSpace.inner_single_right]
  rw [VectorFourier.fourierSMulRight_apply, hin, Complex.real_smul, smul_eq_mul]
  push_cast
  ring

/-- Iterated integration by parts in velocity. -/
private theorem phaseCutoff_fourier_Dvn {G : Vel × Vel → ℝ} (hG : ContDiff ℝ ∞ G) {R : ℝ}
    (hz : ∀ x v, R < ‖v‖ → G (x, v) = 0) (j : Fin 3) (x μ : Vel) :
    ∀ n, 𝓕 (fun v => ((phaseCutoff_Dvn j n G (x, v) : ℝ) : ℂ)) μ =
      (2 * Real.pi * Complex.I * (μ j : ℂ)) ^ n * 𝓕 (fun v => ((G (x, v) : ℝ) : ℂ)) μ
  | 0 => by simp [phaseCutoff_Dvn]
  | n + 1 => by
    rw [phaseCutoff_Dvn_succ, phaseCutoff_fourier_Dv (phaseCutoff_Dvn_smooth hG j n) (phaseCutoff_Dvn_zero hz j n) j x μ,
      phaseCutoff_fourier_Dvn hG hz j x μ n, pow_succ]
    ring

/-! ### Phase coefficients as cell integrals of velocity transforms -/

/-- Fubini: `φ̂(m,μ) = ∫_cell e^{-2πi m·x} 𝓕(G(x,·))(μ) dx` for a continuous, bounded,
velocity-compactly supported `G`. -/
private theorem phaseCutoff_phaseCoeff_eq_cell {G : Vel × Vel → ℝ} (hG : Continuous G) {R Mb : ℝ}
    (hb : ∀ z, |G z| ≤ Mb) (hz : ∀ x v, R < ‖v‖ → G (x, v) = 0) (m : Lattice) (μ : Vel) :
    phaseCoeff (fun x v => G (x, v)) m μ =
      ∫ x in cell, Complex.exp (-((2 * Real.pi * ⟪lat m, x⟫ : ℝ) : ℂ) * Complex.I) *
        𝓕 (fun v => ((G (x, v) : ℝ) : ℂ)) μ := by
  have hfin : IsFiniteMeasure (volume.restrict cell) :=
    isFiniteMeasure_restrict.mpr (by rw [loss_volume_cell]; exact ENNReal.one_ne_top)
  set I : Vel → Vel → ℂ := fun v x =>
    Complex.exp (-((2 * Real.pi * ⟪μ, v⟫ : ℝ) : ℂ) * Complex.I) *
      (Complex.exp (-((2 * Real.pi * ⟪lat m, x⟫ : ℝ) : ℂ) * Complex.I) * ((G (x, v) : ℝ) : ℂ))
  have hI : Integrable (Function.uncurry I) (volume.prod (volume.restrict cell)) := by
    have hind : Integrable ((Metric.closedBall (0 : Vel) R).indicator (fun _ => Mb)) := by
      rw [integrable_indicator_iff measurableSet_closedBall]
      exact integrableOn_const measure_closedBall_lt_top.ne
    have hprod := hind.mul_prod (integrable_const (1 : ℝ) : Integrable (fun _ : Vel => (1 : ℝ))
      (volume.restrict cell))
    refine hprod.mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact (Continuous.aestronglyMeasurable (by unfold I; fun_prop))
    · obtain ⟨v, x⟩ := z
      simp only [Function.uncurry_apply_pair, I, mul_one]
      rw [norm_mul, norm_mul, norm_cexp_neg_mul_I, norm_cexp_neg_mul_I, one_mul, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      by_cases hv : v ∈ Metric.closedBall (0 : Vel) R
      · rw [indicator_of_mem hv]; exact hb _
      · rw [indicator_of_notMem hv]
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hv
        rw [hz x v hv, abs_zero]
  calc phaseCoeff (fun x v => G (x, v)) m μ = ∫ v, ∫ x in cell, I v x := by
        unfold phaseCoeff xCoeff
        refine integral_congr_ae (ae_of_all _ fun v => ?_)
        dsimp only
        rw [← integral_const_mul]
    _ = ∫ x in cell, ∫ v, I v x := integral_integral_swap hI
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        rw [Real.fourier_eq', ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun v => ?_)
        simp only [I, smul_eq_mul]
        rw [real_inner_comm v μ]
        push_cast
        ring_nf

/-- `|φ̂(m,μ)| ≤ M |B_R|` for `|G| ≤ M` supported in `|v| ≤ R`. -/
private theorem phaseCutoff_phaseCoeff_le {G : Vel → Vel → ℝ} {R Mb : ℝ} (hMb : 0 ≤ Mb) (hb : ∀ x v, |G x v| ≤ Mb)
    (hz : ∀ x v, R < ‖v‖ → G x v = 0) (m : Lattice) (μ : Vel) :
    ‖phaseCoeff G m μ‖ ≤ Mb * volume.real (Metric.closedBall (0 : Vel) R) := by
  have h := endpoint_phaseCoeff_enorm_le G m μ
  have h2 : ∫⁻ v, ∫⁻ x in cell, ‖G x v‖ₑ ≤
      ∫⁻ v, (Metric.closedBall (0 : Vel) R).indicator (fun _ => ENNReal.ofReal Mb) v := by
    refine lintegral_mono fun v => ?_
    by_cases hv : v ∈ Metric.closedBall (0 : Vel) R
    · rw [indicator_of_mem hv]
      calc ∫⁻ x in cell, ‖G x v‖ₑ ≤ ∫⁻ x in cell, ENNReal.ofReal Mb := by
            refine lintegral_mono fun x => ?_
            rw [← ofReal_norm, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (hb x v)
        _ = ENNReal.ofReal Mb := by
            rw [setLIntegral_const, loss_volume_cell, mul_one]
    · rw [indicator_of_notMem hv]
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hv
      simp [hz _ v hv]
  rw [lintegral_indicator_const measurableSet_closedBall] at h2
  have h3 := h.trans h2
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal (measure_closedBall_lt_top (x := (0 : Vel))
    (r := R)).ne, ← ENNReal.ofReal_mul hMb] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h3

/-- `|lossCoeff h k| ≤ M` for `|h| ≤ M`. -/
private theorem phaseCutoff_loss_coeff_le {h : Vel → ℝ} {Mb : ℝ} (hb : ∀ x, |h x| ≤ Mb) (k : Lattice) :
    ‖lossCoeff h k‖ ≤ Mb := by
  unfold lossCoeff
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cell) (C := Mb)
    (f := fun x => Complex.exp (-((2 * Real.pi * ⟪lat k, x⟫ : ℝ) : ℂ) * Complex.I) * (h x : ℂ))
    (by rw [loss_volume_cell]; exact ENNReal.one_lt_top) (fun x _ => by
      rw [norm_mul, norm_cexp_neg_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hb x)
  simpa [Measure.real, loss_volume_cell] using this

/-! ### The weight -/

private theorem phaseCutoff_w_eq_sum (m : Lattice) (μ : Vel) :
    phaseCutoffW m μ = 1 + ∑ i, (2 * Real.pi * m i) ^ 2 + ∑ j, (2 * Real.pi * μ j) ^ 2 := by
  unfold phaseCutoffW
  rw [loss_norm_lat_sq, EuclideanSpace.real_norm_sq_eq, mul_add, Finset.mul_sum, Finset.mul_sum]
  simp only [mul_pow]
  ring_nf

private theorem phaseCutoff_pow_sum_three (a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i, a i) ^ 6 ≤ 3 ^ 5 * ∑ i, a i ^ 6 := by
  have h := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (fun i _ => ha i) 5
  simpa using h

private theorem phaseCutoff_w_pow_le (m : Lattice) (μ : Vel) :
    phaseCutoffW m μ ^ 6 ≤
      3 ^ 10 * (1 + ∑ i, (2 * Real.pi * m i) ^ 12 + ∑ j, (2 * Real.pi * μ j) ^ 12) := by
  set A := ∑ i, (2 * Real.pi * m i) ^ 2
  set B := ∑ j, (2 * Real.pi * μ j) ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => by positivity
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => by positivity
  have h1 := phaseCutoff_pow_sum_three ![1, A, B] (fun i => by fin_cases i <;> simp [hA, hB])
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_pow] at h1
  have h2 := phaseCutoff_pow_sum_three (fun i => (2 * Real.pi * m i) ^ 2) (fun i => by positivity)
  have h3 := phaseCutoff_pow_sum_three (fun j => (2 * Real.pi * μ j) ^ 2) (fun i => by positivity)
  have e1 : ∀ a : ℝ, (a ^ 2) ^ 6 = a ^ 12 := fun a => by ring
  simp only [e1] at h2 h3
  rw [phaseCutoff_w_eq_sum]
  calc (1 + A + B) ^ 6 ≤ 3 ^ 5 * (1 + A ^ 6 + B ^ 6) := h1
    _ ≤ 3 ^ 5 * (1 + 3 ^ 5 * ∑ i, (2 * Real.pi * m i) ^ 12 +
        3 ^ 5 * ∑ j, (2 * Real.pi * μ j) ^ 12) := by gcongr
    _ ≤ _ := by
        have : 0 ≤ ∑ i, (2 * Real.pi * m i) ^ 12 := Finset.sum_nonneg fun i _ => by positivity
        have : 0 ≤ ∑ j, (2 * Real.pi * μ j) ^ 12 := Finset.sum_nonneg fun i _ => by positivity
        nlinarith

private theorem phaseCutoff_wk_eq_w (m : Lattice) : phaseCutoffWk m = phaseCutoffW m 0 := by
  simp [phaseCutoffWk, phaseCutoffW]

/-! ### The Fourier facts -/

private theorem phaseCutoff_norm_pow_twelve (a : ℝ) :
    ‖((2 * Real.pi * a * Complex.I : ℂ)) ^ 12‖ = (2 * Real.pi * a) ^ 12 := by
  rw [norm_pow, norm_mul, Complex.norm_I, mul_one,
    show ((2 * Real.pi * a : ℂ)) = ((2 * Real.pi * a : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs]
  exact Even.pow_abs (by decide) _

private theorem phaseCutoff_norm_pow_twelve_int (a : ℤ) :
    ‖((2 * Real.pi * a * Complex.I : ℂ)) ^ 12‖ = (2 * Real.pi * a) ^ 12 := by
  have := phaseCutoff_norm_pow_twelve (a : ℝ)
  push_cast at this
  exact this

/-- **The Fourier facts about a smooth cutoff.** -/
theorem phaseCutoff_chi {χ : Vel → Vel → ℝ} (hχ : Cutoff χ) : ∃ R C : ℝ, PhaseCutoffChi χ R C := by
  set F : Vel × Vel → ℝ := fun z => χ z.1 z.2 with hFdef
  have hF : ContDiff ℝ ∞ F := hχ.smooth
  have hper : ∀ x v (k : Lattice), F (x + lat k, v) = F (x, v) := fun x v k => hχ.periodic x v k
  obtain ⟨R, hR⟩ := hχ.support
  have hz : ∀ x v, R < ‖v‖ → F (x, v) = 0 := hR
  -- bounds for `F` and its twelfth derivatives
  obtain ⟨M0, hM0⟩ := loss_bdd_joint hF.continuous hper hz
  choose Mx hMx using fun i : Fin 3 => loss_bdd_joint (phaseCutoff_Dxn_smooth hF i 12).continuous
    (phaseCutoff_Dxn_periodic hper i 12) (phaseCutoff_Dxn_zero hz i 12)
  choose Mv hMv using fun j : Fin 3 => loss_bdd_joint (phaseCutoff_Dvn_smooth hF j 12).continuous
    (phaseCutoff_Dvn_periodic hper j 12) (phaseCutoff_Dvn_zero hz j 12)
  have hM0n : 0 ≤ M0 := (norm_nonneg _).trans (hM0 0)
  have hMxn : ∀ i, 0 ≤ Mx i := fun i => (norm_nonneg _).trans (hMx i 0)
  have hMvn : ∀ j, 0 ≤ Mv j := fun j => (norm_nonneg _).trans (hMv j 0)
  set V := volume.real (Metric.closedBall (0 : Vel) R)
  have hV : 0 ≤ V := measureReal_nonneg
  set Mt := M0 + ∑ i, Mx i + ∑ j, Mv j
  have hMt0 : M0 ≤ Mt := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hMxn i
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hMvn j
    linarith
  have hMt : 0 ≤ Mt := hM0n.trans hMt0
  set C := 3 ^ 10 * (1 + V) * Mt
  have hcont : Continuous (fun p : Vel × Vel => χ p.1 p.2) := hF.continuous
  -- coefficient identities
  have hxc : ∀ i m v, ‖(2 * Real.pi * m i : ℝ) ^ 12‖ * ‖xCoeff χ m v‖ ≤ Mx i := by
    intro i m v
    have hid := phaseCutoff_Dxn_coeff hF hper i m v 12
    have hb := phaseCutoff_loss_coeff_le (h := fun x => lossDerivIter i 12 F (x, v)) (Mb := Mx i)
      (fun x => by rw [← Real.norm_eq_abs]; exact hMx i _) m
    rw [hid, norm_mul, phaseCutoff_norm_pow_twelve_int] at hb
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hb
  have hpx : ∀ i m μ, ‖(2 * Real.pi * m i : ℝ) ^ 12‖ * ‖phaseCoeff χ m μ‖ ≤ Mx i * V := by
    intro i m μ
    have hid : phaseCoeff (fun x v => lossDerivIter i 12 F (x, v)) m μ =
        (2 * Real.pi * m i * Complex.I) ^ 12 * phaseCoeff χ m μ := by
      unfold phaseCoeff
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      dsimp only
      rw [loss_xCoeff_eq, phaseCutoff_Dxn_coeff hF hper i m v 12, loss_xCoeff_eq]
      ring
    have hb := phaseCutoff_phaseCoeff_le (G := fun x v => lossDerivIter i 12 F (x, v)) (hMxn i)
      (fun x v => by rw [← Real.norm_eq_abs]; exact hMx i _)
      (fun x v hv => phaseCutoff_Dxn_zero hz i 12 x v hv) m μ
    rw [hid, norm_mul, phaseCutoff_norm_pow_twelve_int] at hb
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hb
  have hpv : ∀ j m μ, ‖(2 * Real.pi * μ j : ℝ) ^ 12‖ * ‖phaseCoeff χ m μ‖ ≤ Mv j * V := by
    intro j m μ
    have hcv := (phaseCutoff_Dvn_smooth hF j 12).continuous
    have hid : phaseCoeff (fun x v => phaseCutoff_Dvn j 12 F (x, v)) m μ =
        (2 * Real.pi * μ j * Complex.I) ^ 12 * phaseCoeff χ m μ := by
      rw [phaseCutoff_phaseCoeff_eq_cell hcv (fun z => by rw [← Real.norm_eq_abs]; exact hMv j z)
        (phaseCutoff_Dvn_zero hz j 12) m μ,
        show phaseCoeff χ m μ = phaseCoeff (fun x v => F (x, v)) m μ from rfl,
        phaseCutoff_phaseCoeff_eq_cell hF.continuous (fun z => by rw [← Real.norm_eq_abs]; exact hM0 z)
          hz m μ, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [phaseCutoff_fourier_Dvn hF hz j x μ 12]
      ring
    have hb := phaseCutoff_phaseCoeff_le (G := fun x v => phaseCutoff_Dvn j 12 F (x, v)) (hMvn j)
      (fun x v => by rw [← Real.norm_eq_abs]; exact hMv j _)
      (fun x v hv => phaseCutoff_Dvn_zero hz j 12 x v hv) m μ
    rw [hid, norm_mul, phaseCutoff_norm_pow_twelve] at hb
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hb
  have hx0 : ∀ m v, ‖xCoeff χ m v‖ ≤ M0 := fun m v =>
    phaseCutoff_loss_coeff_le (h := fun x => χ x v) (fun x => by
      rw [← Real.norm_eq_abs]; exact hM0 (x, v)) m
  have hp0 : ∀ m μ, ‖phaseCoeff χ m μ‖ ≤ M0 * V := fun m μ =>
    phaseCutoff_phaseCoeff_le hM0n (fun x v => by rw [← Real.norm_eq_abs]; exact hM0 (x, v)) hz m μ
  -- decay
  have hxdecay : ∀ m v, ‖xCoeff χ m v‖ ≤ C * (phaseCutoffWk m ^ 6)⁻¹ := by
    intro m v
    have hw := phaseCutoff_w_pow_le m 0
    rw [← phaseCutoff_wk_eq_w] at hw
    simp only [PiLp.zero_apply, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, add_zero] at hw
    have hpos := phaseCutoff_wk_pos m
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hs : ∑ i, (2 * Real.pi * m i) ^ 12 * ‖xCoeff χ m v‖ ≤ ∑ i, Mx i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have := hxc i m v
      rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
    have hn := norm_nonneg (xCoeff χ m v)
    have hvj : ∑ j, Mv j ≥ 0 := Finset.sum_nonneg fun j _ => hMvn j
    calc ‖xCoeff χ m v‖ * phaseCutoffWk m ^ 6
        ≤ ‖xCoeff χ m v‖ * (3 ^ 10 * (1 + ∑ i, (2 * Real.pi * m i) ^ 12)) := by gcongr
      _ = 3 ^ 10 * (‖xCoeff χ m v‖ + ∑ i, (2 * Real.pi * m i) ^ 12 * ‖xCoeff χ m v‖) := by
        rw [← Finset.sum_mul]; ring
      _ ≤ 3 ^ 10 * (M0 + ∑ i, Mx i) := by gcongr; exact hx0 m v
      _ ≤ C := by
        simp only [C, Mt]
        nlinarith [mul_nonneg hV (by linarith : 0 ≤ M0 + ∑ i, Mx i + ∑ j, Mv j)]
  have hpdecay : ∀ m μ, ‖phaseCoeff χ m μ‖ ≤ C * (phaseCutoffW m μ ^ 6)⁻¹ := by
    intro m μ
    have hw := phaseCutoff_w_pow_le m μ
    have hpos := phaseCutoff_w_pos m μ
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hs1 : ∑ i, (2 * Real.pi * m i) ^ 12 * ‖phaseCoeff χ m μ‖ ≤ ∑ i, Mx i * V := by
      refine Finset.sum_le_sum fun i _ => ?_
      have := hpx i m μ
      rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
    have hs2 : ∑ j, (2 * Real.pi * μ j) ^ 12 * ‖phaseCoeff χ m μ‖ ≤ ∑ j, Mv j * V := by
      refine Finset.sum_le_sum fun j _ => ?_
      have := hpv j m μ
      rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
    have hn := norm_nonneg (phaseCoeff χ m μ)
    calc ‖phaseCoeff χ m μ‖ * phaseCutoffW m μ ^ 6
        ≤ ‖phaseCoeff χ m μ‖ * (3 ^ 10 * (1 + ∑ i, (2 * Real.pi * m i) ^ 12 +
            ∑ j, (2 * Real.pi * μ j) ^ 12)) := by gcongr
      _ = 3 ^ 10 * (‖phaseCoeff χ m μ‖ + ∑ i, (2 * Real.pi * m i) ^ 12 * ‖phaseCoeff χ m μ‖ +
            ∑ j, (2 * Real.pi * μ j) ^ 12 * ‖phaseCoeff χ m μ‖) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
      _ ≤ 3 ^ 10 * (M0 * V + ∑ i, Mx i * V + ∑ j, Mv j * V) := by
        gcongr; exact hp0 m μ
      _ = 3 ^ 10 * V * Mt := by
        simp only [Mt]; rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
      _ ≤ C := by
        simp only [C]
        nlinarith
  -- integrability of the phase coefficients
  have hpint : ∀ m, Integrable (fun μ => phaseCoeff χ m μ) := by
    intro m
    have hxi : Integrable (fun v => xCoeff χ m v) := by
      refine (xCoeff_continuous hcont m).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Vel) R) fun v hv => ?_
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hv
      simp [xCoeff, hR _ v hv]
    have hC : 0 ≤ C := by positivity
    have hfe : (fun μ => phaseCoeff χ m μ) = 𝓕 (fun v => xCoeff χ m v) := by
      funext μ; rw [fourier_xCoeff, phaseCoeff_eq_phi]
    refine ⟨hfe ▸ (slice_fourier_continuous hxi).aestronglyMeasurable, ?_⟩
    have hle : ∀ μ, ‖phaseCoeff χ m μ‖ₑ ≤
        ENNReal.ofReal C * ENNReal.ofReal ((phaseCutoffWv μ ^ 2)⁻¹) := by
      intro μ
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hC]
      refine ENNReal.ofReal_le_ofReal ((hpdecay m μ).trans ?_)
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
  refine ⟨R, C, ?_⟩
  refine
    { cont := hcont
      zero := hR
      bound := fun x v => ?_
      xdecay := hxdecay
      pdecay := hpdecay
      xinv := fun x v => ?_
      vinv := fun m v => ?_ }
  · rw [← Real.norm_eq_abs]
    refine (hM0 (x, v)).trans (hMt0.trans ?_)
    simp only [C]
    nlinarith
  · have hsum : Summable fun k => ‖lossCoeff (fun x => χ x v) k‖ := by
      refine ((phaseCutoff_wk_inv_summable (p := 6) (by norm_num)).mul_left C).of_nonneg_of_le
        (fun k => norm_nonneg _) fun k => ?_
      rw [← loss_xCoeff_eq]; exact hxdecay k v
    have hcs : Continuous (fun x => χ x v) := hcont.comp (continuous_id.prodMk continuous_const)
    exact loss_inversion hcs (fun x k => hχ.periodic x v k) hsum x
  · have hxi : Integrable (fun v => xCoeff χ m v) := by
      refine (xCoeff_continuous hcont m).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Vel) R) fun v hv => ?_
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hv
      simp [xCoeff, hR _ v hv]
    have hfe : 𝓕 (fun v => xCoeff χ m v) = fun μ => phaseCoeff χ m μ := by
      funext μ; rw [fourier_xCoeff, phaseCoeff_eq_phi]
    have hinv := (xCoeff_continuous hcont m).fourierInv_fourier_eq hxi (hfe ▸ hpint m)
    have := congrFun hinv v
    rw [hfe, Real.fourierInv_eq'] at this
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun μ => ?_)
    simp only [smul_eq_mul]

end BoltzmannBlowup.Torus
