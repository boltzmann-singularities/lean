module

public import BoltzmannBlowup.Torus.Global.GainInversion
public import BoltzmannBlowup.Torus.Fourier.BobylevSlice
public import BoltzmannBlowup.Torus.Fourier.WeightedSup
public import BoltzmannBlowup.Torus.Global.Bobylev

/-!
# The phase coefficients of the gain

The Fourier transform of the gain at mode `k`, bounded at the end of §5.3
(`sec:global`).

* `bobylevSup_gain_phi`: Bobylev's formula `eq:bob` (4.1) for the gain alone,
  for one slice: `Q̂⁺_k(η) = ∑_{p+j=k} ∫ φ_p(η⁺) φ_j(η⁻) dσ̄`, as in
  `fourierBobylev_core` with the velocity identity `fourierBobylev_velocity`.
* `bobylevSup_gain_coef_le`: with the Fourier bound `eq:four` (4.3) with
  constant `N`,
  `‖Q̂⁺_k‖_{L¹_η} ≤ 1024 I₄ N² (b*b)_k (1 + |τK_k|²)⁻¹`, by Peetre's inequality,
  the spherical average of §4.2 and `∫ ⟨η-a⟩⁻⁶ ⟨η⟩⁻² dη ≲ ⟨a⟩⁻²`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-! ### Bobylev's formula for the gain -/

/-- The gain of a phase slice, with the constant kernel. -/
private def bobylevSup_G (h : Vel → Vel → ℝ) (x v : Vel) : ℝ := gain κ (fun _ => h) (fun _ => h) 0 x v

private theorem bobylevSup_G_measurable {h : Vel → Vel → ℝ}
    (hm : Measurable (fun p : Vel × Vel => h p.1 p.2)) :
    Measurable (fun p : Vel × Vel => bobylevSup_G h p.1 p.2) := by
  have hb : BorelGas (fun _ : ℝ => h) := hm.comp (measurable_snd)
  exact Measurable.comp (g := fun z : ℝ × Vel × Vel => gain κ (fun _ => h) (fun _ => h) z.1 z.2.1 z.2.2)
    (f := fun p : Vel × Vel => ((0 : ℝ), p.1, p.2)) (gain_measurable κ hb hb) (by fun_prop)

private theorem bobylevSup_G_enorm_le (h : Vel → Vel → ℝ) (x v : Vel) :
    ‖bobylevSup_G h x v‖ₑ ≤ ∫⁻ z, ‖h x (postV v z.1 z.2.val)‖ₑ * ‖h x (postW v z.1 z.2.val)‖ₑ
      ∂collisionMeasure := by
  unfold bobylevSup_G gain gainTerm
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun z => ?_))
  simp [κ, Kernel.constant, eNorm_mul]

/-- **Bobylev's formula** for the gain of one slice: if `h` is measurable and
`ρ_h ∈ L²(cell)`, the phase coefficient of `Q⁺(h,h)` is `bobylevGain`. -/
private theorem bobylevSup_gain_phi {h : Vel → Vel → ℝ} (hm : Measurable (fun p : Vel × Vel => h p.1 p.2))
    (hρ : ∫⁻ x in cell, fourierBobylevRho h x ^ 2 < ∞) (k : Lattice) (η : Vel) :
    phi (bobylevSup_G h) k η = bobylevGain (fun _ => phi h) k 0 η := by
  have hQm := bobylevSup_G_measurable hm
  have hVm := fourierBobylevV_measurable hm
  have hae := fourierBobylevRho_ae_lt_top hm hρ
  -- Step 1: exchange the velocity and position integrals
  have hQ0 : Measurable (fun q : Vel × Vel => bobylevSup_G h q.2 q.1) :=
    Measurable.comp (g := fun p : Vel × Vel => bobylevSup_G h p.1 p.2)
      (f := fun q : Vel × Vel => (q.2, q.1)) hQm (by fun_prop)
  have hint1 : Integrable (fun q : Vel × Vel => fourierBobylevE η q.1 * (fourierBobylevX k q.2 *
      (bobylevSup_G h q.2 q.1 : ℂ))) (volume.prod (volume.restrict cell)) := by
    refine fourierBobylev_integrable_prod ((fourierBobylevE_measurable_comp measurable_const measurable_fst).mul
      ((fourierBobylevX_measurable_comp k measurable_snd).mul (Complex.measurable_ofReal.comp hQ0))) ?_
    simp only [fourierBobylevE_mul_enorm, fourierBobylevX_mul_enorm]
    rw [lintegral_lintegral_swap hQ0.eNorm.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hρ
    have hu : Measurable (h x) := hm.comp (measurable_const.prodMk measurable_id)
    calc ∫⁻ v, ‖bobylevSup_G h x v‖ₑ ≤ ∫⁻ v, ∫⁻ z, ‖h x (postV v z.1 z.2.val)‖ₑ *
          ‖h x (postW v z.1 z.2.val)‖ₑ ∂collisionMeasure :=
          lintegral_mono fun v => bobylevSup_G_enorm_le h x v
      _ = fourierBobylevRho h x ^ 2 := fourierBobylev_gain_lintegral hu
  have step1 : phi (bobylevSup_G h) k η =
      ∫ x in cell, fourierBobylevX k x * ∫ v, fourierBobylevE η v * (bobylevSup_G h x v : ℂ) := by
    rw [fourierBobylev_phi_eq]
    simp_rw [← integral_const_mul]
    rw [integral_integral_swap (f := fun v x => fourierBobylevE η v * (fourierBobylevX k x * (bobylevSup_G h x v : ℂ)))
      hint1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only
    ring
  set A : Vel → Metric.sphere (0 : Vel) 1 → ℂ := fun x σ => fourierBobylevV (h x) (postV η 0 σ.val)
  set B : Vel → Metric.sphere (0 : Vel) 1 → ℂ := fun x σ => fourierBobylevV (h x) (postW η 0 σ.val)
  have hAm : Measurable (fun q : Vel × Metric.sphere (0 : Vel) 1 => A q.1 q.2) :=
    Measurable.comp (g := fun q : Vel × Vel => fourierBobylevV (h q.1) q.2)
      (f := fun q : Vel × Metric.sphere (0 : Vel) 1 => (q.1, postV η 0 q.2.val)) hVm
      (by unfold postV; fun_prop)
  have hBm : Measurable (fun q : Vel × Metric.sphere (0 : Vel) 1 => B q.1 q.2) :=
    Measurable.comp (g := fun q : Vel × Vel => fourierBobylevV (h q.1) q.2)
      (f := fun q : Vel × Metric.sphere (0 : Vel) 1 => (q.1, postW η 0 q.2.val)) hVm
      (by unfold postW; fun_prop)
  have hABle : ∀ x σ, ‖A x σ * B x σ‖ₑ ≤ fourierBobylevRho h x ^ 2 := fun x σ => by
    rw [eNorm_mul, sq]
    exact mul_le_mul' (fourierBobylevV_enorm_le h x _) (fourierBobylevV_enorm_le h x _)
  -- Step 2: the velocity identity at almost every position
  have step2 : ∫ x in cell, fourierBobylevX k x * ∫ v, fourierBobylevE η v * (bobylevSup_G h x v : ℂ) =
      ∫ x in cell, fourierBobylevX k x * ∫ σ, A x σ * B x σ ∂scattering := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    have hu : Measurable (h x) := fourierBobylev_slice_measurable' hm x
    have hi : Integrable (h x) := fourierBobylev_slice_integrable hm hx
    congr 1
    exact fourierBobylev_velocity hu hi η
  -- Step 3: the product formula on the torus
  have step3 : ∫ x in cell, fourierBobylevX k x * ∫ σ, A x σ * B x σ ∂scattering =
      ∑' p, ∫ σ, phi h p (postV η 0 σ.val) * phi h (k - p) (postW η 0 σ.val) ∂scattering := by
    have hint : Integrable (fun q : Vel × Metric.sphere (0 : Vel) 1 =>
        fourierBobylevX k q.1 * (A q.1 q.2 * B q.1 q.2)) ((volume.restrict cell).prod scattering) := by
      refine fourierBobylev_integrable_prod ((fourierBobylevX_measurable_comp k measurable_fst).mul (hAm.mul hBm)) ?_
      simp only [fourierBobylevX_mul_enorm']
      refine lt_of_le_of_lt (lintegral_mono fun x => (lintegral_mono fun σ => hABle x σ).trans
        (le_of_eq (by rw [lintegral_const, measure_univ, mul_one]))) hρ
    have hphi : ∀ p : Lattice, Measurable (fun σ : Metric.sphere (0 : Vel) 1 =>
        phi h p (postV η 0 σ.val) * phi h (k - p) (postW η 0 σ.val)) := fun p =>
      ((fourierBobylev_phi_measurable hm hρ p).comp (by unfold postV; fun_prop)).mul
        ((fourierBobylev_phi_measurable hm hρ (k - p)).comp (by unfold postW; fun_prop))
    have hsum : ∀ σ : Metric.sphere (0 : Vel) 1,
        ∑' p : Lattice, ‖phi h p (postV η 0 σ.val) * phi h (k - p) (postW η 0 σ.val)‖ₑ ≤
          2 * ∫⁻ x in cell, fourierBobylevRho h x ^ 2 := by
      intro σ
      simp_rw [fourierBobylev_phi_eq_C hm hρ, eNorm_mul]
      refine (fourierBobylev_torus_bound (fourierBobylevV_measurable' hm _) (fourierBobylevV_measurable' hm _)
        (fourierBobylevV_memLp hm hρ _) (fourierBobylevV_memLp hm hρ _) k).trans ?_
      rw [two_mul]
      exact add_le_add (fourierBobylevV_sq_le h _) (fourierBobylevV_sq_le h _)
    calc ∫ x in cell, fourierBobylevX k x * ∫ σ, A x σ * B x σ ∂scattering
        = ∫ x in cell, ∫ σ, fourierBobylevX k x * (A x σ * B x σ) ∂scattering := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          exact (integral_const_mul (μ := scattering) _ _).symm
      _ = ∫ σ, (∫ x in cell, fourierBobylevX k x * (A x σ * B x σ)) ∂scattering :=
          integral_integral_swap (f := fun x σ => fourierBobylevX k x * (A x σ * B x σ)) hint
      _ = ∫ σ, ∑' p, phi h p (postV η 0 σ.val) * phi h (k - p) (postW η 0 σ.val) ∂scattering := by
          refine integral_congr_ae (ae_of_all _ fun σ => ?_)
          simp_rw [fourierBobylev_phi_eq_C hm hρ]
          exact ((fourierBobylev_torus_hasSum (fourierBobylevV_measurable' hm _) (fourierBobylevV_measurable' hm _)
            (fourierBobylevV_memLp hm hρ _) (fourierBobylevV_memLp hm hρ _) k).tsum_eq).symm
      _ = ∑' p, ∫ σ, phi h p (postV η 0 σ.val) * phi h (k - p) (postW η 0 σ.val) ∂scattering := by
          refine integral_tsum (fun p => (hphi p).aestronglyMeasurable) ?_
          rw [← lintegral_tsum (fun p => (hphi p).eNorm.aemeasurable)]
          have hc : ∫⁻ _ : Metric.sphere (0 : Vel) 1, (2 * ∫⁻ x in cell, fourierBobylevRho h x ^ 2)
              ∂scattering = 2 * ∫⁻ x in cell, fourierBobylevRho h x ^ 2 := by
            rw [lintegral_const, measure_univ, mul_one]
          refine ne_top_of_le_ne_top ?_ ((lintegral_mono hsum).trans hc.le)
          exact ENNReal.mul_ne_top (by norm_num) hρ.ne
  rw [step1, step2, step3]
  rfl

/-- `fourierSlice = phi` for functions integrable on `𝕋³ × ℝ³`. -/
private theorem bobylevSup_fourierSlice_eq_phi {f : Vel → Vel → ℝ}
    (hm : Measurable (fun p : Vel × Vel => f p.1 p.2))
    (hi : Integrable (fun z : Vel × Vel => f z.1 z.2) phase) (k : Lattice) (η : Vel) :
    fourierSlice f k η = phi f k η := by
  have hF : Integrable (fun z : Vel × Vel => fourierBobylevX k z.1 * (fourierBobylevE η z.2 * (f z.1 z.2 : ℂ)))
      phase := by
    refine hi.norm.mono' (((fourierBobylevX_measurable_comp k measurable_fst).mul
      ((fourierBobylevE_measurable_comp measurable_const measurable_snd).mul
        (Complex.measurable_ofReal.comp hm))).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    rw [norm_mul, norm_mul, norm_fourierBobylevX, norm_fourierBobylevE, one_mul, one_mul, Complex.norm_real]
  unfold fourierSlice
  rw [fourierBobylev_phi_eq]
  have h1 : ∀ z : Vel × Vel, Complex.exp (-(((2 * Real.pi * ⟪lat k, z.1⟫ + ⟪η, z.2⟫ : ℝ) : ℂ)) *
      Complex.I) * (f z.1 z.2 : ℂ) = fourierBobylevX k z.1 * (fourierBobylevE η z.2 * (f z.1 z.2 : ℂ)) := by
    intro z
    simp only [fourierBobylevX, fourierBobylevE]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [h1]
  rw [integral_prod _ hF, integral_integral_swap
    (f := fun x v => fourierBobylevX k x * (fourierBobylevE η v * (f x v : ℂ))) hF]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  ring

/-! ### Pointwise bounds -/

/-- The weight `(1+|y|²)^{-1}`. -/
def bobylevSupWt (y : Vel) : ℝ := (1 + ‖y‖ ^ 2)⁻¹

/-- The weight `(1+|y|²)⁻¹` is non-negative. -/
theorem bobylevSup_wt_nonneg (y : Vel) : 0 ≤ bobylevSupWt y := by unfold bobylevSupWt; positivity

private theorem br6_measurable : Measurable (fun y : Vel => bracket y ^ (-6 : ℝ)) := by
  have : (fun y : Vel => bracket y ^ (-6 : ℝ)) = fun y => ((1 + ‖y‖ ^ 2) ^ 3)⁻¹ :=
    funext fourierBobylev_br6_eq_inv
  rw [this]; fun_prop

private theorem br6_nonneg (y : Vel) : 0 ≤ bracket y ^ (-6 : ℝ) :=
  Real.rpow_nonneg (bracket_pos y).le _

private theorem Kf_sub (k p : Lattice) : Kf (k - p) = Kf k - Kf p := by
  rw [Kf, Kf, Kf, fourierBobylev_lat_sub, smul_sub]

private theorem prod_le {p j : Lattice} {a b ζ : Vel} (h : a + b = ζ) :
    ENNReal.ofReal (bk p * bracket a ^ (-6 : ℝ)) * ENNReal.ofReal (bk j * bracket b ^ (-6 : ℝ)) ≤
      ENNReal.ofReal (64 * (bk p * bk j * bracket ζ ^ (-6 : ℝ))) *
        (ENNReal.ofReal (bracket a ^ (-6 : ℝ)) + ENNReal.ofReal (bracket b ^ (-6 : ℝ))) := by
  have hp := bk_pos p
  have hj := bk_pos j
  have ha := br6_nonneg a
  have hb := br6_nonneg b
  have hz := br6_nonneg ζ
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add ha hb,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := fourierBobylev_peetre a b
  rw [h] at this
  calc bk p * bracket a ^ (-6 : ℝ) * (bk j * bracket b ^ (-6 : ℝ))
      = bk p * bk j * (bracket a ^ (-6 : ℝ) * bracket b ^ (-6 : ℝ)) := by ring
    _ ≤ bk p * bk j * (64 * bracket ζ ^ (-6 : ℝ) * (bracket a ^ (-6 : ℝ) +
          bracket b ^ (-6 : ℝ))) := by gcongr
    _ = _ := by ring

private theorem sphere_half_le (c η : Vel) :
    ∫⁻ σ, ENNReal.ofReal (bracket (c + (‖η‖ / 2) • σ.val) ^ (-6 : ℝ)) ∂scattering ≤
      ENNReal.ofReal (4 * bobylevSupWt η) := by
  refine (fourierBobylev_sphere_le c (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
  unfold bobylevSupWt
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [sq_nonneg ‖η‖]

/-- The gain part of the majorant at one time (`gain_le` of `Torus/Global/BilinearHalfLine.lean`). -/
private theorem gain_le (k p : Lattice) (s : ℝ) (ζ : Vel) :
    ∫⁻ σ, ENNReal.ofReal (bk p * bracket (postV (ζ + τ s • Kf k) 0 σ.val - τ s • Kf p) ^
        (-6 : ℝ)) * ENNReal.ofReal (bk (k - p) *
        bracket (postW (ζ + τ s • Kf k) 0 σ.val - τ s • Kf (k - p)) ^ (-6 : ℝ)) ∂scattering ≤
      ENNReal.ofReal (512 * (bk p * bk (k - p) * bracket ζ ^ (-6 : ℝ)) *
        bobylevSupWt (ζ + τ s • Kf k)) := by
  set η := ζ + τ s • Kf k
  set c := ENNReal.ofReal (64 * (bk p * bk (k - p) * bracket ζ ^ (-6 : ℝ)))
  have hA : ∀ σ : Metric.sphere (0 : Vel) 1, postV η 0 σ.val - τ s • Kf p =
      ((1 / 2 : ℝ) • η - τ s • Kf p) + (‖η‖ / 2) • σ.val := by
    intro σ; simp only [postV, add_zero, sub_zero]; module
  have hB : ∀ σ : Metric.sphere (0 : Vel) 1, postW η 0 σ.val - τ s • Kf (k - p) =
      ((1 / 2 : ℝ) • η - τ s • Kf (k - p)) + (‖η‖ / 2) • (-σ).val := by
    intro σ; simp only [postW, add_zero, sub_zero, coe_neg_sphere]; module
  have hsum : ∀ σ : Metric.sphere (0 : Vel) 1, (postV η 0 σ.val - τ s • Kf p) +
      (postW η 0 σ.val - τ s • Kf (k - p)) = ζ := by
    intro σ
    simp only [postV, postW, add_zero, sub_zero, η, Kf_sub]
    module
  have hG : ∀ c' : Vel, Measurable (fun σ : Metric.sphere (0 : Vel) 1 =>
      ENNReal.ofReal (bracket (c' + (‖η‖ / 2) • σ.val) ^ (-6 : ℝ))) := fun c' =>
    ENNReal.measurable_ofReal.comp (br6_measurable.comp (by fun_prop))
  have h1 : ∫⁻ σ, ENNReal.ofReal (bracket (postV η 0 σ.val - τ s • Kf p) ^ (-6 : ℝ))
      ∂scattering ≤ ENNReal.ofReal (4 * bobylevSupWt η) := by
    simp_rw [hA]; exact sphere_half_le _ η
  have h2 : ∫⁻ σ, ENNReal.ofReal (bracket (postW η 0 σ.val - τ s • Kf (k - p)) ^ (-6 : ℝ))
      ∂scattering ≤ ENNReal.ofReal (4 * bobylevSupWt η) := by
    simp_rw [hB]
    rw [measurePreserving_scattering_neg.lintegral_comp (hG _)
      (f := fun σ => ENNReal.ofReal (bracket (((1 / 2 : ℝ) • η - τ s • Kf (k - p)) +
        (‖η‖ / 2) • σ.val) ^ (-6 : ℝ)))]
    exact sphere_half_le _ η
  have hmA : Measurable (fun σ : Metric.sphere (0 : Vel) 1 =>
      ENNReal.ofReal (bracket (postV η 0 σ.val - τ s • Kf p) ^ (-6 : ℝ))) :=
    ENNReal.measurable_ofReal.comp (br6_measurable.comp (by unfold postV; fun_prop))
  have hw := bobylevSup_wt_nonneg η
  calc _ ≤ ∫⁻ σ, c * (ENNReal.ofReal (bracket (postV η 0 σ.val - τ s • Kf p) ^ (-6 : ℝ)) +
          ENNReal.ofReal (bracket (postW η 0 σ.val - τ s • Kf (k - p)) ^ (-6 : ℝ)))
          ∂scattering := lintegral_mono fun σ => prod_le (hsum σ)
    _ = c * ((∫⁻ σ, ENNReal.ofReal (bracket (postV η 0 σ.val - τ s • Kf p) ^ (-6 : ℝ))
          ∂scattering) + ∫⁻ σ, ENNReal.ofReal (bracket (postW η 0 σ.val - τ s • Kf (k - p)) ^
          (-6 : ℝ)) ∂scattering) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hmA]
    _ ≤ c * (ENNReal.ofReal (4 * bobylevSupWt η) + ENNReal.ofReal (4 * bobylevSupWt η)) := by gcongr
    _ = _ := by
        have hb := bk_pos p; have hb' := bk_pos (k - p); have hz := br6_nonneg ζ
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul
          (by positivity)]
        congr 1; ring

/-! ### The bounds on the coefficients of the gain -/

/-- The constant `I₄ = ∫ (1+|u|²)⁻² du`. -/
def bobylevSupI4 : ℝ := ∫ u : Vel, (1 + ‖u‖ ^ 2) ^ (-(4 : ℝ) / 2)

private theorem bobylevSup_I4_integrable : Integrable (fun u : Vel => (1 + ‖u‖ ^ 2) ^ (-(4 : ℝ) / 2)) :=
  integrable_rpow_neg_one_add_norm_sq (by rw [finrank_euclideanSpace_fin]; norm_num)

/-- `I₄ ≥ 0`. -/
theorem bobylevSup_I4_nonneg : 0 ≤ bobylevSupI4 :=
  integral_nonneg fun u => by positivity

/-- `∫ ⟨η - a⟩⁻⁶ (1+|η|²)⁻¹ dη ≤ 2 I₄ (1+|a|²)⁻¹`. -/
private theorem bobylevSup_conv_L1 (a : Vel) :
    ∫⁻ η, ENNReal.ofReal (bracket (η - a) ^ (-6 : ℝ) * bobylevSupWt η) ≤
      ENNReal.ofReal (2 * bobylevSupI4 * bobylevSupWt a) := by
  have hpt : ∀ η : Vel, bracket (η - a) ^ (-6 : ℝ) * bobylevSupWt η ≤
      2 * bobylevSupWt a * (1 + ‖η - a‖ ^ 2) ^ (-(4 : ℝ) / 2) := by
    intro η
    rw [fourierBobylev_br6_eq_inv, bobylevSupWt, bobylevSupWt, show (-(4 : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_natCast]
    set Y := ‖η - a‖ ^ 2
    set E := ‖η‖ ^ 2
    set A := ‖a‖ ^ 2
    have hY : 0 ≤ Y := sq_nonneg _
    have hE : 0 ≤ E := sq_nonneg _
    have hA : A ≤ 2 * Y + 2 * E := by
      have h1 : ‖a‖ ≤ ‖η - a‖ + ‖η‖ := by
        have := norm_sub_le η (η - a); simp at this; linarith
      have h2 : ‖a‖ ^ 2 ≤ (‖η - a‖ + ‖η‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖η - a‖ - ‖η‖)]
    have hrw1 : ((1 + Y) ^ 3)⁻¹ * (1 + E)⁻¹ = 1 / ((1 + Y) ^ 3 * (1 + E)) := by
      field_simp
    have hrw2 : 2 * (1 + A)⁻¹ * ((1 + Y) ^ 2)⁻¹ = 2 / ((1 + A) * (1 + Y) ^ 2) := by
      field_simp
    rw [hrw1, hrw2, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hY1 : 0 < (1 + Y) ^ 2 := by positivity
    have key : 1 + A ≤ 2 * ((1 + Y) * (1 + E)) := by nlinarith
    calc (1 + A) * (1 + Y) ^ 2 ≤ 2 * ((1 + Y) * (1 + E)) * (1 + Y) ^ 2 :=
          mul_le_mul_of_nonneg_right key hY1.le
      _ = 2 * ((1 + Y) ^ 3 * (1 + E)) := by ring
  have hint : Integrable (fun η : Vel => 2 * bobylevSupWt a * (1 + ‖η - a‖ ^ 2) ^ (-(4 : ℝ) / 2)) :=
    (bobylevSup_I4_integrable.comp_sub_right a).const_mul _
  calc ∫⁻ η, ENNReal.ofReal (bracket (η - a) ^ (-6 : ℝ) * bobylevSupWt η)
      ≤ ∫⁻ η, ENNReal.ofReal (2 * bobylevSupWt a * (1 + ‖η - a‖ ^ 2) ^ (-(4 : ℝ) / 2)) :=
        lintegral_mono fun η => ENNReal.ofReal_le_ofReal (hpt η)
    _ = ENNReal.ofReal (2 * bobylevSupI4 * bobylevSupWt a) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun η => by
          have := bobylevSup_wt_nonneg a; positivity), integral_const_mul,
          integral_sub_right_eq_self (fun u : Vel => (1 + ‖u‖ ^ 2) ^ (-(4 : ℝ) / 2)) a]
        rw [bobylevSupI4]; ring_nf

namespace BobylevSupSlice

variable {g : Vel → Vel → ℝ}

/-- The Fourier bound in the notation of §4. -/
private theorem phi_le (hg : BobylevSupSlice g) {N t : ℝ} (hF : FourierBound N g t) (p : Lattice)
    (ξ : Vel) :
    ‖phi g p ξ‖ₑ ≤ ENNReal.ofReal (N * (bk p * bracket (ξ - τ t • Kf p) ^ (-6 : ℝ))) := by
  rw [← bobylevSup_fourierSlice_eq_phi hg.cont.measurable hg.phase_integrable, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := hF p ξ
  rw [bobylev_smul_lat] at h
  have hb := gronwall_br_pos (ξ - τ t • Kf p)
  rw [Real.rpow_neg hb.le, show ((6 : ℝ)) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    bk_eq_bB, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact h

/-- The pointwise bound on the gain coefficients. -/
private theorem gainhat_le (hg : BobylevSupSlice g) {N t : ℝ} (hN : 0 ≤ N) (hF : FourierBound N g t)
    (k : Lattice) (η : Vel) :
    ‖bobylevGain (fun _ => phi g) k 0 η‖ₑ ≤ ENNReal.ofReal (512 * N ^ 2 *
      (∑' p, bk p * bk (k - p)) * bracket (η - τ t • Kf k) ^ (-6 : ℝ) * bobylevSupWt η) := by
  set ζ := η - τ t • Kf k
  have hη : η = ζ + τ t • Kf k := by simp [ζ]
  have hterm : ∀ p : Lattice, ‖∫ σ, phi g p (postV η 0 σ.val) * phi g (k - p) (postW η 0 σ.val)
      ∂scattering‖ₑ ≤ ENNReal.ofReal (N ^ 2 * (512 * (bk p * bk (k - p) *
        bracket ζ ^ (-6 : ℝ)) * bobylevSupWt η)) := by
    intro p
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    calc ∫⁻ σ, ‖phi g p (postV η 0 σ.val) * phi g (k - p) (postW η 0 σ.val)‖ₑ ∂scattering
        ≤ ∫⁻ σ, ENNReal.ofReal (N ^ 2) * (ENNReal.ofReal (bk p *
            bracket (postV (ζ + τ t • Kf k) 0 σ.val - τ t • Kf p) ^ (-6 : ℝ)) *
            ENNReal.ofReal (bk (k - p) *
            bracket (postW (ζ + τ t • Kf k) 0 σ.val - τ t • Kf (k - p)) ^ (-6 : ℝ)))
            ∂scattering := by
          refine lintegral_mono fun σ => ?_
          rw [eNorm_mul, ← hη]
          refine (mul_le_mul' (hg.phi_le hF p _) (hg.phi_le hF (k - p) _)).trans (le_of_eq ?_)
          have := bk_pos p; have := bk_pos (k - p)
          have := br6_nonneg (postV η 0 σ.val - τ t • Kf p)
          have := br6_nonneg (postW η 0 σ.val - τ t • Kf (k - p))
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ = ENNReal.ofReal (N ^ 2) * ∫⁻ σ, ENNReal.ofReal (bk p *
            bracket (postV (ζ + τ t • Kf k) 0 σ.val - τ t • Kf p) ^ (-6 : ℝ)) *
            ENNReal.ofReal (bk (k - p) *
            bracket (postW (ζ + τ t • Kf k) 0 σ.val - τ t • Kf (k - p)) ^ (-6 : ℝ))
            ∂scattering := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (N ^ 2) * ENNReal.ofReal (512 * (bk p * bk (k - p) *
            bracket ζ ^ (-6 : ℝ)) * bobylevSupWt (ζ + τ t • Kf k)) :=
          mul_le_mul' le_rfl (gain_le k p t ζ)
      _ = _ := by
          rw [← hη, ← ENNReal.ofReal_mul (sq_nonneg N)]
  have hnn : ∀ p : Lattice, 0 ≤ N ^ 2 * (512 * (bk p * bk (k - p) * bracket ζ ^ (-6 : ℝ)) *
      bobylevSupWt η) := fun p => by
    have := bk_pos p; have := bk_pos (k - p); have := br6_nonneg ζ; have := bobylevSup_wt_nonneg η
    positivity
  have hsumm : Summable (fun p : Lattice => N ^ 2 * (512 * (bk p * bk (k - p) *
      bracket ζ ^ (-6 : ℝ)) * bobylevSupWt η)) := by
    have := ((bobylev_summable_conv k).mul_right (bracket ζ ^ (-6 : ℝ))).mul_left 512
      |>.mul_right (bobylevSupWt η) |>.mul_left (N ^ 2)
    exact this
  calc ‖bobylevGain (fun _ => phi g) k 0 η‖ₑ
      ≤ ∑' p, ‖∫ σ, phi g p (postV η 0 σ.val) * phi g (k - p) (postW η 0 σ.val)
          ∂scattering‖ₑ := eNorm_tsum_le_tsum_eNorm
    _ ≤ ∑' p, ENNReal.ofReal (N ^ 2 * (512 * (bk p * bk (k - p) *
          bracket ζ ^ (-6 : ℝ)) * bobylevSupWt η)) := tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' p, N ^ 2 * (512 * (bk p * bk (k - p) *
          bracket ζ ^ (-6 : ℝ)) * bobylevSupWt η)) := (ENNReal.ofReal_tsum_of_nonneg hnn hsumm).symm
    _ = _ := by
        congr 1
        rw [show (fun p : Lattice => N ^ 2 * (512 * (bk p * bk (k - p) * bracket ζ ^ (-6 : ℝ)) *
            bobylevSupWt η)) = fun p => (512 * N ^ 2 * bracket ζ ^ (-6 : ℝ) * bobylevSupWt η) *
            (bk p * bk (k - p)) by funext p; ring, tsum_mul_left]
        ring

/-- `ρ_g ∈ L²(cell)`. -/
private theorem rho_sq (hg : BobylevSupSlice g) : ∫⁻ x in cell, fourierBobylevRho g x ^ 2 < ∞ := by
  obtain ⟨Mρ, hMρ⟩ := hg.dens
  have he : ∀ x, fourierBobylevRho g x ≤ ENNReal.ofReal Mρ := fun x => by
    unfold fourierBobylevRho
    have : ∀ w, ‖g x w‖ₑ = ENNReal.ofReal (g x w) := fun w => Real.eNorm_of_nonneg (hg.nonneg _ _)
    simp_rw [this]; exact hMρ x
  calc ∫⁻ x in cell, fourierBobylevRho g x ^ 2 ≤ ∫⁻ _x in cell, ENNReal.ofReal Mρ ^ 2 :=
        lintegral_mono fun x => pow_le_pow_left' (he x) 2
    _ < ∞ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) gronwall_cell_finite

/-- §5.3: the `L¹_η` norms of the phase coefficients of the gain,
`‖Q̂⁺_k‖_{L¹_η} ≤ 1024 I₄ N² (b*b)_k (1 + |τ K_k|²)⁻¹`. -/
theorem gain_coef_L1 (hg : BobylevSupSlice g) {N t : ℝ} (hN : 0 ≤ N) (hF : FourierBound N g t)
    (k : Lattice) :
    ∫⁻ η, ‖fourierSlice (bobylevSupQ g) k η‖ₑ ≤ ENNReal.ofReal (1024 * bobylevSupI4 * N ^ 2 *
      (∑' p, bk p * bk (k - p)) * bobylevSupWt (τ t • Kf k)) := by
  have hQG : bobylevSupQ g = bobylevSup_G g := by
    funext x v
    exact (bobylevSup_gain_eq_Q (G := fun _ => g) (t := 0) hg x v).symm
  have hcoef : ∀ η, fourierSlice (bobylevSupQ g) k η = bobylevGain (fun _ => phi g) k 0 η := by
    intro η
    rw [bobylevSup_fourierSlice_eq_phi hg.Q_meas hg.Q_phase_integrable, hQG]
    exact bobylevSup_gain_phi hg.cont.measurable hg.rho_sq k η
  simp_rw [hcoef]
  set c : ℝ := 512 * N ^ 2 * (∑' p, bk p * bk (k - p)) with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ ∑' p, bk p * bk (k - p) := tsum_nonneg fun p => (mul_pos (bk_pos p) (bk_pos (k - p))).le
    positivity
  calc ∫⁻ η, ‖bobylevGain (fun _ => phi g) k 0 η‖ₑ
      ≤ ∫⁻ η, ENNReal.ofReal c * ENNReal.ofReal (bracket (η - τ t • Kf k) ^ (-6 : ℝ) *
          bobylevSupWt η) := by
        refine lintegral_mono fun η => (hg.gainhat_le hN hF k η).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul hc0]; congr 1; ring
    _ = ENNReal.ofReal c * ∫⁻ η, ENNReal.ofReal (bracket (η - τ t • Kf k) ^ (-6 : ℝ) *
          bobylevSupWt η) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal (2 * bobylevSupI4 * bobylevSupWt (τ t • Kf k)) :=
        mul_le_mul' le_rfl (bobylevSup_conv_L1 _)
    _ = _ := by
        rw [← ENNReal.ofReal_mul hc0]; congr 1; rw [hc]; ring

end BobylevSupSlice

end BoltzmannBlowup.Torus
