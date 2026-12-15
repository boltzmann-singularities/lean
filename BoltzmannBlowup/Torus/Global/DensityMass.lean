module

public import BoltzmannBlowup.Torus.Global.BoundedFourier

/-!
# The density is close to the mass for large times

A step of the uniform supremum bound in §5.3 (`sec:global`). For a
continuous, periodic, non-negative phase slice `g` with bounded density, the
profile bound and the Fourier bound `eq:four` (4.3) at a time `t ≥ 2`, the
density is at least `m - C N/(t-1)⁶`, where `m = ∬ g`.

The density need not be continuous. We work with the damped densities
`ρ_b(x) = ∫ g(x,w) e^{-|w|²/4b} dw ≤ ρ(x)`, which are continuous by dominated
convergence. Writing `e^{-|w|²/4b}` as the Fourier transform of a Gaussian,
the spatial Fourier coefficients of `ρ_b` are Gaussian averages of `φ_k`
(`bobylevSup_rho_coef`), bounded by `C N b_k ⟨τ K_k⟩⁻⁶` uniformly in `b ≥ 1`
(`bobylevSup_rho_coef_le`). The mean `∬ g e^{-|w|²/4b}` tends to `m`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-! ### Brackets -/

private theorem bobylevSup_bracket_le_two {x y : Vel} (h : ‖x‖ ≤ 2 * ‖y‖) :
    bracket x ≤ 2 * bracket y := by
  unfold bracket
  rw [show (2 : ℝ) = Real.sqrt 4 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num)]
  refine Real.sqrt_le_sqrt ?_
  have := norm_nonneg x
  nlinarith

/-- Peetre's inequality `⟨a⟩^{-6} ⟨b⟩^{-6} ≤ 2⁶ ⟨a+b⟩^{-6}` (as `bobylev_peetre`). -/
private theorem bobylevSup_peetre (a b : Vel) :
    (bracket a ^ 6)⁻¹ * (bracket b ^ 6)⁻¹ ≤ 2 ^ 6 * (bracket (a + b) ^ 6)⁻¹ := by
  have h1a : 1 ≤ bracket a ^ 6 := one_le_pow₀ (gronwall_one_le_br a)
  have h1b : 1 ≤ bracket b ^ 6 := one_le_pow₀ (gronwall_one_le_br b)
  have key : ∀ x y : Vel, ‖x + y‖ ≤ 2 * ‖x‖ →
      (bracket x ^ 6)⁻¹ ≤ 2 ^ 6 * (bracket (x + y) ^ 6)⁻¹ := fun x y h => by
    have h2 := bobylevSup_bracket_le_two h
    have hx := gronwall_br_pos x
    have hxy := gronwall_br_pos (x + y)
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

/-- A non-zero lattice point has norm at least one. -/
private theorem bobylevSup_one_le_norm_lat {m : Lattice} (hm : m ≠ 0) : 1 ≤ ‖lat m‖ := by
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra h
    exact hm (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
  refine le_trans ?_ (loss_abs_le_norm_lat m i)
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hi

/-! ### Gaussians -/

/-- The Gaussian `e^{-b|v|²}` is integrable. -/
theorem bobylevSup_gauss_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : Vel => Real.exp (-b * ‖v‖ ^ 2)) := by
  have := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Vel) (b := (b : ℂ))
    (by simpa using hb) 0 0).norm
  refine this.congr (ae_of_all _ fun v => ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp]
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- `∫ e^{-b|v|²} dv = (π/b)^{3/2}`. -/
theorem bobylevSup_gauss_integral {b : ℝ} (hb : 0 < b) :
    ∫ v : Vel, Real.exp (-b * ‖v‖ ^ 2) = (Real.pi / b) ^ (3 / 2 : ℝ) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_euclideanSpace_fin]
  norm_num

/-- The Fourier transform of a Gaussian:
`∫ e^{-b|η|²} e^{-iη·w} dη = (π/b)^{3/2} e^{-|w|²/4b}`. -/
theorem bobylevSup_gauss_ft {b : ℝ} (hb : 0 < b) (w : Vel) :
    ∫ η : Vel, (Real.exp (-b * ‖η‖ ^ 2) : ℂ) * Complex.exp (-((⟪η, w⟫ : ℝ) : ℂ) * Complex.I) =
      (((Real.pi / b) ^ (3 / 2 : ℝ) * Real.exp (-(‖w‖ ^ 2 / (4 * b))) : ℝ) : ℂ) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Vel) (b := (b : ℂ))
    (by simpa using hb) (-Complex.I) w
  rw [finrank_euclideanSpace_fin] at h
  have h1 : ∀ η : Vel, (Real.exp (-b * ‖η‖ ^ 2) : ℂ) *
      Complex.exp (-((⟪η, w⟫ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-(b : ℂ) * (‖η‖ : ℂ) ^ 2 + -Complex.I * ((⟪w, η⟫ : ℝ) : ℂ)) := by
    intro η
    rw [Complex.ofReal_exp, ← Complex.exp_add, real_inner_comm]
    push_cast; ring_nf
  simp_rw [h1]
  rw [h]
  push_cast
  rw [Complex.ofReal_cpow (by positivity)]
  congr 1
  · push_cast; ring_nf
  · congr 1
    rw [neg_sq, Complex.I_sq]
    field_simp

/-- `⟨η⟩⁶ ≤ 216 e^{|η|²/2}`. -/
private theorem bobylevSup_br6_le_exp (η : Vel) : bracket η ^ 6 ≤ 216 * Real.exp (‖η‖ ^ 2 / 2) := by
  have h6 : bracket η ^ 6 = (1 + ‖η‖ ^ 2) ^ 3 := by
    rw [show bracket η ^ 6 = (bracket η ^ 2) ^ 3 by ring, bracket_sq]
  set u := ‖η‖ ^ 2
  have hu : 0 ≤ u := sq_nonneg _
  have he : 1 + u / 6 ≤ Real.exp (u / 6) := by
    have := Real.add_one_le_exp (u / 6); linarith
  have he3 : Real.exp (u / 2) = Real.exp (u / 6) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h6, he3]
  have : (1 + u / 6) ^ 3 ≤ Real.exp (u / 6) ^ 3 := pow_le_pow_left₀ (by positivity) he 3
  nlinarith [pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 + u) (show 1 + u ≤ 6 * (1 + u / 6) by
    linarith) 3]

/-! ### The damped density -/

/-- The velocity weight `e^{-|w|²/4b}`. -/
private def bobylevSup_om (b : ℝ) (w : Vel) : ℝ := Real.exp (-(‖w‖ ^ 2 / (4 * b)))

/-- The damped density `ρ_b(x) = ∫ g(x,w) e^{-|w|²/4b} dw`. -/
private def bobylevSup_rho (g : Vel → Vel → ℝ) (b : ℝ) (x : Vel) : ℝ := ∫ w, g x w * bobylevSup_om b w

/-- The spatial phase `e^{-2πi k·x}`. -/
def bobylevSupEk (k : Lattice) (x : Vel) : ℂ :=
  Complex.exp (-(((2 * Real.pi * ⟪lat k, x⟫ : ℝ)) : ℂ) * Complex.I)

private theorem bobylevSup_om_pos (b : ℝ) (w : Vel) : 0 < bobylevSup_om b w := Real.exp_pos _

private theorem bobylevSup_om_le_one {b : ℝ} (hb : 0 < b) (w : Vel) : bobylevSup_om b w ≤ 1 := by
  rw [bobylevSup_om, Real.exp_le_one_iff, neg_nonpos]; positivity

private theorem bobylevSup_om_integrable {b : ℝ} (hb : 0 < b) : Integrable (bobylevSup_om b) := by
  refine (bobylevSup_gauss_integrable (b := 1 / (4 * b)) (by positivity)).congr
    (ae_of_all _ fun w => ?_)
  simp only [bobylevSup_om]; congr 1; field_simp

/-- The characters have modulus one. -/
theorem bobylevSup_norm_ek (k : Lattice) (x : Vel) : ‖bobylevSupEk k x‖ = 1 := by
  rw [bobylevSupEk, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

/-- The characters are continuous. -/
theorem bobylevSup_ek_continuous (k : Lattice) : Continuous (bobylevSupEk k) := by
  unfold bobylevSupEk; fun_prop

/-- Cube integrals are cell integrals. -/
private theorem bobylevSup_cube_cell (f : Vel → ℂ) :
    ∫ y in gronwallCube, f (WithLp.toLp 2 y) = ∫ x in cell, f x := by
  have hemb := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
  have hpre := (PiLp.volume_preserving_toLp (Fin 3)).setIntegral_preimage_emb hemb f cell
  rw [← hpre]
  have hset : (WithLp.toLp 2 : (Fin 3 → ℝ) → Vel) ⁻¹' cell =
      Set.pi univ (fun _ => Ico (0 : ℝ) 1) := by
    ext y; simp [cell]
  have hcube : gronwallCube = Set.pi univ (fun _ => Ioc (0 : ℝ) 1) := by
    ext y; simp [gronwallCube]
  have hae : (Set.pi univ fun _ : Fin 3 => Ico (0 : ℝ) 1) =ᵐ[volume]
      (Set.pi univ fun _ : Fin 3 => Ioc (0 : ℝ) 1) := by
    rw [volume_pi]; exact Measure.ae_eq_set_pi fun i _ => Ico_ae_eq_Ioc
  rw [hset, hcube, setIntegral_congr_set hae]

/-- The coefficient of a function of `x ∈ Vel` on the cube is its cell coefficient. -/
theorem bobylevSup_coef_eq_cell (h : Vel → ℝ) (k : Lattice) :
    bobylevSupCoef (fun y => h (WithLp.toLp 2 y)) k = ∫ x in cell, bobylevSupEk k x * (h x : ℂ) := by
  rw [← bobylevSup_cube_cell]
  unfold bobylevSupCoef bobylevSupEk
  congr 1; funext y
  have hinner : ⟪lat k, WithLp.toLp 2 y⟫ = ∑ i, (k i : ℝ) * y i := by
    simp [PiLp.inner_apply, lat, mul_comm]
  rw [hinner]

/-! ### Slices -/

/-- The standing hypotheses on a phase slice. -/
structure BobylevSupSlice (g : Vel → Vel → ℝ) : Prop where
  /-- Joint continuity. -/
  cont : Continuous (fun z : Vel × Vel => g z.1 z.2)
  /-- Non-negativity. -/
  nonneg : ∀ x v, 0 ≤ g x v
  /-- Bounded density. -/
  dens : ∃ Mρ : ℝ, ∀ x, ∫⁻ w, ENNReal.ofReal (g x w) ≤ ENNReal.ofReal Mρ
  /-- Uniform bound. -/
  bdd : ∃ K : ℝ, ∀ x v, g x v ≤ K

namespace BobylevSupSlice

variable {g : Vel → Vel → ℝ}

/-- Each velocity slice is continuous. -/
theorem slice_cont (hg : BobylevSupSlice g) (x : Vel) : Continuous (g x) :=
  hg.cont.comp (continuous_const.prodMk continuous_id)

/-- Each velocity slice is integrable. -/
theorem integrable (hg : BobylevSupSlice g) (x : Vel) : Integrable (g x) := by
  obtain ⟨Mρ, hMρ⟩ := hg.dens
  refine ⟨(hg.slice_cont x).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have he : ∀ w, ‖g x w‖ₑ = ENNReal.ofReal (g x w) := fun w => Real.eNorm_of_nonneg (hg.nonneg _ _)
  simp_rw [he]
  exact lt_of_le_of_lt (hMρ x) ENNReal.ofReal_lt_top

private theorem density_le (hg : BobylevSupSlice g) : ∃ Mρ : ℝ, 0 ≤ Mρ ∧ ∀ x, ∫ w, g x w ≤ Mρ := by
  obtain ⟨Mρ, hMρ⟩ := hg.dens
  refine ⟨max Mρ 0, le_max_right _ _, fun x => ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w => hg.nonneg x w)
    (hg.slice_cont x).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
    ((hMρ x).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))

/-- The phase slice is integrable over the unit cell times velocity space. -/
theorem phase_integrable (hg : BobylevSupSlice g) :
    Integrable (fun z : Vel × Vel => g z.1 z.2) phase := by
  obtain ⟨Mρ, hMρ⟩ := hg.dens
  have : IsFiniteMeasure (volume.restrict cell) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact gronwall_cell_finite⟩
  have hgm : Measurable (fun z : Vel × Vel => g z.1 z.2) := hg.cont.measurable
  refine ⟨hgm.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have he : ∀ z : Vel × Vel, ‖g z.1 z.2‖ₑ = ENNReal.ofReal (g z.1 z.2) := fun z =>
    Real.eNorm_of_nonneg (hg.nonneg _ _)
  simp_rw [he]
  show ∫⁻ z, ENNReal.ofReal (g z.1 z.2) ∂((volume.restrict cell).prod volume) < ⊤
  rw [lintegral_prod (fun z : Vel × Vel => ENNReal.ofReal (g z.1 z.2))
    (ENNReal.measurable_ofReal.comp hgm).aemeasurable]
  calc ∫⁻ x, ∫⁻ w, ENNReal.ofReal (g (x, w).1 (x, w).2) ∂volume ∂(volume.restrict cell)
      ≤ ∫⁻ _x, ENNReal.ofReal Mρ ∂(volume.restrict cell) := lintegral_mono fun x => hMρ x
    _ < ⊤ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private theorem integrable_om (hg : BobylevSupSlice g) {b : ℝ} (hb : 0 < b) (x : Vel) :
    Integrable (fun w => g x w * bobylevSup_om b w) := by
  refine (hg.integrable x).mono' ((hg.slice_cont x).mul
    (by unfold bobylevSup_om; fun_prop)).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (bobylevSup_om_pos b w), abs_of_nonneg (hg.nonneg x w)]
  exact mul_le_of_le_one_right (hg.nonneg x w) (bobylevSup_om_le_one hb w)

private theorem rho_le (hg : BobylevSupSlice g) {b : ℝ} (hb : 0 < b) (x : Vel) :
    bobylevSup_rho g b x ≤ ∫ w, g x w :=
  integral_mono (hg.integrable_om hb x) (hg.integrable x) fun w =>
    mul_le_of_le_one_right (hg.nonneg x w) (bobylevSup_om_le_one hb w)

private theorem rho_nonneg (hg : BobylevSupSlice g) (b : ℝ) (x : Vel) : 0 ≤ bobylevSup_rho g b x :=
  integral_nonneg fun w => mul_nonneg (hg.nonneg x w) (bobylevSup_om_pos b w).le

private theorem rho_continuous (hg : BobylevSupSlice g) {b : ℝ} (hb : 0 < b) :
    Continuous (bobylevSup_rho g b) := by
  obtain ⟨K, hK⟩ := hg.bdd
  refine continuous_of_dominated (bound := fun w => |K| * bobylevSup_om b w) (fun x => ?_)
    (fun x => ae_of_all _ fun w => ?_) ((bobylevSup_om_integrable hb).const_mul _)
    (ae_of_all _ fun w => ?_)
  · exact ((hg.slice_cont x).mul (by unfold bobylevSup_om; fun_prop)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (bobylevSup_om_pos b w)]
    refine mul_le_mul_of_nonneg_right ?_ (bobylevSup_om_pos b w).le
    rw [abs_of_nonneg (hg.nonneg x w)]
    exact (hK x w).trans (le_abs_self K)
  · exact (hg.cont.comp (continuous_id.prodMk continuous_const)).mul continuous_const

/-- The cube coefficients of the damped density as phase integrals. -/
private theorem coef_eq_phase (hg : BobylevSupSlice g) {b : ℝ} (hb : 0 < b) (k : Lattice) :
    bobylevSupCoef (fun y => bobylevSup_rho g b (WithLp.toLp 2 y)) k =
      ∫ z, bobylevSupEk k z.1 * ((g z.1 z.2 * bobylevSup_om b z.2 : ℝ) : ℂ) ∂phase := by
  have hint : Integrable (fun z : Vel × Vel => bobylevSupEk k z.1 *
      ((g z.1 z.2 * bobylevSup_om b z.2 : ℝ) : ℂ)) phase := by
    refine hg.phase_integrable.mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (Continuous.aestronglyMeasurable (by
        have := hg.cont
        have := bobylevSup_ek_continuous k
        unfold bobylevSup_om; fun_prop))
    · rw [norm_mul, bobylevSup_norm_ek, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (bobylevSup_om_pos b _), abs_of_nonneg (hg.nonneg _ _)]
      exact mul_le_of_le_one_right (hg.nonneg _ _) (bobylevSup_om_le_one hb _)
  rw [bobylevSup_coef_eq_cell, integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [integral_const_mul, integral_complex_ofReal]
  rfl

/-- The cube coefficients of the damped density are Gaussian averages of the
phase coefficients: `c_k (π/b)^{3/2} = ∫ e^{-b|η|²} φ_k(η) dη`. -/
private theorem coef_mul (hg : BobylevSupSlice g) {b : ℝ} (hb : 0 < b) (k : Lattice) :
    bobylevSupCoef (fun y => bobylevSup_rho g b (WithLp.toLp 2 y)) k *
        (((Real.pi / b) ^ (3 / 2 : ℝ) : ℝ) : ℂ) =
      ∫ η, (Real.exp (-b * ‖η‖ ^ 2) : ℂ) * fourierSlice g k η := by
  set f : Vel × Vel → Vel → ℂ := fun z η => (Real.exp (-b * ‖η‖ ^ 2) : ℂ) *
    (Complex.exp (-(((2 * Real.pi * ⟪lat k, z.1⟫ + ⟪η, z.2⟫ : ℝ) : ℂ)) * Complex.I) *
      (g z.1 z.2 : ℂ)) with hf
  have hfi : Integrable (fun p : (Vel × Vel) × Vel => f p.1 p.2) (phase.prod volume) := by
    have hprod := hg.phase_integrable.mul_prod (bobylevSup_gauss_integrable hb)
    refine hprod.mono' ?_ (ae_of_all _ fun p => ?_)
    · exact Continuous.aestronglyMeasurable (by
        have := hg.cont
        simp only [hf]; fun_prop)
    · simp only [hf, norm_mul]
      rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (hg.nonneg _ _), mul_comm]
  have hpt : ∀ z : Vel × Vel, ∫ η, f z η = bobylevSupEk k z.1 *
      ((g z.1 z.2 * bobylevSup_om b z.2 : ℝ) : ℂ) * (((Real.pi / b) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    intro z
    have h1 : ∀ η, f z η = (bobylevSupEk k z.1 * (g z.1 z.2 : ℂ)) *
        ((Real.exp (-b * ‖η‖ ^ 2) : ℂ) * Complex.exp (-((⟪η, z.2⟫ : ℝ) : ℂ) * Complex.I)) := by
      intro η
      simp only [hf, bobylevSupEk]
      have : Complex.exp (-(((2 * Real.pi * ⟪lat k, z.1⟫ + ⟪η, z.2⟫ : ℝ) : ℂ)) * Complex.I) =
          Complex.exp (-(((2 * Real.pi * ⟪lat k, z.1⟫ : ℝ)) : ℂ) * Complex.I) *
            Complex.exp (-((⟪η, z.2⟫ : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [this]; ring
    simp_rw [h1]
    rw [integral_const_mul, bobylevSup_gauss_ft hb, bobylevSup_om]
    push_cast; ring
  rw [coef_eq_phase hg hb, ← integral_mul_const]
  simp_rw [← hpt]
  rw [integral_integral_swap hfi]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  simp only [hf, fourierSlice]
  rw [integral_const_mul]

/-- The coefficient bound: for `b ≥ 1`,
`|c_k| ≤ 4·64·216 N b_k ⟨τ K_k⟩⁻⁶`. -/
private theorem coef_le (hg : BobylevSupSlice g) {b N t : ℝ} (hb : 1 ≤ b) (hN : 0 ≤ N)
    (hF : FourierBound N g t) (k : Lattice) :
    ‖bobylevSupCoef (fun y => bobylevSup_rho g b (WithLp.toLp 2 y)) k‖ ≤
      4 * 64 * 216 * N * bB k * (bracket ((τ t * (2 * Real.pi)) • lat k) ^ 6)⁻¹ := by
  have hb0 : 0 < b := by linarith
  set a : Vel := (τ t * (2 * Real.pi)) • lat k
  set X : ℝ := 64 * 216 * N * bB k * (bracket a ^ 6)⁻¹ with hX
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact mul_nonneg (mul_nonneg (by positivity) (B_pos _).le)
      (inv_nonneg.mpr (by have := gronwall_br_pos a; positivity))
  set Z : ℝ := (Real.pi / b) ^ (3 / 2 : ℝ) with hZ
  have hZ0 : 0 < Z := by positivity
  have hb' : 0 < b - 1 / 2 := by linarith
  have hpt : ∀ η : Vel, ‖(Real.exp (-b * ‖η‖ ^ 2) : ℂ) * fourierSlice g k η‖ ≤
      X * Real.exp (-(b - 1 / 2) * ‖η‖ ^ 2) := by
    intro η
    have hbη := gronwall_br_pos (η - a)
    have hφ : ‖fourierSlice g k η‖ ≤ N * bB k * (bracket (η - a) ^ 6)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]; exact hF k η
    have hpee := bobylevSup_peetre (η - a) (-η)
    have hneg : ∀ v : Vel, bracket (-v) = bracket v := fun v => by simp [bracket]
    rw [show η - a + -η = -a by abel, hneg, hneg] at hpee
    have hbη6 : 0 < bracket η ^ 6 := by have := gronwall_br_pos η; positivity
    have hpee' : (bracket (η - a) ^ 6)⁻¹ ≤ 64 * (bracket a ^ 6)⁻¹ * bracket η ^ 6 := by
      have := mul_le_mul_of_nonneg_right hpee hbη6.le
      rw [mul_assoc, inv_mul_cancel₀ hbη6.ne', mul_one] at this
      linarith
    have hexp : Real.exp (-b * ‖η‖ ^ 2) * bracket η ^ 6 ≤
        216 * Real.exp (-(b - 1 / 2) * ‖η‖ ^ 2) := by
      calc Real.exp (-b * ‖η‖ ^ 2) * bracket η ^ 6
          ≤ Real.exp (-b * ‖η‖ ^ 2) * (216 * Real.exp (‖η‖ ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left (bobylevSup_br6_le_exp η) (Real.exp_pos _).le
        _ = 216 * Real.exp (-(b - 1 / 2) * ‖η‖ ^ 2) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hNB : 0 ≤ N * bB k := by have := B_pos (lat k); unfold bB; positivity
    calc Real.exp (-b * ‖η‖ ^ 2) * ‖fourierSlice g k η‖
        ≤ Real.exp (-b * ‖η‖ ^ 2) * (N * bB k * (bracket (η - a) ^ 6)⁻¹) :=
          mul_le_mul_of_nonneg_left hφ (Real.exp_pos _).le
      _ ≤ Real.exp (-b * ‖η‖ ^ 2) * (N * bB k * (64 * (bracket a ^ 6)⁻¹ * bracket η ^ 6)) := by
          gcongr
      _ = 64 * N * bB k * (bracket a ^ 6)⁻¹ * (Real.exp (-b * ‖η‖ ^ 2) * bracket η ^ 6) := by
          ring
      _ ≤ 64 * N * bB k * (bracket a ^ 6)⁻¹ * (216 * Real.exp (-(b - 1 / 2) * ‖η‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp (by rw [hX] at hX0; linarith)
      _ = X * Real.exp (-(b - 1 / 2) * ‖η‖ ^ 2) := by rw [hX]; ring
  have hint := norm_integral_le_of_norm_le ((bobylevSup_gauss_integrable hb').const_mul X)
    (ae_of_all _ hpt)
  rw [integral_const_mul, bobylevSup_gauss_integral hb', ← coef_mul hg hb0 k, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ0] at hint
  have hratio : (Real.pi / (b - 1 / 2)) ^ (3 / 2 : ℝ) ≤ 4 * Z := by
    have h1 : Real.pi / (b - 1 / 2) = (Real.pi / b) * (b / (b - 1 / 2)) := by
      field_simp
    have h2 : b / (b - 1 / 2) ≤ 2 := by rw [div_le_iff₀ hb']; linarith
    have h3 : 1 ≤ b / (b - 1 / 2) := by rw [le_div_iff₀ hb']; linarith
    rw [h1, Real.mul_rpow (by positivity) (by positivity), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hZ0.le
    calc (b / (b - 1 / 2)) ^ (3 / 2 : ℝ) ≤ (b / (b - 1 / 2)) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h3 (by norm_num)
      _ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
      _ = 4 := by norm_num
  have : ‖bobylevSupCoef (fun y => bobylevSup_rho g b (WithLp.toLp 2 y)) k‖ * Z ≤ 4 * X * Z := by
    calc _ ≤ X * (Real.pi / (b - 1 / 2)) ^ (3 / 2 : ℝ) := hint
      _ ≤ X * (4 * Z) := mul_le_mul_of_nonneg_left hratio hX0
      _ = 4 * X * Z := by ring
  have := le_of_mul_le_mul_right this hZ0
  calc _ ≤ 4 * X := this
    _ = _ := by rw [hX]; ring

/-- The mean of the damped density. -/
private theorem coef_zero (hg : BobylevSupSlice g) {b : ℝ} (hb : 0 < b) :
    (bobylevSupCoef (fun y => bobylevSup_rho g b (WithLp.toLp 2 y)) 0).re =
      ∫ z, g z.1 z.2 * bobylevSup_om b z.2 ∂phase := by
  rw [coef_eq_phase hg hb]
  have h0 : ∀ x, bobylevSupEk 0 x = 1 := fun x => by
    have : lat 0 = 0 := by ext i; simp [lat]
    simp [bobylevSupEk, this]
  simp_rw [h0, one_mul]
  rw [integral_complex_ofReal, Complex.ofReal_re]

/-- The means of the damped densities tend to the mass. -/
private theorem mean_tendsto (hg : BobylevSupSlice g) :
    Tendsto (fun n : ℕ => ∫ z, g z.1 z.2 * bobylevSup_om ((n : ℝ) + 1) z.2 ∂phase) atTop
      (𝓝 (∫ z, g z.1 z.2 ∂phase)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => g z.1 z.2) (fun n => ?_)
    hg.phase_integrable (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
  · exact Continuous.aestronglyMeasurable (by have := hg.cont; unfold bobylevSup_om; fun_prop)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (bobylevSup_om_pos _ _), abs_of_nonneg (hg.nonneg _ _)]
    exact mul_le_of_le_one_right (hg.nonneg _ _) (bobylevSup_om_le_one (by positivity) _)
  · have h1 : Tendsto (fun n : ℕ => ‖z.2‖ ^ 2 / 4 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (‖z.2‖ ^ 2 / 4)
      rwa [mul_zero] at this
    have h2 : Tendsto (fun n : ℕ => bobylevSup_om ((n : ℝ) + 1) z.2) atTop (𝓝 1) := by
      have h1' := h1.neg
      rw [neg_zero] at h1'
      have := (Real.continuous_exp.tendsto 0).comp h1'
      rw [Real.exp_zero] at this
      refine this.congr fun n => ?_
      simp only [Function.comp, bobylevSup_om]
      congr 1; field_simp
    simpa using h2.const_mul (g z.1 z.2)

end BobylevSupSlice

/-- A Fourier bound has a non-negative constant. -/
theorem bobylevSup_N_nonneg {g : Vel → Vel → ℝ} {N t : ℝ} (hF : FourierBound N g t) : 0 ≤ N := by
  have h := hF 0 0
  have hB := B_pos (lat 0)
  by_contra hneg
  rw [not_le] at hneg
  have : N * bB 0 < 0 := mul_neg_of_neg_of_pos hneg hB
  have h0 : 0 ≤ bracket ((0 : Vel) - (τ t * (2 * Real.pi)) • lat 0) ^ 6 * ‖fourierSlice g 0 0‖ := by
    have := gronwall_br_pos ((0 : Vel) - (τ t * (2 * Real.pi)) • lat 0)
    positivity
  linarith

/-- The tail `∑_{k≠0} b_k ⟨τK_k⟩⁻⁶ ≤ 8 (t-1)⁻⁶ ∑ ⟨k⟩⁻⁶` for `t ≥ 2`. -/
private theorem bobylevSup_mode_le {t : ℝ} (ht : 2 ≤ t) {k : Lattice} (hk : k ≠ 0) :
    bB k * (bracket ((τ t * (2 * Real.pi)) • lat k) ^ 6)⁻¹ ≤
      8 / (t - 1) ^ 6 * (1 + ‖lat k‖ ^ 2) ^ (-(3 : ℝ)) := by
  have hB : bB k ≤ 1 := by
    unfold bB
    refine (gronwall_B_le_br (lat k)).trans ?_
    exact div_le_one_of_le₀ (one_le_pow₀ (gronwall_one_le_br _)) (pow_pos (gronwall_br_pos _) 3).le
  have hB0 : 0 < bB k := B_pos (lat k)
  have hl := bobylevSup_one_le_norm_lat hk
  set L := ‖lat k‖
  set c := τ t * (2 * Real.pi)
  have hc : t - 1 ≤ |c| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), τ, abs_sub_comm,
      abs_of_nonneg (by linarith)]
    nlinarith [Real.two_le_pi]
  have ht1 : 1 ≤ t - 1 := by linarith
  have hnorm : (t - 1) ^ 2 * ((1 + L ^ 2) / 2) ≤ 1 + ‖c • lat k‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow]
    have h1 : (t - 1) ^ 2 ≤ |c| ^ 2 := pow_le_pow_left₀ (by linarith) hc 2
    have h2 : (1 + L ^ 2) / 2 ≤ L ^ 2 := by nlinarith
    have h3 : 0 ≤ L ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul h1 h2 (by positivity) (sq_nonneg _)]
  have hbr : ((t - 1) ^ 2 * ((1 + L ^ 2) / 2)) ^ 3 ≤ bracket (c • lat k) ^ 6 := by
    rw [show bracket (c • lat k) ^ 6 = (bracket (c • lat k) ^ 2) ^ 3 by ring, bracket_sq]
    exact pow_le_pow_left₀ (by positivity) hnorm 3
  have hpos : 0 < ((t - 1) ^ 2 * ((1 + L ^ 2) / 2)) ^ 3 := by positivity
  rw [Real.rpow_neg (by positivity), show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc bB k * (bracket (c • lat k) ^ 6)⁻¹ ≤ 1 * (((t - 1) ^ 2 * ((1 + L ^ 2) / 2)) ^ 3)⁻¹ := by
        gcongr
    _ = 8 / (t - 1) ^ 6 * ((1 + L ^ 2) ^ 3)⁻¹ := by
        field_simp; ring

/-- §5.3: the density of a continuous, periodic, non-negative, bounded slice
with bounded density and the Fourier bound `N` at a time `t ≥ 2` is at least
`∬ g - C N/(t-1)⁶`, with `C = 4·64·216·8 ∑⟨k⟩⁻⁶`. -/
theorem bobylevSup_density_slice {g : Vel → Vel → ℝ} (hg : BobylevSupSlice g)
    (hper : ∀ x v (k : Lattice), g (x + lat k) v = g x v) {N t : ℝ} (ht : 2 ≤ t)
    (hF : FourierBound N g t) (x : Vel) :
    (∫ z, g z.1 z.2 ∂phase) - 4 * 64 * 216 * 8 * gronwallCρ * N / (t - 1) ^ 6 ≤ ∫ w, g x w := by
  classical
  have hN := bobylevSup_N_nonneg hF
  set S := 4 * 64 * 216 * 8 * gronwallCρ * N / (t - 1) ^ 6 with hS
  set s : Lattice → ℝ := fun k => if k = 0 then 0 else
    4 * 64 * 216 * N * bB k * (bracket ((τ t * (2 * Real.pi)) • lat k) ^ 6)⁻¹ with hs
  set u : Lattice → ℝ := fun k =>
    4 * 64 * 216 * N * (8 / (t - 1) ^ 6) * (1 + ‖lat k‖ ^ 2) ^ (-(3 : ℝ)) with hu
  have hsu : ∀ k, s k ≤ u k := by
    intro k
    by_cases hk : k = 0
    · simp only [hs, hk, ite_true, hu]; positivity
    · simp only [hs, hk, ite_false, hu]
      have := bobylevSup_mode_le ht hk
      have h0 : 0 ≤ 4 * 64 * 216 * N := by positivity
      calc 4 * 64 * 216 * N * bB k * (bracket ((τ t * (2 * Real.pi)) • lat k) ^ 6)⁻¹
          = 4 * 64 * 216 * N * (bB k * (bracket ((τ t * (2 * Real.pi)) • lat k) ^ 6)⁻¹) := by
            ring
        _ ≤ _ := by rw [mul_assoc (4 * 64 * 216 * N)]; exact mul_le_mul_of_nonneg_left this h0
  have hs0 : ∀ k, 0 ≤ s k := by
    intro k
    by_cases hk : k = 0
    · simp [hs, hk]
    · simp only [hs, hk, ite_false]
      have := B_pos (lat k); have := gronwall_br_pos ((τ t * (2 * Real.pi)) • lat k)
      unfold bB; positivity
  have husum : Summable u := (loss_summable (p := 3) (by norm_num)).mul_left _
  have hssum : Summable s := husum.of_nonneg_of_le hs0 hsu
  have hsS : ∑' k, s k ≤ S := by
    refine (Summable.tsum_le_tsum hsu hssum husum).trans (le_of_eq ?_)
    rw [hu, tsum_mul_left, hS, gronwallCρ]
    ring
  obtain ⟨Mρ, hMρ0, hMρ⟩ := hg.density_le
  have hstep : ∀ n : ℕ, (∫ z, g z.1 z.2 * bobylevSup_om ((n : ℝ) + 1) z.2 ∂phase) - S ≤
      ∫ w, g x w := by
    intro n
    have hb : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := n.cast_nonneg (α := ℝ); linarith
    have hb0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hev := bobylevSup_fourier_everywhere (hg.rho_continuous hb0)
      (fun x k => by unfold bobylevSup_rho; simp_rw [hper]) (Mh := Mρ)
      (fun y => by
        rw [abs_of_nonneg (hg.rho_nonneg _ y)]; exact (hg.rho_le hb0 y).trans (hMρ y))
      hs0 hssum (fun k hk => by
        simp only [hs, hk, ite_false]; exact hg.coef_le hb hN hF k) x
    rw [hg.coef_zero hb0] at hev
    have := (abs_le.mp hev).1
    have h2 := hg.rho_le hb0 x
    linarith
  have hlim := (hg.mean_tendsto).sub_const S
  exact le_of_tendsto' hlim hstep

end BoltzmannBlowup.Torus
