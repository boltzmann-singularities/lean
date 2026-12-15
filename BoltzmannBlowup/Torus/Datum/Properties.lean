module

public import BoltzmannBlowup.Torus.Statement
public import BoltzmannBlowup.Torus.Construction.Counting
public import BoltzmannBlowup.Torus.Datum.Symbol
public import BoltzmannBlowup.Data.DerivativeNorm
public import BoltzmannBlowup.Data.CriticalWeight
public import BoltzmannBlowup.Mild.Bounds

/-!
# Properties of the periodic datum

The clauses of `DatumProperties` in Theorem 1 (`theo:main`) for the datum
`eq:data` (1.2), proved in §2.1 with the Fourier coefficients `eq:gauss` (2.1).

* Positivity and periodicity are in `Torus/Construction/Lattice.lean`; analyticity is
  `datum_analyticOnNhd` (`Torus/Datum/Analytic.lean`).
* Unfolding the lattice sum over the unit cell (`lintegral_cell_unfold`,
  `integral_cell_unfold`) turns cell integrals of lattice sums into whole
  space integrals of one Gaussian.
* `datum_cell_lintegral`: `∫_cell datum(x,v) dx = ε B(V) (π/A(V))^{3/2}`; the
  energy is finite since `V² B A^{-3/2} ≲ V^{-3} L^{-41/40}`
  (`datum_energy_integrable`, `datum_integrable`).
* `xCoeff_datum`: the spatial Fourier coefficients are
  `ε B(V) (π/A(V))^{3/2} e^{-π²|k|²/A(V)} e^{2πi k·v}`, and
  `phaseCoeff_datum`: the phase coefficients are velocity Fourier transforms
  of the amplitude `amp`, shifted by `k`.
* `datum_phaseSobolev`: the `H^{15/4}` norm is finite. The weight splits as
  `(1+|k|²)^s (1+|ζ|²)^s`; four velocity derivatives of the amplitude
  (`amp_deriv_le`) control the `ζ`-part by Plancherel, and the lattice sum
  `∑ₖ (1+|k|²)^s e^{-π²|k|²/A} ≲ A^{s+3/2}` leaves the radial integrand
  `B² A^{9/4} ≲ V^{-3} L^{-129/80}`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Nat RealInnerProductSpace ContDiff Real FourierTransform

namespace BoltzmannBlowup.Torus

/-! ### Unfolding lattice sums over the unit cell -/

/-- The unit cell is measurable. -/
private theorem cell_measurableSet : MeasurableSet cell := by
  have : cell = ⋂ i : Fin 3, (fun x : Vel => x i) ⁻¹' Ico 0 1 := by ext x; simp [cell]
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (by fun_prop)

/-- `lat` commutes with negation. -/
theorem lat_neg (k : Lattice) : lat (-k) = -lat k := by
  ext i; simp [lat]

/-- `y + k` lies in the cell for exactly one lattice point `k = -⌊y⌋`. -/
private theorem add_lat_mem_cell_iff (y : Vel) (k : Lattice) :
    y + lat k ∈ cell ↔ k = fun i => -⌊y i⌋ := by
  simp only [cell, mem_ofPred_eq, mem_Ico, PiLp.add_apply, lat_apply]
  constructor
  · intro h; funext i
    have h1 := h i
    have : ⌊y i⌋ = -k i := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [h1.1, h1.2]
    omega
  · rintro rfl i
    push_cast
    exact ⟨by linarith [Int.floor_le (y i)], by linarith [Int.lt_floor_add_one (y i)]⟩

/-- Exactly one translate of the cell contains a point. -/
private theorem tsum_indicator_cell (y : Vel) :
    ∑' k : Lattice, cell.indicator (fun _ => (1 : ℝ≥0∞)) (y + lat k) = 1 := by
  rw [tsum_eq_single (fun i => -⌊y i⌋)]
  · simp [indicator, add_lat_mem_cell_iff]
  · intro k hk; simp [indicator, add_lat_mem_cell_iff, hk]

/-- Unfolding in `ℝ≥0∞`: `∫_cell ∑ₖ F(x - k) dx = ∫ F`. -/
theorem lintegral_cell_unfold {F : Vel → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in cell, ∑' k : Lattice, F (x - lat k) = ∫⁻ x, F x := by
  rw [lintegral_tsum (f := fun k x => F (x - lat k))
    fun k => (hF.comp (measurable_id.sub_const _)).aemeasurable]
  have h : ∀ k : Lattice, ∫⁻ x in cell, F (x - lat k) =
      ∫⁻ y, cell.indicator (fun _ => (1 : ℝ≥0∞)) (y + lat k) * F y := by
    intro k
    rw [← lintegral_indicator cell_measurableSet,
      ← lintegral_add_right_eq_self _ (lat k)]
    congr 1; funext y
    by_cases hy : y + lat k ∈ cell <;> simp [indicator, hy]
  simp_rw [h]
  rw [← lintegral_tsum (f := fun k y => cell.indicator (fun _ => (1 : ℝ≥0∞)) (y + lat k) * F y)
    fun k => ((measurable_const.indicator cell_measurableSet).comp
    (measurable_id.add_const _)).aemeasurable.mul hF.aemeasurable]
  congr 1; funext y
  rw [ENNReal.tsum_mul_right, tsum_indicator_cell, one_mul]

/-- Unfolding for Bochner integrals: `∫_cell ∑ₖ f(x - k) dx = ∫ f`. -/
theorem integral_cell_unfold {f : Vel → ℂ} (hm : Measurable f) (hf : Integrable f) :
    ∫ x in cell, ∑' k : Lattice, f (x - lat k) = ∫ x, f x := by
  have hmk : ∀ k : Lattice, Measurable fun x => f (x - lat k) := fun k =>
    hm.comp (measurable_id.sub_const _)
  have hfin : ∑' k : Lattice, ∫⁻ x in cell, ‖f (x - lat k)‖ₑ ≠ ⊤ := by
    rw [← lintegral_tsum fun k => (hmk k).eNorm.aemeasurable,
      lintegral_cell_unfold (F := fun x => ‖f x‖ₑ) hm.eNorm]
    exact hf.2.ne
  rw [integral_tsum (fun k => (hmk k).aestronglyMeasurable) hfin]
  let g : Lattice → Vel → ℂ := fun k y => cell.indicator (fun x => f (x - lat k)) (y + lat k)
  have hg : ∀ k y, g k y = cell.indicator (fun _ => (1 : ℂ)) (y + lat k) * f y := by
    intro k y
    by_cases hy : y + lat k ∈ cell <;> simp [g, indicator, hy]
  have h1 : ∀ k : Lattice, ∫ x in cell, f (x - lat k) = ∫ y, g k y := by
    intro k
    rw [← integral_indicator cell_measurableSet]
    exact (integral_add_right_eq_self (fun x => cell.indicator (fun x => f (x - lat k)) x)
      (lat k)).symm
  have hgm : ∀ k, Measurable (g k) := by
    intro k
    have : g k = fun y => cell.indicator (fun _ => (1 : ℂ)) (y + lat k) * f y := funext (hg k)
    rw [this]
    exact ((measurable_const.indicator cell_measurableSet).comp
      (measurable_id.add_const _)).mul hm
  have hfin' : ∑' k : Lattice, ∫⁻ y, ‖g k y‖ₑ ≠ ⊤ := by
    have : ∀ k, ∫⁻ y, ‖g k y‖ₑ = ∫⁻ x in cell, ‖f (x - lat k)‖ₑ := by
      intro k
      rw [← lintegral_indicator cell_measurableSet,
        ← lintegral_add_right_eq_self (fun x => cell.indicator (fun x => ‖f (x - lat k)‖ₑ) x) (lat k)]
      congr 1; funext y
      by_cases hy : y + lat k ∈ cell <;> simp [g, indicator, hy]
    simp_rw [this]; exact hfin
  simp_rw [h1]
  rw [← integral_tsum (fun k => (hgm k).aestronglyMeasurable) hfin']
  congr 1; funext y
  simp_rw [hg]
  rw [tsum_mul_right, tsum_eq_single (fun i => -⌊y i⌋)]
  · simp [indicator, add_lat_mem_cell_iff]
  · intro k hk; simp [indicator, add_lat_mem_cell_iff, hk]

/-! ### Mass at fixed velocity and finite energy -/

/-- The Gaussian lower integral `∫ exp(-c|x+v|²) dx = (π/c)^{3/2}`. -/
private theorem lintegral_gauss_shift {c : ℝ} (hc : 0 < c) (v : Vel) :
    ∫⁻ x : Vel, ENNReal.ofReal (Real.exp (-(c * ‖x + v‖ ^ 2))) =
      ENNReal.ofReal ((π / c) ^ (3 / 2 : ℝ)) := by
  have h := counting_lintegral_gauss (E := Vel) hc (-v)
  simp only [sub_neg_eq_add, finrank_euclideanSpace, Fintype.card_fin] at h
  rw [h]; norm_num

/-- `∫_cell datum(x,v) dx = ε B(V) (π/A(V))^{3/2}` in `ℝ≥0∞`. -/
theorem datum_cell_lintegral {d : ℝ} (hd : 0 ≤ d) (v : Vel) :
    ∫⁻ x in cell, ENNReal.ofReal (datum d x v) =
      ENNReal.ofReal (d * B v * (π / A v) ^ (3 / 2 : ℝ)) := by
  have hdB : 0 ≤ d * B v := mul_nonneg hd (B_pos v).le
  have e1 : ∀ x, ENNReal.ofReal (datum d x v) = ENNReal.ofReal (d * B v) *
      ∑' k : Lattice, ENNReal.ofReal (Real.exp (-(A v * ‖(x - lat k) + v‖ ^ 2))) := by
    intro x
    rw [datum_eq_theta, ENNReal.ofReal_mul hdB, ofReal_theta (A_pos v)]
    congr 1
    unfold gaussSum
    refine tsum_congr fun k => ?_
    rw [show x - lat k + v = x + v - lat k by abel]
  simp_rw [e1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_cell_unfold (F := fun x => ENNReal.ofReal (Real.exp (-(A v * ‖x + v‖ ^ 2))))
      (by fun_prop),
    lintegral_gauss_shift (A_pos v), ← ENNReal.ofReal_mul hdB]

/-- `V ≥ 1`. -/
theorem one_le_bracket (v : Vel) : 1 ≤ bracket v :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

/-- `B(V) A(V)^{-3/2} ≤ B(V) D(V)^{-3}`. -/
theorem B_mul_A_rpow_le_width (v : Vel) :
    B v * A v ^ (-(3 / 2 : ℝ)) ≤ profile κ v * width κ v ^ (-3 : ℤ) := by
  have hD := one_le_D v
  have hA : D v ^ 2 ≤ A v := by unfold A; linarith
  have h1 : A v ^ (-(3 / 2 : ℝ)) ≤ width κ v ^ (-3 : ℤ) := by
    have : width κ v ^ (-3 : ℤ) = (D v ^ 2) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_intCast]
      norm_num [D]
    rw [this]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hA (by norm_num)
  exact mul_le_mul_of_nonneg_left h1 (B_pos v).le

/-- `B(V) A(V)^{-3/2}` is dominated by the energy weight `V² B D^{-3}`. -/
private theorem B_mul_A_rpow_le (v : Vel) :
    B v * A v ^ (-(3 / 2 : ℝ)) ≤ bracket v ^ 2 * profile κ v * width κ v ^ (-3 : ℤ) := by
  have hb : 1 ≤ bracket v ^ 2 := one_le_pow₀ (one_le_bracket v)
  have hw : 0 ≤ profile κ v * width κ v ^ (-3 : ℤ) := by
    have := (B_pos v).le; have := (one_le_D v); unfold B D at *; positivity
  rw [mul_assoc]
  exact (B_mul_A_rpow_le_width v).trans (le_mul_of_one_le_left hw hb)

/-- Integrability of `B(V) A(V)^{-3/2}`. -/
theorem B_mul_A_rpow_integrable : Integrable fun v : Vel => B v * A v ^ (-(3 / 2 : ℝ)) := by
  refine (energy_weight_integrable κ).mono' ?_ (ae_of_all _ fun v => ?_)
  · exact ((B_continuous.mul ((continuous_const.add (D_continuous.pow 2)).rpow_const
      fun v => Or.inl (A_pos v).ne'))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by have := A_pos v; have := B_pos v; positivity)]
    exact B_mul_A_rpow_le v

/-- The velocity energy density `|v|² ε B (π/A)^{3/2}` is integrable. -/
theorem datum_energy_integrable (d : ℝ) :
    Integrable fun v : Vel => ‖v‖ ^ 2 * (d * B v * (π / A v) ^ (3 / 2 : ℝ)) := by
  have hcont : Continuous fun v : Vel => ‖v‖ ^ 2 * (d * B v * (π / A v) ^ (3 / 2 : ℝ)) := by
    have hA : Continuous A := continuous_const.add (D_continuous.pow 2)
    exact (continuous_norm.pow 2).mul ((continuous_const.mul B_continuous).mul
      ((continuous_const.div hA fun v => (A_pos v).ne').rpow_const fun _ => Or.inr (by norm_num)))
  refine ((energy_weight_integrable κ).const_mul (|d| * π ^ (3 / 2 : ℝ))).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun v => ?_)
  have hA := A_pos v
  have hB := B_pos v
  have hpow : (π / A v) ^ (3 / 2 : ℝ) = π ^ (3 / 2 : ℝ) * A v ^ (-(3 / 2 : ℝ)) := by
    rw [Real.div_rpow Real.pi_pos.le hA.le, Real.rpow_neg hA.le, div_eq_mul_inv]
  have hv : ‖v‖ ^ 2 ≤ bracket v ^ 2 := by
    unfold bracket; rw [Real.sq_sqrt (by positivity)]; linarith
  have hP : 0 ≤ (π / A v) ^ (3 / 2 : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖v‖ ^ 2),
    abs_of_nonneg hB.le, abs_of_nonneg hP, hpow]
  have h := B_mul_A_rpow_le v
  calc ‖v‖ ^ 2 * (|d| * B v * (π ^ (3 / 2 : ℝ) * A v ^ (-(3 / 2 : ℝ))))
      = |d| * π ^ (3 / 2 : ℝ) * (‖v‖ ^ 2 * (B v * A v ^ (-(3 / 2 : ℝ)))) := by ring
    _ ≤ |d| * π ^ (3 / 2 : ℝ) * (bracket v ^ 2 * (B v * A v ^ (-(3 / 2 : ℝ)))) := by
        gcongr
    _ ≤ |d| * π ^ (3 / 2 : ℝ) * (bracket v ^ 2 * profile κ v * width κ v ^ (-3 : ℤ)) := by
        rw [mul_assoc (bracket v ^ 2)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (B_mul_A_rpow_le_width v)
          (by positivity)) (by positivity)

/-- Weighted phase integrability: if `w(v) ε B(V) (π/A(V))^{3/2}` is integrable
in velocity then `w(v) datum(x,v)` is integrable over `𝕋³ × ℝ³`. -/
private theorem datum_weighted_integrable {d : ℝ} (hd : 0 ≤ d) {w : Vel → ℝ} (hwc : Continuous w)
    (hw : ∀ v, 0 ≤ w v)
    (hi : Integrable fun v : Vel => w v * (d * B v * (π / A v) ^ (3 / 2 : ℝ))) :
    Integrable (fun z : Vel × Vel => w z.2 * datum d z.1 z.2) phase := by
  have hc : Continuous fun z : Vel × Vel => w z.2 * datum d z.1 z.2 :=
    (hwc.comp continuous_snd).mul (datum_continuous d)
  have hnn : ∀ z : Vel × Vel, 0 ≤ w z.2 * datum d z.1 z.2 := by
    intro z
    refine mul_nonneg (hw _) ?_
    rw [datum_eq_theta]
    exact mul_nonneg (mul_nonneg hd (B_pos _).le) (theta_pos (A_pos _) _).le
  refine ⟨hc.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn),
    lintegral_prod_symm _ hc.measurable.ennreal_ofReal.aemeasurable]
  have e : ∀ v : Vel, ∫⁻ x in cell, ENNReal.ofReal (w v * datum d x v) =
      ENNReal.ofReal (w v * (d * B v * (π / A v) ^ (3 / 2 : ℝ))) := by
    intro v
    simp_rw [ENNReal.ofReal_mul (hw v)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, datum_cell_lintegral hd]
  simp_rw [e]
  exact hi.lintegral_lt_top

/-- The datum (1.2) is integrable over `𝕋³ × ℝ³` (finite mass). -/
theorem datum_integrable {d : ℝ} (hd : 0 ≤ d) :
    Integrable (fun z : Vel × Vel => datum d z.1 z.2) phase := by
  have h := datum_weighted_integrable hd (w := fun _ => 1) continuous_const (fun _ => zero_le_one)
    ?_
  · simpa using h
  refine (B_mul_A_rpow_integrable.const_mul (d * π ^ (3 / 2 : ℝ))).congr
    (ae_of_all _ fun v => ?_)
  have hA := A_pos v
  simp only
  rw [Real.div_rpow Real.pi_pos.le hA.le, Real.rpow_neg hA.le]
  ring

/-- Finite energy of the datum (1.2) over `𝕋³ × ℝ³`. -/
theorem datum_energy_phase {d : ℝ} (hd : 0 ≤ d) :
    Integrable (fun z : Vel × Vel => ‖z.2‖ ^ 2 * datum d z.1 z.2) phase :=
  datum_weighted_integrable hd (w := fun v => ‖v‖ ^ 2) (continuous_norm.pow 2)
    (fun _ => sq_nonneg _) (datum_energy_integrable d)

/-! ### Fourier coefficients -/

/-- Lattice points have integer inner products. -/
private theorem inner_lat_lat (k j : Lattice) : ⟪lat k, lat j⟫ = ((∑ i, k i * j i : ℤ) : ℝ) := by
  simp [lat, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- The Fourier character is `ℤ³`-periodic. -/
theorem cexp_lat_sub (k j : Lattice) (x : Vel) :
    Complex.exp (-(2 * π * ⟪lat k, x - lat j⟫ : ℝ) * Complex.I) =
      Complex.exp (-(2 * π * ⟪lat k, x⟫ : ℝ) * Complex.I) := by
  rw [inner_sub_right, inner_lat_lat]
  have : (-(2 * π * (⟪lat k, x⟫ - ((∑ i, k i * j i : ℤ) : ℝ)) : ℝ) : ℂ) * Complex.I =
      (-(2 * π * ⟪lat k, x⟫ : ℝ) : ℂ) * Complex.I +
        ((∑ i, k i * j i : ℤ) : ℂ) * (2 * π * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The Fourier transform of a Gaussian on `ℝ³`. -/
theorem integral_cexp_gauss {b : ℝ} (hb : 0 < b) (ξ : Vel) :
    ∫ z : Vel, Complex.exp (-(2 * π * ⟪ξ, z⟫ : ℝ) * Complex.I) * (Real.exp (-(b * ‖z‖ ^ 2)) : ℂ) =
      (((π / b) ^ (3 / 2 : ℝ) * Real.exp (-(π ^ 2 * ‖ξ‖ ^ 2 / b)) : ℝ) : ℂ) := by
  have h := fourier_gaussian_innerProductSpace (V := Vel) (b := (b : ℂ)) (by simpa using hb) ξ
  rw [Real.fourier_eq'] at h
  rw [show Module.finrank ℝ Vel = 3 by simp] at h
  have e : ∀ z : Vel, Complex.exp (-(2 * π * ⟪ξ, z⟫ : ℝ) * Complex.I) *
      (Real.exp (-(b * ‖z‖ ^ 2)) : ℂ) =
      Complex.exp ((↑(-2 * π * ⟪z, ξ⟫) * Complex.I)) • Complex.exp (-(b : ℂ) * ‖z‖ ^ 2) := by
    intro z
    rw [smul_eq_mul, real_inner_comm, Complex.ofReal_exp]
    push_cast; ring_nf
  simp_rw [e]
  rw [h, Complex.ofReal_mul, Complex.ofReal_cpow (by positivity : 0 ≤ π / b), Complex.ofReal_exp]
  push_cast
  rw [neg_mul, neg_div]

/-- The spatial Fourier coefficients of the datum (1.2) in closed form:
`ε B(V) (π/A(V))^{3/2} e^{-π²|k|²/A(V)} e^{2πi k·v}`. -/
theorem xCoeff_datum (d : ℝ) (k : Lattice) (v : Vel) :
    xCoeff (datum d) k v = ((d * amp (π ^ 2 * ‖lat k‖ ^ 2) v : ℝ) : ℂ) *
      Complex.exp ((2 * π * ⟪lat k, v⟫ : ℝ) * Complex.I) := by
  set f : Vel → ℂ := fun y => Complex.exp (-(2 * π * ⟪lat k, y⟫ : ℝ) * Complex.I) *
    ((d * B v * Real.exp (-(A v * ‖y + v‖ ^ 2)) : ℝ) : ℂ) with hfdef
  have hA := A_pos v
  have hfc : Continuous f := by
    simp only [hfdef]; fun_prop
  have hgi : Integrable fun y : Vel => d * B v * Real.exp (-(A v * ‖y + v‖ ^ 2)) := by
    have hI := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Vel) hA
    have h0 : Integrable fun z : Vel => Real.exp (-A v * ‖z‖ ^ 2) := by
      apply Integrable.of_integral_ne_zero
      rw [hI]; positivity
    have h := h0.comp_add_right v
    refine (h.const_mul (d * B v)).congr (ae_of_all _ fun y => ?_)
    simp [neg_mul]
  have hfi : Integrable f := by
    refine hgi.norm.mono' hfc.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [hfdef, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real]
  have e1 : ∀ x : Vel, Complex.exp (-(2 * π * ⟪lat k, x⟫ : ℝ) * Complex.I) * (datum d x v : ℂ) =
      ∑' j : Lattice, f (x - lat j) := by
    intro x
    unfold datum
    rw [Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    simp only [hfdef, cexp_lat_sub]
    rw [show x - lat j + v = x + v - lat j by abel]
  unfold xCoeff
  simp_rw [e1]
  rw [integral_cell_unfold hfc.measurable hfi, ← integral_sub_right_eq_self f v]
  have e2 : ∀ z : Vel, f (z - v) = (Complex.exp ((2 * π * ⟪lat k, v⟫ : ℝ) * Complex.I) *
      ((d * B v : ℝ) : ℂ)) * (Complex.exp (-(2 * π * ⟪lat k, z⟫ : ℝ) * Complex.I) *
        (Real.exp (-(A v * ‖z‖ ^ 2)) : ℂ)) := by
    intro z
    simp only [hfdef, sub_add_cancel, inner_sub_right]
    have : -((2 * π * (⟪lat k, z⟫ - ⟪lat k, v⟫) : ℝ) : ℂ) * Complex.I =
        ((2 * π * ⟪lat k, v⟫ : ℝ) : ℂ) * Complex.I +
          -((2 * π * ⟪lat k, z⟫ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_add]
    push_cast
    ring
  simp_rw [e2]
  rw [integral_const_mul, integral_cexp_gauss hA]
  unfold amp
  push_cast
  ring

/-- The phase Fourier coefficients of (1.2): the velocity Fourier transform of
the amplitude, evaluated at `η - k`. -/
theorem phaseCoeff_datum (d : ℝ) (k : Lattice) (η : Vel) :
    phaseCoeff (datum d) k η =
      𝓕 (fun v => ((d * amp (π ^ 2 * ‖lat k‖ ^ 2) v : ℝ) : ℂ)) (η - lat k) := by
  unfold phaseCoeff
  rw [Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [xCoeff_datum, smul_eq_mul]
  rw [mul_left_comm, ← Complex.exp_add, mul_comm]
  congr 2
  rw [inner_sub_right, real_inner_comm v η, real_inner_comm v (lat k)]
  push_cast; ring

/-! ### The `H^{15/4}` norm -/

/-- The phase Sobolev weight at `η = ζ + k` splits into a product. -/
theorem phase_weight_le (k : Lattice) (ζ : Vel) {s : ℝ} (hs : 0 ≤ s) :
    (1 + 4 * π ^ 2 * (‖lat k‖ ^ 2 + ‖ζ + lat k‖ ^ 2)) ^ s ≤
      (12 * π ^ 2) ^ s * (1 + ‖lat k‖ ^ 2) ^ s * (1 + ‖ζ‖ ^ 2) ^ s := by
  have hpi : 1 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
  have htri : ‖ζ + lat k‖ ^ 2 ≤ 2 * ‖ζ‖ ^ 2 + 2 * ‖lat k‖ ^ 2 := by
    have := norm_add_le ζ (lat k)
    nlinarith [norm_nonneg (ζ + lat k), sq_nonneg (‖ζ‖ - ‖lat k‖), norm_nonneg ζ,
      norm_nonneg (lat k)]
  have hle : 1 + 4 * π ^ 2 * (‖lat k‖ ^ 2 + ‖ζ + lat k‖ ^ 2) ≤
      12 * π ^ 2 * (1 + ‖lat k‖ ^ 2) * (1 + ‖ζ‖ ^ 2) := by
    have ha := sq_nonneg ‖lat k‖
    have hb := sq_nonneg ‖ζ‖
    nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha hb) (by positivity : (0:ℝ) ≤ π ^ 2)]
  rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity)
    (by positivity)]
  exact Real.rpow_le_rpow (by positivity) hle hs

/-- `π² - 15/4 ≥ 1`. -/
private theorem sStar_add_one_le_pi_sq : sStar + 1 ≤ π ^ 2 := by
  unfold sStar; nlinarith [Real.pi_gt_three]

/-- The lattice sum `∑ₖ (1+|k|²)^{s*} e^{-π²|k|²/a} ≲ a^{s*+3/2}` for `a ≥ 1`. -/
theorem lattice_weight_sum_le {a : ℝ} (ha : 1 ≤ a) :
    ∑' k : Lattice, ENNReal.ofReal ((1 + ‖lat k‖ ^ 2) ^ sStar *
        Real.exp (-(π ^ 2 * ‖lat k‖ ^ 2 / a))) ≤
      ENNReal.ofReal (Real.exp 3 * (2 * π) ^ (3 / 2 : ℝ) * a ^ (sStar + 3 / 2)) := by
  have ha0 : 0 < a := by linarith
  have hs : 0 ≤ sStar := by unfold sStar; norm_num
  have hpt : ∀ k : Lattice, (1 + ‖lat k‖ ^ 2) ^ sStar * Real.exp (-(π ^ 2 * ‖lat k‖ ^ 2 / a)) ≤
      a ^ sStar * Real.exp (-(1 / a * ‖0 - lat k‖ ^ 2)) := by
    intro k
    set x := ‖lat k‖ ^ 2
    have hx : 0 ≤ x := sq_nonneg _
    have hxa : 0 ≤ x / a := div_nonneg hx ha0.le
    have h1 : 1 + x ≤ a * Real.exp (x / a) := by
      have := Real.add_one_le_exp (x / a)
      have e : a * (x / a + 1) = x + a := by field_simp
      nlinarith
    have h2 : (1 + x) ^ sStar ≤ a ^ sStar * Real.exp (sStar * (x / a)) := by
      refine (Real.rpow_le_rpow (by positivity) h1 hs).trans_eq ?_
      rw [Real.mul_rpow ha0.le (Real.exp_pos _).le, ← Real.exp_mul, mul_comm (x / a)]
    have h3 : sStar * (x / a) + -(π ^ 2 * x / a) ≤ -(1 / a * x) := by
      have := sStar_add_one_le_pi_sq
      have e : π ^ 2 * x / a = π ^ 2 * (x / a) := by ring
      have e' : 1 / a * x = x / a := by ring
      rw [e, e']
      nlinarith
    rw [zero_sub, norm_neg]
    calc (1 + x) ^ sStar * Real.exp (-(π ^ 2 * x / a))
        ≤ a ^ sStar * Real.exp (sStar * (x / a)) * Real.exp (-(π ^ 2 * x / a)) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = a ^ sStar * Real.exp (sStar * (x / a) + -(π ^ 2 * x / a)) := by
          rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3) (by positivity)
  calc ∑' k : Lattice, ENNReal.ofReal ((1 + ‖lat k‖ ^ 2) ^ sStar *
        Real.exp (-(π ^ 2 * ‖lat k‖ ^ 2 / a)))
      ≤ ∑' k : Lattice, ENNReal.ofReal (a ^ sStar) *
          ENNReal.ofReal (Real.exp (-(1 / a * ‖0 - lat k‖ ^ 2))) := by
        refine tsum_le_tsum fun k => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt k)
    _ = ENNReal.ofReal (a ^ sStar) * gaussSum (1 / a) 0 := by
        rw [ENNReal.tsum_mul_left]; rfl
    _ ≤ ENNReal.ofReal (a ^ sStar) *
          ENNReal.ofReal (Real.exp 3 * (2 * π / (1 / a)) ^ ((3 : ℝ) / 2)) :=
        by gcongr; exact gaussSum_le_small (by positivity) (by rw [div_le_one ha0]; exact ha) 0
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [div_div_eq_mul_div, div_one, Real.mul_rpow (by positivity) ha0.le,
          Real.rpow_add ha0]
        ring

/-- `sobolevIndex` of the pseudo-Maxwellian kernel is `s* = 15/4`. -/
private theorem sobolevIndex_κ : sobolevIndex κ = sStar := by
  norm_num [sobolevIndex, sStar, widthExponent, κ, Kernel.constant]

/-- The radial integrand `B² A^{-3} A^{s*+3/2} = B² A^{9/4}` is integrable. -/
theorem sobolev_radial_integrable :
    Integrable fun v : Vel => B v ^ 2 * A v ^ (-(3 : ℝ)) * A v ^ (sStar + 3 / 2) := by
  have hA : Continuous A := continuous_const.add (D_continuous.pow 2)
  have hcont : Continuous fun v : Vel => B v ^ 2 * A v ^ (-(3 : ℝ)) * A v ^ (sStar + 3 / 2) :=
    ((B_continuous.pow 2).mul (hA.rpow_const fun v => Or.inl (A_pos v).ne')).mul
      (hA.rpow_const fun v => Or.inl (A_pos v).ne')
  refine ((sobolev_weight_integrable κ).const_mul ((2 : ℝ) ^ (9 / 4 : ℝ))).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun v => ?_)
  have hAv := A_pos v
  have hD := one_le_D v
  have hAD : A v ≤ 2 * D v ^ 2 := by unfold A; nlinarith
  rw [sobolevIndex_κ, Real.norm_of_nonneg (by positivity), mul_assoc,
    ← Real.rpow_add hAv]
  have e1 : -(3 : ℝ) + (sStar + 3 / 2) = 9 / 4 := by unfold sStar; norm_num
  have e2 : 2 * sStar - 3 = 9 / 2 := by unfold sStar; norm_num
  rw [e1, e2]
  have h1 : A v ^ (9 / 4 : ℝ) ≤ (2 : ℝ) ^ (9 / 4 : ℝ) * width κ v ^ (9 / 2 : ℝ) := by
    refine (Real.rpow_le_rpow hAv.le hAD (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by linarith)]
    norm_num [D]
  calc B v ^ 2 * A v ^ (9 / 4 : ℝ) ≤ B v ^ 2 * ((2 : ℝ) ^ (9 / 4 : ℝ) * width κ v ^ (9 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = _ := by unfold B; ring

/-- Continuity of the majorant. -/
private theorem ampMajor_continuous (lam : ℝ) : Continuous (ampMajor lam) := by
  have hA : Continuous A := continuous_const.add (D_continuous.pow 2)
  unfold ampMajor
  exact (B_continuous.mul (hA.rpow_const fun v => Or.inl (A_pos v).ne')).mul
    (continuous_const.div (continuous_const.mul hA) fun v =>
      (mul_pos two_pos (A_pos v)).ne').neg.rexp

/-- The majorant is non-negative and at most `B A^{-3/2}`. -/
theorem ampMajor_le (lam : ℝ) (hlam : 0 ≤ lam) (v : Vel) :
    0 ≤ ampMajor lam v ∧ ampMajor lam v ≤ B v * A v ^ (-(3 / 2 : ℝ)) := by
  have hA := A_pos v
  have hB := B_pos v
  unfold ampMajor
  refine ⟨by positivity, mul_le_of_le_one_right (by positivity) ?_⟩
  rw [Real.exp_le_one_iff, neg_nonpos]
  positivity

/-- `B A^{-3/2} ≤ 1`. -/
private theorem B_mul_A_rpow_le_one (v : Vel) : B v * A v ^ (-(3 / 2 : ℝ)) ≤ 1 := by
  have hA : 1 ≤ A v := by unfold A; nlinarith [one_le_D v]
  have h := Real.rpow_le_one_of_one_le_of_nonpos hA (by norm_num : -(3 / 2 : ℝ) ≤ 0)
  exact (mul_le_mul (profile_le_one κ v) h (by positivity) zero_le_one).trans_eq (one_mul 1)

/-- The square of the majorant. -/
private theorem ampMajor_sq (lam : ℝ) (v : Vel) :
    ampMajor lam v ^ 2 = B v ^ 2 * A v ^ (-(3 : ℝ)) * Real.exp (-(lam / A v)) := by
  have hA := A_pos v
  unfold ampMajor
  rw [mul_pow, mul_pow, ← Real.rpow_natCast (A v ^ _), ← Real.rpow_mul hA.le, sq (Real.exp _),
    ← Real.exp_add]
  congr 3
  · norm_num
  · field_simp; ring

/-- Integrability of `g` and `|g|²` from a bound by a multiple of `B A^{-3/2}`. -/
private theorem integrable_of_le_B_mul_A {g : Vel → ℝ} (hg : Continuous g) {K : ℝ}
    (h : ∀ v, |g v| ≤ K * (B v * A v ^ (-(3 / 2 : ℝ)))) :
    Integrable g ∧ Integrable fun v => ‖g v‖ ^ 2 := by
  have hP := B_mul_A_rpow_integrable
  refine ⟨(hP.const_mul K).mono' hg.aestronglyMeasurable (ae_of_all _ fun v => h v),
    (hP.const_mul (K ^ 2)).mono' (hg.norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)⟩
  have h0 : 0 ≤ B v * A v ^ (-(3 / 2 : ℝ)) := by have := A_pos v; have := B_pos v; positivity
  have h1 := B_mul_A_rpow_le_one v
  rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, sq_abs]
  have hK : 0 ≤ K * (B v * A v ^ (-(3 / 2 : ℝ))) := (abs_nonneg _).trans (h v)
  calc g v ^ 2 = |g v| ^ 2 := (sq_abs _).symm
    _ ≤ (K * (B v * A v ^ (-(3 / 2 : ℝ)))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h v) 2
    _ = K ^ 2 * (B v * A v ^ (-(3 / 2 : ℝ))) * (B v * A v ^ (-(3 / 2 : ℝ))) := by ring
    _ ≤ K ^ 2 * (B v * A v ^ (-(3 / 2 : ℝ))) * 1 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := mul_one _

/-- The datum (1.2) belongs to `H^{15/4}(𝕋³ × ℝ³)`. -/
theorem datum_phaseSobolev (d : ℝ) : phaseSobolevSq sStar (datum d) < ⊤ := by
  obtain ⟨C, hC0, hC⟩ := amp_deriv_le
  have hs0 : 0 ≤ sStar := by unfold sStar; norm_num
  have hs4 : sStar ≤ ((4 : ℕ) : ℝ) := by unfold sStar; norm_num
  set lam : Lattice → ℝ := fun k => π ^ 2 * ‖lat k‖ ^ 2 with hlam
  have hlam0 : ∀ k, 0 ≤ lam k := fun k => by positivity
  set a : Lattice → Vel → ℝ := fun k v => d * amp (lam k) v with ha
  have hac : ∀ k, ContDiff ℝ ∞ (a k) := fun k => contDiff_const.mul (amp_contDiff _)
  have hDa : ∀ k (n : ℕ), n ≤ 4 → ∀ v,
      ‖iteratedFDeriv ℝ n (a k) v‖ ≤ |d| * C * ampMajor (lam k) v := by
    intro k n hn v
    have e : a k = d • amp (lam k) := rfl
    rw [e, iteratedFDeriv_const_smul_apply ((amp_contDiff _).contDiffAt.of_le
      (by exact_mod_cast le_top)), norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC _ (hlam0 k) n hn v) (abs_nonneg _)
  have hDa' : ∀ k (n : ℕ), n ≤ 4 → ∀ v,
      |‖iteratedFDeriv ℝ n (a k) v‖| ≤ |d| * C * (B v * A v ^ (-(3 / 2 : ℝ))) := by
    intro k n hn v
    rw [abs_norm]
    exact (hDa k n hn v).trans (mul_le_mul_of_nonneg_left (ampMajor_le _ (hlam0 k) v).2
      (by positivity))
  have hcontD : ∀ k (n : ℕ), Continuous fun v => ‖iteratedFDeriv ℝ n (a k) v‖ := fun k n =>
    ((hac k).continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  have hM2 : ∀ k, Integrable fun v => ampMajor (lam k) v ^ 2 := by
    intro k
    refine (integrable_of_le_B_mul_A (ampMajor_continuous (lam k)) (K := 1)
      (fun v => ?_)).2.congr (ae_of_all _ fun v => ?_)
    · rw [abs_of_nonneg (ampMajor_le _ (hlam0 k) v).1, one_mul]
      exact (ampMajor_le _ (hlam0 k) v).2
    · simp [Real.norm_eq_abs, sq_abs]
  -- the velocity Sobolev bound for each lattice point
  set K₀ : ℝ := 4 ^ 4 * (4 * (|d| * C) ^ 2) with hK₀
  have hvel : ∀ k, ∫⁻ ζ, ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ sStar *
      ‖𝓕 (fun v => (a k v : ℂ)) ζ‖ ^ 2) ≤
        ENNReal.ofReal K₀ * ∫⁻ v, ENNReal.ofReal (ampMajor (lam k) v ^ 2) := by
    intro k
    have hi : ∀ j : ℕ, j ≤ 4 → Integrable fun v => ‖iteratedFDeriv ℝ j (a k) v‖ := fun j hj =>
      (integrable_of_le_B_mul_A (hcontD k j) (hDa' k j hj)).1
    have h₂ : Integrable fun v => ‖a k v‖ ^ 2 := by
      have := (integrable_of_le_B_mul_A (hcontD k 0) (hDa' k 0 (by norm_num))).2
      simpa only [norm_iteratedFDeriv_zero, norm_norm] using this
    have hn : Integrable fun v => ‖iteratedFDeriv ℝ 4 (a k) v‖ ^ 2 := by
      have := (integrable_of_le_B_mul_A (hcontD k 4) (hDa' k 4 le_rfl)).2
      simpa only [norm_norm] using this
    obtain ⟨hint, hle⟩ := derivative_sobolev_bound (E := Vel) (f := a k) (n := 4) hs0 hs4
      (hac k) hi h₂ hn
    rw [finrank_euclideanSpace, Fintype.card_fin] at hle
    have hb0 : ∀ v, ‖a k v‖ ^ 2 ≤ (|d| * C) ^ 2 * ampMajor (lam k) v ^ 2 := by
      intro v
      have := hDa k 0 (by norm_num) v
      rw [norm_iteratedFDeriv_zero] at this
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) this 2
    have hb4 : ∀ v, ‖iteratedFDeriv ℝ 4 (a k) v‖ ^ 2 ≤ (|d| * C) ^ 2 * ampMajor (lam k) v ^ 2 := by
      intro v
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hDa k 4 le_rfl v) 2
    have i0 := integral_mono h₂ ((hM2 k).const_mul _) hb0
    have i4 := integral_mono hn ((hM2 k).const_mul _) hb4
    rw [integral_const_mul] at i0 i4
    have hM0 : 0 ≤ ∫ v, ampMajor (lam k) v ^ 2 := integral_nonneg fun _ => sq_nonneg _
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity),
      ← ofReal_integral_eq_lintegral_ofReal (hM2 k) (ae_of_all _ fun _ => sq_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (hle.trans ?_)
    push_cast
    rw [hK₀]
    nlinarith [sq_nonneg (|d| * C)]
  -- the weight and the shift `η = ζ + k`
  have hk : ∀ k, ∫⁻ η, ENNReal.ofReal ((1 + 4 * π ^ 2 * (‖lat k‖ ^ 2 + ‖η‖ ^ 2)) ^ sStar *
      ‖phaseCoeff (datum d) k η‖ ^ 2) ≤
        ∫⁻ v, ENNReal.ofReal ((12 * π ^ 2) ^ sStar * K₀) *
          ENNReal.ofReal ((1 + ‖lat k‖ ^ 2) ^ sStar * ampMajor (lam k) v ^ 2) := by
    intro k
    simp_rw [phaseCoeff_datum]
    rw [← lintegral_add_right_eq_self (fun η => ENNReal.ofReal
      ((1 + 4 * π ^ 2 * (‖lat k‖ ^ 2 + ‖η‖ ^ 2)) ^ sStar *
        ‖𝓕 (fun v => ((d * amp (π ^ 2 * ‖lat k‖ ^ 2) v : ℝ) : ℂ)) (η - lat k)‖ ^ 2)) (lat k)]
    simp only [add_sub_cancel_right]
    calc _ ≤ ∫⁻ ζ, ENNReal.ofReal ((12 * π ^ 2) ^ sStar * (1 + ‖lat k‖ ^ 2) ^ sStar) *
            ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ sStar * ‖𝓕 (fun v => (a k v : ℂ)) ζ‖ ^ 2) := by
          refine lintegral_mono fun ζ => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := phase_weight_le k ζ hs0
          calc _ ≤ (12 * π ^ 2) ^ sStar * (1 + ‖lat k‖ ^ 2) ^ sStar * (1 + ‖ζ‖ ^ 2) ^ sStar *
                ‖𝓕 (fun v => (a k v : ℂ)) ζ‖ ^ 2 :=
                mul_le_mul_of_nonneg_right this (sq_nonneg _)
            _ = _ := by ring
      _ = ENNReal.ofReal ((12 * π ^ 2) ^ sStar * (1 + ‖lat k‖ ^ 2) ^ sStar) *
            ∫⁻ ζ, ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ sStar * ‖𝓕 (fun v => (a k v : ℂ)) ζ‖ ^ 2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((12 * π ^ 2) ^ sStar * (1 + ‖lat k‖ ^ 2) ^ sStar) *
            (ENNReal.ofReal K₀ * ∫⁻ v, ENNReal.ofReal (ampMajor (lam k) v ^ 2)) :=
          by gcongr; exact hvel k
      _ = _ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1; funext v
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  -- sum over the lattice
  set Cl : ℝ := Real.exp 3 * (2 * π) ^ (3 / 2 : ℝ)
  have hsum : ∀ v, ∑' k : Lattice, ENNReal.ofReal ((1 + ‖lat k‖ ^ 2) ^ sStar *
      ampMajor (lam k) v ^ 2) ≤
        ENNReal.ofReal (Cl * (B v ^ 2 * A v ^ (-(3 : ℝ)) * A v ^ (sStar + 3 / 2))) := by
    intro v
    have hA1 : 1 ≤ A v := by unfold A; nlinarith [one_le_D v]
    have hW : 0 ≤ B v ^ 2 * A v ^ (-(3 : ℝ)) := by have := A_pos v; positivity
    calc _ = ∑' k : Lattice, ENNReal.ofReal (B v ^ 2 * A v ^ (-(3 : ℝ))) *
          ENNReal.ofReal ((1 + ‖lat k‖ ^ 2) ^ sStar * Real.exp (-(π ^ 2 * ‖lat k‖ ^ 2 / A v))) := by
          refine tsum_congr fun k => ?_
          rw [← ENNReal.ofReal_mul hW, ampMajor_sq]
          congr 1
          simp only [hlam]
          ring
      _ = ENNReal.ofReal (B v ^ 2 * A v ^ (-(3 : ℝ))) * ∑' k : Lattice, ENNReal.ofReal
          ((1 + ‖lat k‖ ^ 2) ^ sStar * Real.exp (-(π ^ 2 * ‖lat k‖ ^ 2 / A v))) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (B v ^ 2 * A v ^ (-(3 : ℝ))) *
            ENNReal.ofReal (Cl * A v ^ (sStar + 3 / 2)) :=
          by gcongr; exact lattice_weight_sum_le hA1
      _ = _ := by rw [← ENNReal.ofReal_mul hW]; congr 1; ring
  have hmeas : ∀ k : Lattice, AEMeasurable fun v => ENNReal.ofReal ((12 * π ^ 2) ^ sStar * K₀) *
      ENNReal.ofReal ((1 + ‖lat k‖ ^ 2) ^ sStar * ampMajor (lam k) v ^ 2) := fun k =>
    (measurable_const.mul (ENNReal.measurable_ofReal.comp
      (measurable_const.mul ((ampMajor_continuous _).measurable.pow_const 2)))).aemeasurable
  calc phaseSobolevSq sStar (datum d)
      ≤ ∑' k : Lattice, ∫⁻ v, ENNReal.ofReal ((12 * π ^ 2) ^ sStar * K₀) *
          ENNReal.ofReal ((1 + ‖lat k‖ ^ 2) ^ sStar * ampMajor (lam k) v ^ 2) :=
        tsum_le_tsum hk
    _ = ∫⁻ v, ENNReal.ofReal ((12 * π ^ 2) ^ sStar * K₀) * ∑' k : Lattice,
          ENNReal.ofReal ((1 + ‖lat k‖ ^ 2) ^ sStar * ampMajor (lam k) v ^ 2) := by
        rw [← lintegral_tsum hmeas]
        congr 1; funext v
        rw [ENNReal.tsum_mul_left]
    _ ≤ ∫⁻ v, ENNReal.ofReal ((12 * π ^ 2) ^ sStar * K₀) *
          ENNReal.ofReal (Cl * (B v ^ 2 * A v ^ (-(3 : ℝ)) * A v ^ (sStar + 3 / 2))) :=
        lintegral_mono fun v => by gcongr; exact hsum v
    _ = ENNReal.ofReal ((12 * π ^ 2) ^ sStar * K₀) *
          ∫⁻ v, ENNReal.ofReal (Cl * (B v ^ 2 * A v ^ (-(3 : ℝ)) * A v ^ (sStar + 3 / 2))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (sobolev_radial_integrable.const_mul Cl).lintegral_lt_top

/-! ### Theorem 1: the datum -/

/-- The properties of the periodic datum (1.2) claimed in Theorem 1. -/
theorem datum_properties {d : ℝ} (hd : 0 < d) : DatumProperties d where
  positive := datum_pos hd
  periodic := datum_periodic d
  analytic := datum_analyticOnNhd d
  energy := datum_energy_phase hd.le
  sobolev := datum_phaseSobolev d

end BoltzmannBlowup.Torus
