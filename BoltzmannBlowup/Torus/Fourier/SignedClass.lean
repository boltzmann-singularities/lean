module

public import BoltzmannBlowup.Torus.Fourier.Variables
public import BoltzmannBlowup.Torus.Fourier.SignedSource

/-!
# Coefficients of gases in a signed class (§4.1, `eq:signed`)

For a gas bounded by `C W` on the slab, the spatial and phase coefficients
are absolutely convergent integrals (`W_cell_integrable`). We prove the
dominated convergence of the moving-frame coefficients (`psi_tendsto`), used
to pass (4.3), `eq:four`, to the limit of the signed iterates, and the splitting of the
coefficient of the signed map into free and source parts (`psi_signedMap`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-! ### Integrability of the weight over the torus -/

/-- The unit cell is measurable. -/
theorem fourier_cell_measurable : MeasurableSet cell := by
  have : cell = ⋂ i : Fin 3, (fun x : Vel => x i) ⁻¹' Ico 0 1 := by ext x; simp [cell]
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (by fun_prop)

private theorem fourierLimit_add_lat_mem_cell_iff (y : Vel) (k : Lattice) :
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

private theorem fourierLimit_tsum_indicator_cell (y : Vel) :
    ∑' k : Lattice, cell.indicator (fun _ => (1 : ℝ≥0∞)) (y + lat k) = 1 := by
  rw [tsum_eq_single (fun i => -⌊y i⌋)]
  · simp [indicator, fourierLimit_add_lat_mem_cell_iff]
  · intro k hk; simp [indicator, fourierLimit_add_lat_mem_cell_iff, hk]

/-- Unfolding: `∫_cell ∑ₖ F(x - k) dx = ∫ F`. -/
private theorem fourierLimit_lintegral_cell_unfold {F : Vel → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in cell, ∑' k : Lattice, F (x - lat k) = ∫⁻ x, F x := by
  rw [lintegral_tsum (f := fun k x => F (x - lat k))
    fun k => (hF.comp (measurable_id.sub_const _)).aemeasurable]
  have h : ∀ k : Lattice, ∫⁻ x in cell, F (x - lat k) =
      ∫⁻ y, cell.indicator (fun _ => (1 : ℝ≥0∞)) (y + lat k) * F y := by
    intro k
    rw [← lintegral_indicator fourier_cell_measurable,
      ← lintegral_add_right_eq_self _ (lat k)]
    congr 1; funext y
    by_cases hy : y + lat k ∈ cell <;> simp [indicator, hy]
  simp_rw [h]
  rw [← lintegral_tsum (f := fun k y => cell.indicator (fun _ => (1 : ℝ≥0∞)) (y + lat k) * F y)
    fun k => ((measurable_const.indicator fourier_cell_measurable).comp
    (measurable_id.add_const _)).aemeasurable.mul hF.aemeasurable]
  congr 1; funext y
  rw [ENNReal.tsum_mul_right, fourierLimit_tsum_indicator_cell, one_mul]

/-- The unit cell lies in the closed ball of radius two. -/
theorem fourier_cell_subset : cell ⊆ Metric.closedBall (0 : Vel) 2 := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have h : ∀ i, ‖x i‖ ^ 2 ≤ 1 := fun i => by
    have := hx i
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [this.1, this.2]
  rw [Real.sqrt_le_left (by norm_num), Fin.sum_univ_three]
  linarith [h 0, h 1, h 2]

private theorem fourierLimit_volume_cell_le : volume cell ≤ volume (Metric.closedBall (0 : Vel) 2) :=
  measure_mono fourier_cell_subset

/-- `∫_cell H(t,x,v) dx ≤ B(V) (4π/D(V)²)^{3/2}`. -/
private theorem fourierLimit_lintegral_cell_H (t : ℝ) (v : Vel) :
    ∫⁻ x in cell, ENNReal.ofReal (H t x v) =
      ENNReal.ofReal (B v * (Real.pi / (D v ^ 2 / 4)) ^ (3 / 2 : ℝ)) := by
  have hc := D_sq_div_pos v
  have e1 : ∀ x, ENNReal.ofReal (H t x v) = ENNReal.ofReal (B v) *
      ∑' k : Lattice, ENNReal.ofReal (Real.exp (-(D v ^ 2 / 4 * ‖(x - lat k) - -(τ t • v)‖ ^ 2))) := by
    intro x
    rw [H_eq_theta, ENNReal.ofReal_mul (B_pos v).le, ofReal_theta hc]
    congr 1
    unfold gaussSum
    refine tsum_congr fun k => ?_
    rw [show x - lat k - -(τ t • v) = x + τ t • v - lat k by abel]
  simp_rw [e1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    fourierLimit_lintegral_cell_unfold (F := fun x => ENNReal.ofReal
      (Real.exp (-(D v ^ 2 / 4 * ‖x - -(τ t • v)‖ ^ 2)))) (by fun_prop),
    counting_lintegral_gauss hc, ← ENNReal.ofReal_mul (B_pos v).le]
  congr 3
  simp

/-- `B(V) ≤ V^{-3}` and `V^{2/3} ≤ D(V)`, so `B D^{-3} ≤ V^{-5}`. -/
private theorem fourierLimit_B_div_D_cube (v : Vel) : B v / D v ^ 3 ≤ bracket v ^ (-5 / 2 * 2 : ℝ) := by
  have hb : 1 ≤ bracket v := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hl : 1 ≤ Real.log (Real.exp 1 + bracket v) := by
    rw [Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])]
    linarith
  have hdeg : degree κ = 3 := by simp [degree, κ, Kernel.constant]
  have hwe : widthExponent κ = 2 / 3 := by simp [widthExponent, κ, Kernel.constant]
  have hB : B v ≤ (bracket v ^ 3)⁻¹ := by
    unfold B profile
    rw [hdeg, one_div, show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    refine inv_anti₀ (by positivity) ?_
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hl (by norm_num))
  have hD : bracket v ^ 2 ≤ D v ^ 3 := by
    unfold D width
    rw [hwe, mul_pow]
    have h1 : (bracket v ^ (2 / 3 : ℝ)) ^ 3 = bracket v ^ 2 := by
      rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
    rw [h1]
    exact le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (Real.one_le_rpow hl (by norm_num)))
  have hDpos : 0 < D v := lt_of_lt_of_le one_pos (one_le_D v)
  rw [show (-5 / 2 * 2 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_natCast, div_eq_mul_inv]
  calc B v * (D v ^ 3)⁻¹ ≤ (bracket v ^ 3)⁻¹ * (bracket v ^ 2)⁻¹ :=
        mul_le_mul hB (inv_anti₀ (by positivity) hD) (by positivity) (by positivity)
    _ = (bracket v ^ 5)⁻¹ := by rw [← mul_inv, ← pow_add]

/-- Integrability of the weight over the torus: `W(t,·,v)` is integrable on
the cell, and `∫_cell W(t,x,v) dx ≤ (4π)^{3/2} B(V) D(V)^{-3} + |cell| P(V)` is
integrable in `v`. -/
theorem W_cell_integrable (t : ℝ) :
    (∀ v, IntegrableOn (fun x => W t x v) cell) ∧
      Integrable (fun v => ∫ x in cell, W t x v) := by
  have hWc : Continuous (fun z : ℝ × Vel × Vel => W z.1 z.2.1 z.2.2) := W_continuous
  have h1 : ∀ v, IntegrableOn (fun x => W t x v) cell := by
    intro v
    have hc : Continuous (fun x => W t x v) :=
      hWc.comp (g := fun z : ℝ × Vel × Vel => W z.1 z.2.1 z.2.2)
        (f := fun x : Vel => (t, x, v)) (by fun_prop)
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 2)).mono_set
      fourier_cell_subset
  refine ⟨h1, ?_⟩
  have hm : StronglyMeasurable (fun v => ∫ x in cell, W t x v) := by
    have : Measurable (fun p : Vel × Vel => W t p.2 p.1) :=
      (hWc.comp (g := fun z : ℝ × Vel × Vel => W z.1 z.2.1 z.2.2)
        (f := fun p : Vel × Vel => (t, p.2, p.1)) (by fun_prop)).measurable
    exact this.stronglyMeasurable.integral_prod_right' (ν := volume.restrict cell)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  -- the lower integral
  set V₂ := (volume (Metric.closedBall (0 : Vel) 2)).toReal
  have hfin : volume (Metric.closedBall (0 : Vel) 2) ≠ ⊤ := measure_closedBall_lt_top.ne
  set bound : Vel → ℝ := fun v => (4 * Real.pi) ^ (3 / 2 : ℝ) * bracket v ^ (-5 / 2 * 2 : ℝ) +
    V₂ * bracket v ^ (-(19 / 6 : ℝ) / 2 * 2)
  have hbi : Integrable bound := by
    refine Integrable.add (Integrable.const_mul ?_ _) (Integrable.const_mul ?_ _)
    · have := integrable_rpow_neg_one_add_norm_sq (E := Vel) (μ := volume) (r := 5)
        (by simp; norm_num)
      refine this.congr (Eventually.of_forall fun v => ?_)
      simp only
      rw [bracket, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      norm_num
    · have := integrable_rpow_neg_one_add_norm_sq (E := Vel) (μ := volume) (r := 19 / 6)
        (by simp; norm_num)
      refine this.congr (Eventually.of_forall fun v => ?_)
      simp only
      rw [bracket, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      norm_num
  have hb1 : ∀ v, 0 ≤ (4 * Real.pi) ^ (3 / 2 : ℝ) * bracket v ^ (-5 / 2 * 2 : ℝ) := fun v =>
    mul_nonneg (by positivity) (Real.rpow_nonneg (bracket_pos v).le _)
  have hb2 : ∀ v, 0 ≤ V₂ * bracket v ^ (-(19 / 6 : ℝ) / 2 * 2) := fun v =>
    mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (bracket_pos v).le _)
  have hb0 : ∀ v, 0 ≤ bound v := fun v => add_nonneg (hb1 v) (hb2 v)
  refine (hasFiniteIntegral_iff_ofReal ?_).mpr ?_
  · exact Eventually.of_forall fun v => setIntegral_nonneg fourier_cell_measurable
      fun x _ => (W_pos t x v).le
  refine lt_of_le_of_lt (lintegral_mono fun v => ?_ : _ ≤ ∫⁻ v, ENNReal.ofReal (bound v))
    (by rw [← ofReal_integral_eq_lintegral_ofReal hbi (Eventually.of_forall fun v => by
      exact hb0 v)]; exact ENNReal.ofReal_lt_top)
  rw [ofReal_integral_eq_lintegral_ofReal (h1 v) (Eventually.of_forall fun x => (W_pos t x v).le)]
  have hDpos : 0 < D v := lt_of_lt_of_le one_pos (one_le_D v)
  calc ∫⁻ x in cell, ENNReal.ofReal (W t x v)
      = (∫⁻ x in cell, ENNReal.ofReal (H t x v)) + ∫⁻ x in cell, ENNReal.ofReal (P v) := by
        have := lintegral_add_right (μ := volume.restrict cell)
          (fun x => ENNReal.ofReal (H t x v)) (measurable_const (a := ENNReal.ofReal (P v)))
        rw [← this]
        refine lintegral_congr fun x => ?_
        rw [W, ENNReal.ofReal_add (H_pos t x v).le (P_pos v).le]
    _ ≤ ENNReal.ofReal ((4 * Real.pi) ^ (3 / 2 : ℝ) * bracket v ^ (-5 / 2 * 2 : ℝ)) +
          ENNReal.ofReal (V₂ * bracket v ^ (-(19 / 6 : ℝ) / 2 * 2)) := by
        gcongr ?_ + ?_
        · rw [fourierLimit_lintegral_cell_H]
          refine ENNReal.ofReal_le_ofReal ?_
          have : (Real.pi / (D v ^ 2 / 4)) ^ (3 / 2 : ℝ) = (4 * Real.pi) ^ (3 / 2 : ℝ) / D v ^ 3 := by
            rw [show Real.pi / (D v ^ 2 / 4) = (4 * Real.pi) / D v ^ 2 by field_simp,
              Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast (D v) 2,
              ← Real.rpow_mul hDpos.le]
            norm_num
          rw [this, mul_div_assoc', mul_comm (B v), mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (fourierLimit_B_div_D_cube v) (by positivity)
        · rw [setLIntegral_const]
          have hP : P v = bracket v ^ (-(19 / 6 : ℝ) / 2 * 2) := by
            unfold P δ; congr 1; norm_num
          calc ENNReal.ofReal (P v) * volume cell ≤ ENNReal.ofReal (P v) *
                ENNReal.ofReal V₂ := by
                refine mul_le_mul' le_rfl ?_
                rw [ENNReal.ofReal_toReal hfin]
                exact fourierLimit_volume_cell_le
            _ = ENNReal.ofReal (V₂ * bracket v ^ (-(19 / 6 : ℝ) / 2 * 2)) := by
                rw [← ENNReal.ofReal_mul (P_pos v).le, mul_comm, hP]
    _ = ENNReal.ofReal (bound v) := by
        rw [← ENNReal.ofReal_add (hb1 v) (hb2 v)]

/-- The signed source of a gas in a signed class is again in a signed class
(periodicity of the free lines, measurability of the parametric
integrals, and the line estimates `LineWeight W P Cρ₀ Cg₀` for the gain and
the loss, with `|Q(g,g)| ≤ C² (Q⁺(W,W) + W ρ_W)`; see `fourierSigned_source_class`). -/
theorem source_class {C : ℝ} {g : Gas} (hg : SignedClass C g) :
    ∃ C' : ℝ, SignedClass C' (source g) :=
  ⟨_, fourierSigned_source_class hg⟩

/-! ### Slices bounded by the weight -/

/-- A phase function at time `t`, measurable and bounded by `A W(t)`. -/
structure SliceBound (A t : ℝ) (f : Vel → Vel → ℝ) : Prop where
  /-- Joint measurability. -/
  measurable : Measurable (fun p : Vel × Vel => f p.1 p.2)
  /-- The weighted bound. -/
  bound : ∀ x v, |f x v| ≤ A * W t x v

/-- A time slice of a gas in a signed class is bounded by `C W(t)`. -/
theorem SignedClass.slice {C : ℝ} {g : Gas} (hg : SignedClass C g) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 2) : SliceBound C t (g t) where
  measurable := hg.borel.comp (measurable_const.prodMk measurable_id)
  bound := hg.bound t ht

/-- A slice bound is stable under multiplication by a constant. -/
theorem SliceBound.const_mul {A t : ℝ} {f : Vel → Vel → ℝ} (hf : SliceBound A t f) (c : ℝ) :
    SliceBound (|c| * A) t (fun x v => c * f x v) where
  measurable := hf.measurable.const_mul c
  bound x v := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.bound x v) (abs_nonneg c)

/-- `|e^{-ir}| = 1` for real `r`. -/
theorem norm_cexp_neg_mul_I (r : ℝ) : ‖Complex.exp (-(r : ℂ) * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_neg]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The integrand of the spatial coefficient. -/
def xInt (f : Vel → Vel → ℝ) (k : Lattice) (v x : Vel) : ℂ :=
  Complex.exp (-((2 * Real.pi * ⟪lat k, x⟫ : ℝ) : ℂ) * Complex.I) * (f x v : ℂ)

private theorem xInt_measurable {f : Vel → Vel → ℝ}
    (hf : Measurable (fun p : Vel × Vel => f p.1 p.2)) (k : Lattice) :
    Measurable (fun p : Vel × Vel => xInt f k p.1 p.2) := by
  unfold xInt
  have h2 : Measurable (fun p : Vel × Vel => f p.2 p.1) := hf.comp measurable_swap
  refine Measurable.mul ?_ (Complex.measurable_ofReal.comp h2)
  exact Complex.measurable_exp.comp (by fun_prop)

private theorem norm_xInt (f : Vel → Vel → ℝ) (k : Lattice) (v x : Vel) :
    ‖xInt f k v x‖ = |f x v| := by
  unfold xInt
  rw [norm_mul, norm_cexp_neg_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- For a slice bounded by `A W(t)` the spatial integrand of each coefficient is integrable
on the cell. -/
theorem SliceBound.xInt_integrable {A t : ℝ} {f : Vel → Vel → ℝ} (hf : SliceBound A t f)
    (k : Lattice) (v : Vel) : Integrable (xInt f k v) (volume.restrict cell) := by
  refine Integrable.mono' (((W_cell_integrable t).1 v).const_mul A) ?_
    (Eventually.of_forall fun x => ?_)
  · exact ((xInt_measurable hf.measurable k).comp (measurable_const.prodMk measurable_id)
      ).aestronglyMeasurable
  · rw [norm_xInt]; exact hf.bound x v

/-- The spatial coefficients of a slice bounded by `A W(t)` are bounded by
`A ∫_cell W(t,x,v) dx`. -/
theorem SliceBound.xCoeff_norm_le {A t : ℝ} {f : Vel → Vel → ℝ} (hf : SliceBound A t f)
    (k : Lattice) (v : Vel) : ‖xCoeff f k v‖ ≤ A * ∫ x in cell, W t x v := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (((W_cell_integrable t).1 v).const_mul A)
    (Eventually.of_forall fun x => ?_)
  change ‖xInt f k v x‖ ≤ _
  rw [norm_xInt]; exact hf.bound x v

/-- The spatial coefficient of a measurable phase function is strongly measurable in velocity. -/
theorem xCoeff_measurable {f : Vel → Vel → ℝ} (hf : Measurable (fun p : Vel × Vel => f p.1 p.2))
    (k : Lattice) : StronglyMeasurable (fun v => xCoeff f k v) :=
  (xInt_measurable hf k).stronglyMeasurable.integral_prod_right' (ν := volume.restrict cell)

/-- The integrand of `φ_k(η)`. -/
def vInt (f : Vel → Vel → ℝ) (k : Lattice) (η v : Vel) : ℂ :=
  Complex.exp (-((⟪η, v⟫ : ℝ) : ℂ) * Complex.I) * xCoeff f k v

/-- For a slice bounded by `A W(t)` the velocity integrand of each phase coefficient is
integrable. -/
theorem SliceBound.vInt_integrable {A t : ℝ} {f : Vel → Vel → ℝ} (hf : SliceBound A t f)
    (k : Lattice) (η : Vel) : Integrable (vInt f k η) := by
  refine Integrable.mono' ((W_cell_integrable t).2.const_mul A) ?_
    (Eventually.of_forall fun v => ?_)
  · unfold vInt
    exact ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul
      (xCoeff_measurable hf.measurable k).aestronglyMeasurable
  · unfold vInt
    rw [norm_mul, norm_cexp_neg_mul_I, one_mul]
    exact hf.xCoeff_norm_le k v

/-- `|φ_k(η)| ≤ A ‖W(t)‖_{L¹(𝕋³×ℝ³)}`. -/
private theorem SliceBound.phi_norm_le {A t : ℝ} {f : Vel → Vel → ℝ} (hf : SliceBound A t f)
    (k : Lattice) (η : Vel) : ‖phi f k η‖ ≤ A * ∫ v, ∫ x in cell, W t x v := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((W_cell_integrable t).2.const_mul A)
    (Eventually.of_forall fun v => ?_)
  change ‖vInt f k η v‖ ≤ _
  unfold vInt
  rw [norm_mul, norm_cexp_neg_mul_I, one_mul]
  exact hf.xCoeff_norm_le k v

/-- Additivity of `φ_k` on slices bounded by the weight. -/
theorem phi_add {A B t : ℝ} {f h : Vel → Vel → ℝ} (hf : SliceBound A t f)
    (hh : SliceBound B t h) (k : Lattice) (η : Vel) :
    phi (fun x v => f x v + h x v) k η = phi f k η + phi h k η := by
  have hx : ∀ v, xCoeff (fun x v => f x v + h x v) k v = xCoeff f k v + xCoeff h k v := by
    intro v
    have := integral_add (hf.xInt_integrable k v) (hh.xInt_integrable k v)
    unfold xInt at this
    unfold xCoeff
    rw [← this]
    congr 1; funext x; push_cast; ring
  have := integral_add (hf.vInt_integrable k η) (hh.vInt_integrable k η)
  unfold vInt at this
  unfold phi
  rw [← this]
  congr 1; funext v; rw [hx]; ring

/-! ### Dominated convergence -/

/-- Dominated convergence of the coefficients: if gases of a signed class
converge pointwise on the slab, their moving-frame coefficients converge. -/
theorem psi_tendsto {C : ℝ} {G : ℕ → Gas} {g : Gas} (hG : ∀ n, SignedClass C (G n))
    (hg : SignedClass C g)
    (hlim : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, Tendsto (fun n => G n t x v) atTop (𝓝 (g t x v)))
    (k : Lattice) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (ζ : Vel) :
    Tendsto (fun n => psi (G n) k t ζ) atTop (𝓝 (psi g k t ζ)) := by
  set η := ζ + τ t • Kf k
  have hGs := fun n => (hG n).slice ht
  have hgs := hg.slice ht
  -- inner convergence of the spatial coefficients
  have hx : ∀ v, Tendsto (fun n => xCoeff (G n t) k v) atTop (𝓝 (xCoeff (g t) k v)) := by
    intro v
    refine tendsto_integral_of_dominated_convergence (fun x => C * W t x v)
      (fun n => ((hGs n).xInt_integrable k v).aestronglyMeasurable)
      (((W_cell_integrable t).1 v).const_mul C)
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · change ‖xInt (G n t) k v x‖ ≤ _
      rw [norm_xInt]; exact (hGs n).bound x v
    · exact ((Complex.continuous_ofReal.tendsto _).comp (hlim t ht x v)).const_mul _
  change Tendsto (fun n => phi (G n t) k η) atTop (𝓝 (phi (g t) k η))
  refine tendsto_integral_of_dominated_convergence (fun v => C * ∫ x in cell, W t x v)
    (fun n => ((hGs n).vInt_integrable k η).aestronglyMeasurable)
    ((W_cell_integrable t).2.const_mul C)
    (fun n => Eventually.of_forall fun v => ?_) (Eventually.of_forall fun v => ?_)
  · change ‖vInt (G n t) k η v‖ ≤ _
    unfold vInt
    rw [norm_mul, norm_cexp_neg_mul_I, one_mul]
    exact (hGs n).xCoeff_norm_le k v
  · exact (hx v).const_mul _

/-! ### The free part and the source part -/

private theorem free_eq_mul (d t : ℝ) (x v : Vel) : free d t x v = d * free 1 t x v := by
  simp only [free, datum_eq_theta]
  ring

/-- The free solution with unit amplitude is in the signed class of radius one. -/
theorem free_class : SignedClass 1 (free 1) where
  borel := by
    have h := datum_continuous 1
    have hc : Continuous (fun z : ℝ × Vel × Vel => (z.2.1 - z.1 • z.2.2, z.2.2)) :=
      Continuous.prodMk (by fun_prop) (by fun_prop)
    have : Continuous (fun z : ℝ × Vel × Vel => datum 1 (z.2.1 - z.1 • z.2.2) z.2.2) :=
      h.comp hc
    exact this.measurable
  periodic t x v k := by
    simp only [free]
    rw [show x + lat k - t • v = (x - t • v) + lat k by abel, datum_periodic]
  bound t _ x v := by
    have h0 : 0 ≤ free 1 t x v := (datum_pos one_pos _ _).le
    rw [abs_of_nonneg h0, one_mul]
    exact (free_le_H zero_le_one t x v).trans (by
      rw [one_mul]; exact le_add_of_nonneg_right (P_pos v).le)

/-- The moving-frame coefficient of the signed map splits into the free
part and the source part. -/
theorem psi_signedMap {C : ℝ} {g : Gas} (hg : SignedClass C g) (d : ℝ) (k : Lattice)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (ζ : Vel) :
    psi (signedMap d g) k t ζ = d * psi (free 1) k t ζ + psi (source g) k t ζ := by
  obtain ⟨C', hs⟩ := source_class hg
  have h1 : signedMap d g t = fun x v => d * free 1 t x v + source g t x v := by
    funext x v
    simp only [signedMap, ht, ↓reduceIte, free_eq_mul d t x v]
  unfold psi
  rw [h1, phi_add ((free_class.slice ht).const_mul d) (hs.slice ht), phi_const_mul]

end BoltzmannBlowup.Torus
