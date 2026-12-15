module

public import BoltzmannBlowup.Data.Chain
public import BoltzmannBlowup.Data.GaussianIntegrals
public import BoltzmannBlowup.Mild.SmallData
public import BoltzmannBlowup.Singularity.Origin

/-!
# Smallness in the two comparison norms

The display in §1.3 after the references to Chen, Shen and Zhang and
Niesdroy concerns the datum (1.2), `eq:datum`. The spatial Fourier
estimate uses the exact exponent 3/2. For the W²,¹ norm we sum the L¹
norms of the spatial Fréchet derivatives of orders zero through two,
with the operator norm on each derivative. The data are smooth.

Both estimates hold for every kernel and for every free translate of
the datum. As the translate approaches the focus, its collision frequency
at the origin becomes arbitrarily large with both norms still small.

The main results are `datum_weighted_spatial_sobolev_bound`,
`datum_spatial_w21_bound`, `datum_comparison_small` and
`comparison_frequency_unbounded`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped FourierTransform Real RealInnerProductSpace ContDiff

namespace BoltzmannBlowup

/-- Fourier density of the squared L²_v H^{3/2}_x norm of V^{3/2}g. -/
def weightedSpatialDensity (g : Vel → Vel → ℝ) (z : Vel × Vel) : ℝ :=
  bracket z.2 ^ 3 * ((1 + ‖z.1‖ ^ 2) ^ (3 / 2 : ℝ) *
    ‖𝓕 (fun x => (g x z.2 : ℂ)) z.1‖ ^ 2)

/-- The first spatial norm in §1.3. Integrability is proved alongside the estimate. -/
def weightedSpatialSobolev (g : Vel → Vel → ℝ) : ℝ :=
  Real.sqrt (∫ z, weightedSpatialDensity g z ∂volume.prod volume)

/-- Operator norm of the order j spatial derivative at fixed velocity. -/
def spatialDerivativeNorm (g : Vel → Vel → ℝ) (j : ℕ) (z : Vel × Vel) : ℝ :=
  ‖iteratedFDeriv ℝ j (fun x => g x z.2) z.1‖

/-- The W²,¹_x L¹_v norm for smooth data in §1.3, including order zero. -/
def spatialW21 (g : Vel → Vel → ℝ) : ℝ :=
  ∑ j ∈ Finset.range 3, ∫ z, spatialDerivativeNorm g j z ∂volume.prod volume

private theorem integrate_slices {F : Vel × Vel → ℝ} {W : Vel → ℝ}
    (hm : Measurable F) (hn : ∀ z, 0 ≤ F z) (hi : Integrable W)
    (hs : ∀ v, Integrable (fun x => F (x, v)) ∧ (∫ x, F (x, v)) ≤ W v) :
    Integrable F (volume.prod volume) ∧ (∫ z, F z ∂volume.prod volume) ≤ ∫ v, W v := by
  have hu : Integrable (fun v => ∫ x, F (x, v)) := by
    refine hi.mono' hm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun x => hn (x, v))]
    exact (hs v).2
  have hF : Integrable F (volume.prod volume) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2
      ⟨Eventually.of_forall fun v => (hs v).1, ?_⟩
    simp_rw [Real.norm_of_nonneg (hn _)]
    exact hu
  exact ⟨hF, (integral_prod_symm _ hF).trans_le (integral_mono hu hi fun v => (hs v).2)⟩

private theorem bracket_one_for_comparison (v : Vel) : 1 ≤ bracket v :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

private theorem log_one_for_comparison (v : Vel) : 1 ≤ Real.log (Real.exp 1 + bracket v) := by
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
    (le_add_of_nonneg_right (bracket_pos v).le)

private theorem width_one_for_comparison (k : Kernel) (v : Vel) : 1 ≤ width k v :=
  one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (bracket_one_for_comparison v)
      (by linarith only [(width_range k).1] : 0 ≤ widthExponent k))
    (Real.one_le_rpow (log_one_for_comparison v) (by norm_num : (0 : ℝ) ≤ 1 / 24))

/-- Common borderline integrable majorant for the two velocity tails in §1.3. -/
private def comparisonTail (v : Vel) : ℝ :=
  (bracket v ^ 3 * Real.log (Real.exp 1 + bracket v) ^ (41 / 40 : ℝ))⁻¹

private theorem comparison_tail_integrable : Integrable comparisonTail :=
  integrable_critical_log (by norm_num)

/-! ## The weighted fractional spatial norm -/

private theorem weighted_spatial_tail (k : Kernel) (v : Vel) :
    bracket v ^ 3 * profile k v ^ 2 ≤ comparisonTail v := by
  have hV := bracket_pos v
  have hL := profile_log_pos v
  have hB : profile k v ≤ (bracket v ^ 3 * Real.log (Real.exp 1 + bracket v) ^ (9/10 : ℝ))⁻¹ := by
    rw [profile, one_div]
    refine inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [← Real.rpow_ofNat (bracket v) 3]
    exact Real.rpow_le_rpow_of_exponent_le (bracket_one_for_comparison v)
      (by unfold degree; linarith only [k.nonneg])
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (profile_pos k v).le hB 2)
    (pow_nonneg hV.le 3)).trans ?_
  rw [inv_pow, mul_pow, ← Real.rpow_mul_natCast hL.le]
  have hq := Real.rpow_le_rpow_of_exponent_le (log_one_for_comparison v)
    (by norm_num : (41 / 40 : ℝ) ≤ 9 / 10 * ((2 : ℕ) : ℝ))
  unfold comparisonTail
  refine le_trans ?_ (inv_anti₀ (by positivity)
    (mul_le_mul_of_nonneg_left hq (pow_nonneg hV.le 3)))
  exact le_of_eq (by field_simp)

/-- Convergence of the first velocity integral in §1.3, including γ = 0. -/
theorem comparison_sobolev_weight_integrable (k : Kernel) :
    Integrable (fun v => bracket v ^ 3 * profile k v ^ 2) := by
  refine comparison_tail_integrable.mono' ?_ (Eventually.of_forall fun v => ?_)
  · unfold profile bracket
    fun_prop
  · have hV := bracket_pos v
    rw [Real.norm_of_nonneg (by positivity)]
    exact weighted_spatial_tail k v

private theorem free_fourier_norm (k : Kernel) (d t : ℝ) (v ξ : Vel) :
    ‖𝓕 (fun x => (free k d t x v : ℂ)) ξ‖ = ‖𝓕 (shearedDatum k d v) ξ‖ := by
  let a := -t • v + v
  have he : (fun x => (free k d t x v : ℂ)) = shearedDatum k d v ∘ (fun x => x + a) := by
    funext x
    simp [free, shearedDatum, a, ← add_assoc, sub_eq_add_neg]
  have ht : 𝓕 (shearedDatum k d v ∘ (fun x => x + a)) ξ =
      Real.fourierChar ⟪a, ξ⟫ • 𝓕 (shearedDatum k d v) ξ :=
    congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
      (innerₗ Vel) (shearedDatum k d v) a) ξ
  rw [he, ht, Circle.norm_smul]

private theorem free_weighted_spatial_sobolev_bound (k : Kernel) (d t : ℝ) :
    Integrable (weightedSpatialDensity (free k d t)) (volume.prod volume) ∧
      weightedSpatialSobolev (free k d t) ^ 2 ≤
        d ^ 2 * π ^ 3 * (2 * π) ^ (3 / 2 : ℝ) * ∫ v, bracket v ^ 3 * profile k v ^ 2 := by
  have hn (z : Vel × Vel) : 0 ≤ weightedSpatialDensity (free k d t) z := by
    have hv := bracket_pos z.2
    unfold weightedSpatialDensity
    positivity
  have hm : Measurable (weightedSpatialDensity (free k d t)) := by
    unfold weightedSpatialDensity
    simp only [free_fourier_norm, sheared_fourier_sq]
    unfold width profile bracket
    fun_prop
  rw [weightedSpatialSobolev, Real.sq_sqrt (integral_nonneg hn), ← integral_const_mul]
  refine integrate_slices hm hn ((comparison_sobolev_weight_integrable k).const_mul _) ?_
  intro v
  obtain ⟨hi, hb⟩ := sheared_spatial_slice_bound_of_order k d v
    (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num)
  rw [show 2 * (3 / 2 : ℝ) - 3 = 0 by norm_num, Real.rpow_zero, mul_one] at hb
  simp only [weightedSpatialDensity, free_fourier_norm]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, mul_left_comm _ (bracket v ^ 3)]
  exact mul_le_mul_of_nonneg_left hb (pow_nonneg (bracket_pos v).le 3)

private theorem free_initial_eq (k : Kernel) (d : ℝ) : free k d 0 = datum k d := by
  funext x v
  simp only [free, zero_smul, sub_zero]

/-- The first estimate of §1.3 for (1.2). The squared norm has the universal
constant π³(2π)^{3/2}, also at the constant kernel of Chen, Shen and Zhang. -/
theorem datum_weighted_spatial_sobolev_bound (k : Kernel) (d : ℝ) :
    Integrable (weightedSpatialDensity (datum k d)) (volume.prod volume) ∧
      weightedSpatialSobolev (datum k d) ^ 2 ≤
        d ^ 2 * π ^ 3 * (2 * π) ^ (3 / 2 : ℝ) * ∫ v, bracket v ^ 3 * profile k v ^ 2 := by
  simpa only [free_initial_eq] using free_weighted_spatial_sobolev_bound k d 0

/-! ## Two spatial derivatives in L¹ -/

private theorem comparison_width_linear (k : Kernel) (v : Vel) :
    width k v ≤ (Real.exp 1 + 1) * bracket v := by
  have hV := bracket_pos v
  have h₁ := bracket_one_for_comparison v
  have hL : Real.log (Real.exp 1 + bracket v) ≤ (Real.exp 1 + 1) * bracket v := by
    linarith only [Real.log_le_sub_one_of_pos (add_pos (Real.exp_pos 1) hV),
      mul_le_mul_of_nonneg_left h₁ (Real.exp_pos 1).le]
  have hc : (Real.exp 1 + 1) ^ (1 / 24 : ℝ) ≤ Real.exp 1 + 1 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_left (Real.exp_pos 1).le : 1 ≤ Real.exp 1 + 1)
      (by norm_num : (1 / 24 : ℝ) ≤ 1)
  have hp : bracket v ^ (widthExponent k + 1 / 24) ≤ bracket v := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h₁
      (by linarith only [(width_range k).2] : widthExponent k + 1 / 24 ≤ 1)
  unfold width
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (profile_log_pos v).le hL (by norm_num : (0 : ℝ) ≤ 1 / 24))
    (Real.rpow_nonneg hV.le (widthExponent k))).trans ?_
  rw [Real.mul_rpow (by positivity) hV.le, mul_left_comm, ← Real.rpow_add hV]
  exact mul_le_mul hc hp (by positivity) (by positivity)

private theorem spatial_w21_tail (k : Kernel) (v : Vel) :
    profile k v * (width k v)⁻¹ ≤ (Real.exp 1 + 1) ^ 2 * comparisonTail v := by
  have hD := width_pos k v
  have hB := profile_pos k v
  have h := pow_le_pow_left₀ hD.le (comparison_width_linear k v) 2
  unfold comparisonTail
  rw [← energy_weight_eq k v, show width k v ^ (-3 : ℤ) = (width k v ^ 3)⁻¹ by norm_num]
  calc
    _ = width k v ^ 2 * (profile k v * (width k v ^ 3)⁻¹) := by field_simp
    _ ≤ ((Real.exp 1 + 1) * bracket v) ^ 2 * (profile k v * (width k v ^ 3)⁻¹) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

/-- Convergence of the second velocity integral in §1.3, including γ = 1. -/
theorem comparison_w21_weight_integrable (k : Kernel) :
    Integrable (fun v => profile k v * (width k v)⁻¹) := by
  refine (comparison_tail_integrable.const_mul ((Real.exp 1 + 1) ^ 2)).mono' ?_
    (Eventually.of_forall fun v => ?_)
  · unfold profile width bracket
    fun_prop
  · rw [Real.norm_of_nonneg (mul_nonneg (profile_pos k v).le (inv_nonneg.mpr (width_pos k v).le))]
    exact spatial_w21_tail k v

private theorem spatial_derivative_restrict (k : Kernel) (d t : ℝ) (j : ℕ) (z : Vel × Vel) :
    spatialDerivativeNorm (free k d t) j z =
      ‖(iteratedFDeriv ℝ j (fun p : Vel × Vel => datum k d p.1 p.2)
        (z.1 - t • z.2, z.2)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ Vel Vel)‖ := by
  let F := fun p : Vel × Vel => datum k d p.1 p.2
  let a : Vel × Vel := (-(t • z.2), z.2)
  let L := ContinuousLinearMap.inl ℝ Vel Vel
  have hL (x : Vel) : L x + a = (x - t • z.2, z.2) := by
    change ((x, 0) : Vel × Vel) + a = _
    simp [a, sub_eq_add_neg]
  have he : (fun x => free k d t x z.2) = (fun p => F (p + a)) ∘ L := by
    funext x
    rw [Function.comp_apply, hL]
    rfl
  have hc : ContDiff ℝ j (fun p => F (p + a)) :=
    ((datum_analytic k d).contDiff.comp (contDiff_id.add contDiff_const))
  rw [spatialDerivativeNorm, he, L.iteratedFDeriv_comp_right hc z.1 le_rfl,
    iteratedFDeriv_comp_add_right, hL]

private theorem spatial_derivative_measurable (k : Kernel) (d t : ℝ) (j : ℕ) :
    Measurable (spatialDerivativeNorm (free k d t) j) := by
  let L := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
    (fun _ : Fin j => ContinuousLinearMap.inl ℝ Vel Vel)
  have hc : Continuous (fun z : Vel × Vel => (z.1 - t • z.2, z.2)) := by fun_prop
  have hf := (datum_smooth k d).continuous_iteratedFDeriv (m := j) (by simp)
  rw [funext (spatial_derivative_restrict k d t j)]
  exact (L.continuous.comp (hf.comp hc)).norm.measurable

private theorem spatial_derivative_estimate (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Kernel) (d t : ℝ) (x v : Vel),
      spatialDerivativeNorm (free k d t) j (x, v) ≤
        C * |d| * profile k v * width k v ^ j *
          Real.exp (-(‖width k v • (x + (-(t • v) + v))‖ ^ 2) / 2) := by
  obtain ⟨C, hC, hb⟩ := InitialChain.datum_chain_uniform j
  refine ⟨C, hC, fun k d t x v => ?_⟩
  rw [spatial_derivative_restrict]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [ContinuousLinearMap.norm_inl, Finset.prod_const_one, mul_one]
  refine (hb k d (x - t • v, v)).trans ?_
  have hB := profile_pos k v
  have hD := width_pos k v
  apply mul_le_mul_of_nonneg_left _ (by dsimp; positivity)
  apply Real.exp_le_exp.mpr
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← add_assoc, sub_eq_add_neg]
  linarith only [sq_nonneg ‖x + -(t • v) + v‖]

private theorem spatial_derivative_integral (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ (j ≤ 2 → ∀ (k : Kernel) (d t : ℝ),
      Integrable (spatialDerivativeNorm (free k d t) j) (volume.prod volume) ∧
        (∫ z, spatialDerivativeNorm (free k d t) j z ∂volume.prod volume) ≤
          C * |d| * ∫ v, profile k v * (width k v)⁻¹) := by
  obtain ⟨C, hC, hb⟩ := spatial_derivative_estimate j
  let G := fun x : Vel => Real.exp (-(‖x‖ ^ 2) / 2)
  have hG : (∫ x, G x) = (2 * π) ^ (3 / 2 : ℝ) := spatial_half_gaussian_integral
  have hi : Integrable G := by
    by_contra h
    rw [integral_undef h] at hG
    exact (show 0 < (2 * π) ^ (3 / 2 : ℝ) by positivity).ne hG
  refine ⟨C * (2 * π) ^ (3 / 2 : ℝ), by positivity, fun hj k d t => ?_⟩
  rw [← integral_const_mul]
  have hm := spatial_derivative_measurable k d t j
  refine integrate_slices hm (fun _ => norm_nonneg _)
    ((comparison_w21_weight_integrable k).const_mul _) ?_
  intro v
  have hD := width_pos k v
  have hB := profile_pos k v
  let A := C * |d| * profile k v * width k v ^ j
  let a := -(t • v) + v
  have hu := (((integrable_comp_smul_iff volume G hD.ne').2 hi).comp_add_right a).const_mul A
  have hf : Integrable (fun x => spatialDerivativeNorm (free k d t) j (x, v)) := by
    refine hu.mono' (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [spatialDerivativeNorm, Real.norm_of_nonneg (norm_nonneg _)]
    exact hb k d t x v
  refine ⟨hf, (integral_mono hf hu fun x => hb k d t x v).trans ?_⟩
  rw [integral_const_mul, integral_add_right_eq_self (fun x => G (width k v • x)) a,
    Measure.integral_comp_smul volume G, show Module.finrank ℝ Vel = 3 by simp [Vel],
    smul_eq_mul, abs_of_pos (by positivity : 0 < (width k v ^ 3)⁻¹), hG]
  have he := pow_le_pow_right₀ (width_one_for_comparison k v) hj
  unfold A
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity))
    (by positivity)).trans_eq ?_
  field_simp

private theorem free_spatial_w21_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Kernel) (d t : ℝ),
      (∀ j : ℕ, j ≤ 2 → Integrable (spatialDerivativeNorm (free k d t) j)
        (volume.prod volume)) ∧
      spatialW21 (free k d t) ≤ C * |d| * ∫ v, profile k v * (width k v)⁻¹ := by
  choose C hn hc using spatial_derivative_integral
  refine ⟨∑ j ∈ Finset.range 3, C j, Finset.sum_nonneg fun j _ => hn j, fun k d t => ?_⟩
  refine ⟨fun j hj => (hc j hj k d t).1, ?_⟩
  rw [spatialW21, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj => (hc j (by rw [Finset.mem_range] at hj; omega) k d t).2

/-- The second estimate in §1.3 at the hard spheres of Niesdroy and throughout
the kernel interval. The constant is independent of γ and the amplitude. -/
theorem datum_spatial_w21_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Kernel) (d : ℝ),
      (∀ j : ℕ, j ≤ 2 → Integrable (spatialDerivativeNorm (datum k d) j)
        (volume.prod volume)) ∧
      spatialW21 (datum k d) ≤ C * |d| * ∫ v, profile k v * (width k v)⁻¹ := by
  obtain ⟨C, hC, hb⟩ := free_spatial_w21_bound
  exact ⟨C, hC, fun k d => by simpa only [free_initial_eq] using hb k d 0⟩

/-! ## Smallness and pointwise frequency -/

private theorem free_comparison_small {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ SmallData.threshold ∧ ∀ (k : Kernel) (d t : ℝ), 0 < d → d ≤ δ →
      weightedSpatialSobolev (free k d t) < η ∧ spatialW21 (free k d t) < η := by
  obtain ⟨C, hC, hW⟩ := free_spatial_w21_bound
  let S := π ^ 3 * (2 * π) ^ (3 / 2 : ℝ) * ∫ v, comparisonTail v
  let W := C * (Real.exp 1 + 1) ^ 2 * ∫ v, comparisonTail v
  let A := Real.sqrt S + |W| + 1
  have hA : 0 < A := by unfold A; positivity
  refine ⟨min SmallData.threshold (η / A),
    lt_min (by unfold SmallData.threshold; positivity) (div_pos hη hA),
    min_le_left _ _, fun k d t hd hδ => ?_⟩
  have hs := (le_div_iff₀ hA).mp (hδ.trans (min_le_right _ _))
  constructor
  · have hw := integral_mono (comparison_sobolev_weight_integrable k)
      comparison_tail_integrable (weighted_spatial_tail k)
    have hu : weightedSpatialSobolev (free k d t) ^ 2 ≤ d ^ 2 * S := by
      refine (free_weighted_spatial_sobolev_bound k d t).2.trans ?_
      refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq ?_
      unfold S
      ring
    have hh := Real.sqrt_le_sqrt hu
    rw [Real.sqrt_sq (show 0 ≤ weightedSpatialSobolev _ from Real.sqrt_nonneg _),
      Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd.le] at hh
    have ha : Real.sqrt S < A := by unfold A; linarith only [abs_nonneg W]
    exact hh.trans_lt ((mul_lt_mul_of_pos_left ha hd).trans_le hs)
  · have hw := integral_mono (comparison_w21_weight_integrable k)
      (comparison_tail_integrable.const_mul ((Real.exp 1 + 1) ^ 2)) (spatial_w21_tail k)
    rw [integral_const_mul] at hw
    have hu : spatialW21 (free k d t) ≤ d * W := by
      refine (hW k d t).2.trans ?_
      rw [abs_of_pos hd]
      refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq ?_
      unfold W
      ring
    have ha : W < A := by unfold A; linarith only [Real.sqrt_nonneg S, le_abs_self W]
    exact hu.trans_lt ((mul_lt_mul_of_pos_left ha hd).trans_le hs)

/-- The smallness assumptions compared in §1.3 hold simultaneously below a
positive amplitude threshold independent of γ. The threshold can also be
chosen within the small-data regime of Theorem 1 (`theo:main`). -/
theorem datum_comparison_small {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ SmallData.threshold ∧ ∀ (k : Kernel) (d : ℝ), 0 < d → d ≤ δ →
      weightedSpatialSobolev (datum k d) < η ∧ spatialW21 (datum k d) < η := by
  obtain ⟨δ, hδ, hδ', hs⟩ := free_comparison_small hη
  exact ⟨δ, hδ, hδ', fun k d hd hu => by simpa only [free_initial_eq] using hs k d 0 hd hu⟩

/-- Neither norm in §1.3 controls the collision frequency at a point. Free
translates of a single small datum have arbitrarily large finite frequency
at the origin while both spatial norms stay below the prescribed tolerance. -/
theorem comparison_frequency_unbounded (k : Kernel) {η : ℝ} (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ d ≤ SmallData.threshold ∧ ∀ M : ℝ, ∃ t ∈ Ioo (0 : ℝ) 1,
      Integrable (weightedSpatialDensity (free k d t)) (volume.prod volume) ∧
      (∀ j : ℕ, j ≤ 2 → Integrable (spatialDerivativeNorm (free k d t) j)
        (volume.prod volume)) ∧
      weightedSpatialSobolev (free k d t) < η ∧ spatialW21 (free k d t) < η ∧
      Integrable (fun w => speed k w * free k d t 0 w) ∧ M < frequency k (free k d) t := by
  obtain ⟨d, hd, hu, hs⟩ := free_comparison_small hη
  obtain ⟨_, _, hW⟩ := free_spatial_w21_bound
  refine ⟨d, hd, hu, fun M => ?_⟩
  have ht : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨t, ht, hm⟩ := (ht.and ((free_frequency_atTop k hd).eventually
    (eventually_gt_atTop M))).exists
  obtain ⟨h₁, h₂⟩ := hs k d t hd le_rfl
  exact ⟨t, ht, (free_weighted_spatial_sobolev_bound k d t).1, (hW k d t).1,
    h₁, h₂, free_integrable k hd ht.2, hm⟩

end BoltzmannBlowup
