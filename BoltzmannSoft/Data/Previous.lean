module

public import BoltzmannSoft.Data.PhysicalSlice
public import BoltzmannSoft.Data.Exclusion
public import BoltzmannSoft.Data.IntegralTest
public import BoltzmannSoft.Mild.Measurable

/-!
# Comparison with earlier regularity conditions

For the datum `eq:datum` (1.2) and solution of `eq:be` (1.1), §1.3,
`datum_weighted_essentially_unbounded` proves the polynomial exclusions
in the essential supremum norm, and `GasBall.critical_velocity_bound`
controls the endpoint weight. The spatial Fourier calculation in
`csz_mixed_bound` gives the displayed estimate for the smallness norm of
Chen, Shen and Zhang. Its quantitative consequence `csz_mixed_small`
holds for the entire soft range. The change to impact directions is
proved separately in the collision modules.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real
open scoped ENNReal FourierTransform RealInnerProductSpace

namespace BoltzmannSoft

/-- The weighted data on the line x = −v rule out even an essential
bound. Continuity extends each strict violation to a set of positive measure. -/
theorem datum_weighted_essentially_unbounded (k : Kernel) {d μ ν : ℝ}
    (hd : 0 < d) (hp : degree k < μ + ν) :
    eLpNorm (fun z : Vel × Vel => bracket z.1 ^ μ * bracket z.2 ^ ν * datum k d z.1 z.2)
      ∞ (volume.prod volume) = ∞ := by
  let F := fun z : Vel × Vel => bracket z.1 ^ μ * bracket z.2 ^ ν * datum k d z.1 z.2
  have hc : Continuous F :=
    (((bracket_contDiff.continuous.comp continuous_fst).rpow_const
      (fun z => Or.inl (bracket_pos z.1).ne')).mul
      ((bracket_contDiff.continuous.comp continuous_snd).rpow_const
       (fun z => Or.inl (bracket_pos z.2).ne'))).mul (datum_smooth k d).continuous
  let m : Measure (Vel × Vel) := volume.prod volume
  rw [eLpNorm_exponent_top hc.measurable.aestronglyMeasurable]
  by_contra h
  let C := (eLpNormEssSup F m).toReal
  obtain ⟨v,hv⟩ := ((datum_weighted_tendsto k hd hp).eventually (eventually_gt_atTop C)).exists
  have h₀ : 0 < m {z | C < F z} :=
    (isOpen_lt continuous_const hc).measure_pos m ⟨(-v,v),hv⟩
  have h₁ : ∀ᵐ z ∂m, ¬ C < F z := by
    filter_upwards [ae_le_eLpNormEssSup (μ := m) (f := F)] with z hz
    have hb := ENNReal.toReal_mono h hz
    rw [toReal_eNorm,Real.norm_eq_abs] at hb
    exact not_lt.mpr ((le_abs_self _).trans hb)
  exact h₀.ne' (by simpa only [not_not] using ae_iff.mp h₁)

/-- Any increase of the velocity power p violates the weighted supremum
condition for the positive datum. -/
theorem datum_supercritical_velocity (k : Kernel) {d η : ℝ} (hd : 0 < d) (hη : 0 < η) :
    eLpNorm (fun z : Vel × Vel => bracket z.2 ^ (degree k + η) * datum k d z.1 z.2)
      ∞ (volume.prod volume) = ∞ := by
  simpa only [Real.rpow_zero,one_mul] using
    datum_weighted_essentially_unbounded k hd (μ := 0) (ν := degree k + η) (by linarith)

/-- The positive iteration keeps the critical weighted supremum at most
the radius of the ball, including at time one. -/
theorem GasBall.critical_velocity_bound {k : Kernel} {R : ℝ} {f : Gas}
    (hf : GasBall k R f) (t : ℝ) :
    eLpNorm (fun z : Vel × Vel => bracket z.2 ^ degree k * f t z.1 z.2)
      ∞ (volume.prod volume) ≤ ENNReal.ofReal R := by
  have hm : Measurable (fun z : Vel × Vel => bracket z.2 ^ degree k * f t z.1 z.2) :=
    ((bracket_contDiff.continuous.measurable.comp measurable_snd).pow_const _).mul
      (hf.1.comp (show Measurable (fun z : Vel × Vel => (t,z)) by fun_prop))
  have h (z : Vel × Vel) : ‖bracket z.2 ^ degree k * f t z.1 z.2‖ ≤ R := by
    have hb := Real.rpow_pos_of_pos (bracket_pos z.2) (degree k)
    have hl := Real.one_le_rpow (one_le_profile_log z.2) (by norm_num : (0:ℝ) ≤ 9/10)
    have he : Real.exp (-‖focusY t z.1 z.2‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    have hp : bracket z.2 ^ degree k * profile k z.2 ≤ 1 := by
      unfold profile
      rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
      exact le_mul_of_one_le_right hb.le hl
    rw [norm_mul,Real.norm_of_nonneg hb.le,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hf.abs_le t z.1 z.2) hb.le).trans ?_
    rw [envelope,mul_left_comm,← mul_assoc (bracket z.2 ^ degree k)]
    exact mul_le_of_le_one_right hf.radius_nonneg
      ((mul_le_of_le_one_right (mul_nonneg hb.le (profile_pos ..).le) he).trans hp)
  simpa using eLpNorm_le_of_ae_bound (p := ∞) (μ := volume.prod volume)
    hm.aestronglyMeasurable (Eventually.of_forall h)

/-- The velocity weight in the spatial H^(3/2) estimate of §1.3. -/
def cszDatum (k : Kernel) (d : ℝ) (z : Vel × Vel) : ℝ :=
  bracket z.2 ^ (3/2 + k.γ) * datum k d z.1 z.2

/-- Squaring the velocity weight leaves a critical cubic denominator
and the integrable logarithmic exponent 2q. -/
theorem csz_weight_eq (k : Kernel) (v : Vel) :
    bracket v ^ (3 + 2*k.γ) * profile k v ^ 2 =
      (bracket v ^ 3 * Real.log (Real.exp 1 + bracket v) ^ (9/5 : ℝ))⁻¹ := by
  have hV := bracket_pos v
  have hL := profile_log_pos v
  unfold profile
  rw [one_div,mul_inv,mul_pow,inv_pow,inv_pow,
    ← Real.rpow_mul_natCast hV.le, ← Real.rpow_mul_natCast hL.le,
    ← Real.rpow_neg hV.le, ← mul_assoc, ← Real.rpow_add hV,
    show 3 + 2*k.γ + -(degree k * ((2 : ℕ) : ℝ)) = -3 by unfold degree; push_cast; ring,
    show (9/10) * ((2 : ℕ) : ℝ) = 9/5 by norm_num,
    Real.rpow_neg hV.le,Real.rpow_ofNat,mul_inv]

/-- The velocity integral in the comparison with Chen, Shen and Zhang is finite. -/
theorem csz_weight_integrable (k : Kernel) :
    Integrable (fun v : Vel => bracket v ^ (3 + 2*k.γ) * profile k v ^ 2) := by
  simp only [csz_weight_eq]
  exact integrable_critical_log (by norm_num)

/-- The multiplier depending on v commutes with the spatial Fourier transform. -/
theorem csz_spatial_energy (k : Kernel) (d : ℝ) (v ξ : Vel) :
    spatialEnergy (3/2) (cszDatum k d) (ξ,v) =
      bracket v ^ (3 + 2*k.γ) * spatialEnergy (3/2) (fun z => datum k d z.1 z.2) (ξ,v) := by
  let B := bracket v ^ (3/2 + k.γ)
  have he : (fun x : Vel => (cszDatum k d (x,v) : ℂ)) =
      (B : ℂ) • (fun x : Vel => (datum k d x v : ℂ)) := by
    ext x
    simp [cszDatum,B]
  have hs : 𝓕 ((B : ℂ) • (fun x : Vel => (datum k d x v : ℂ))) =
      (B : ℂ) • 𝓕 (fun x : Vel => (datum k d x v : ℂ)) :=
    VectorFourier.fourierIntegral_const_smul fourierChar volume (innerₗ Vel) _ _
  have hb : B ^ 2 = bracket v ^ (3 + 2*k.γ) := by
    unfold B
    rw [← Real.rpow_mul_natCast (bracket_pos v).le]
    congr 1
    push_cast
    ring
  simp only [spatialEnergy,spatialTransform,he,hs,Pi.smul_apply,norm_smul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,hb]
  ring

/-- The displayed weighted mixed-norm estimate in §1.3 with an explicit
constant independent of the kernel and the amplitude. -/
theorem csz_mixed_bound (k : Kernel) (d : ℝ) :
    Integrable (spatialEnergy (3/2) (cszDatum k d)) (volume.prod volume) ∧
    mixedNorm (3/2) (cszDatum k d) ^ 2 ≤
      d ^ 2 * π ^ 3 * (2 * π) ^ (3 / 2 : ℝ) *
      ∫ v : Vel, bracket v ^ (3 + 2*k.γ) * profile k v ^ 2 := by
  let G := spatialEnergy (3/2) (cszDatum k d)
  let A := d ^ 2 * π ^ 3 * (2 * π) ^ (3 / 2 : ℝ)
  have gm : Measurable (cszDatum k d) :=
    ((bracket_contDiff.continuous.measurable.comp measurable_snd).pow_const _).mul
      (datum_smooth k d).continuous.measurable
  have hm : Measurable G := by
    have h := spatialTransform_measurable gm.complex_ofReal
    unfold G spatialEnergy
    fun_prop
  have hs (v : Vel) : Integrable (fun ξ => G (ξ,v)) ∧
      (∫ ξ, G (ξ,v)) ≤ A * (bracket v ^ (3 + 2*k.γ) * profile k v ^ 2) := by
    obtain ⟨hi,h⟩ := datum_spatial_slice_bound_of_order k d v
      (by norm_num : (0:ℝ) ≤ 3/2) (by norm_num)
    unfold G
    simp_rw [csz_spatial_energy]
    refine ⟨hi.const_mul _,?_⟩
    rw [integral_const_mul]
    rw [show (2:ℝ) * (3/2) - 3 = 0 by norm_num, Real.rpow_zero, mul_one] at h
    exact (mul_le_mul_of_nonneg_left h
      (Real.rpow_nonneg (bracket_pos v).le (3 + 2*k.γ))).trans_eq (by unfold A; ring)
  have hg : Integrable (fun v => ∫ ξ, G (ξ,v)) := by
    refine ((csz_weight_integrable k).const_mul A).mono'
      (hm.stronglyMeasurable.integral_prod_left' (μ := volume)).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => spatialEnergy_nonneg ..)]
    exact (hs v).2
  have hi : Integrable G (volume.prod volume) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall (fun v => (hs v).1),?_⟩
    simpa only [G,Real.norm_of_nonneg (spatialEnergy_nonneg ..)] using hg
  refine ⟨hi,?_⟩
  rw [mixedNorm_sq,integral_prod_symm _ hi,← integral_const_mul]
  exact integral_mono hg ((csz_weight_integrable k).const_mul A) fun v => (hs v).2

/-- The size required in §1.3 can be made arbitrarily small, uniformly
in the soft exponent. This is an estimate on the initial data only. -/
theorem csz_mixed_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k : Kernel, ∀ d : ℝ, |d| ≤ ε →
      mixedNorm (3/2) (cszDatum k d) < δ := by
  let A := π ^ 3 * (2 * π) ^ (3 / 2 : ℝ) *
    ∫ v : Vel, (bracket v ^ 3 * Real.log (Real.exp 1 + bracket v) ^ (9/5 : ℝ))⁻¹
  have ht : Tendsto (fun d : ℝ => d^2 * A) (nhds 0) (nhds 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] using
      (show Continuous (fun d : ℝ => d^2 * A) by fun_prop).tendsto 0
  obtain ⟨ε,hε,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (ht.eventually (gt_mem_nhds (sq_pos_of_pos hδ)))
  refine ⟨ε,hε,fun k d hd => ?_⟩
  have h₁ : d ^ 2 * A < δ ^ 2 := he (show d ∈ Metric.closedBall (0:ℝ) ε by
    rwa [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs])
  have h := (csz_mixed_bound k d).2
  simp only [csz_weight_eq] at h
  exact lt_of_pow_lt_pow_left₀ 2 hδ.le (h.trans_lt (by unfold A at h₁; convert h₁ using 1; ring))

end BoltzmannSoft
