module

public import BoltzmannBlowup.Torus.Fourier.Sobolev
public import BoltzmannBlowup.Torus.Fourier.SignedClass
public import BoltzmannBlowup.Phase.Plancherel

/-!
# Velocity Fourier inversion (§4.4, `eq:four`): `|f_k(t,v)| ≲ d d_k`

For a continuous slab solution with the `L¹` estimate of (4.3), the spatial
Fourier coefficient `f_k(t,v)` is a continuous integrable function of `v`
whose velocity Fourier transform is `φ_k(t, 2π·)`; Fourier inversion gives
`|f_k(t,v)| ≤ ∫ |φ_k(t, 2πξ)| dξ = (2π)^{-3} ‖φ_k(t)‖₁ ≤ M d d_k` for every
`v` (`xCoeff_bound_of_fourierBounds`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Torus

/-- The unit cell has finite Lebesgue measure. -/
instance fourier_cell_finite : IsFiniteMeasure (volume.restrict cell) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono fourier_cell_subset) measure_closedBall_lt_top⟩

/-- The spatial coefficient of a continuous phase function is continuous in velocity. -/
theorem xCoeff_continuous {f : Vel → Vel → ℝ} (hf : Continuous (fun p : Vel × Vel => f p.1 p.2))
    (k : Lattice) : Continuous (fun v => xCoeff f k v) := by
  refine continuous_iff_continuousAt.mpr fun v₀ => ?_
  have hK : IsCompact (Metric.closedBall (0 : Vel) 2 ×ˢ Metric.closedBall v₀ 1) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨Cb, hCb⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have hxm : Measurable (fun p : Vel × Vel => xInt f k p.1 p.2) := by
    unfold xInt
    refine Measurable.mul ?_ (Complex.measurable_ofReal.comp (hf.measurable.comp measurable_swap))
    exact Complex.measurable_exp.comp (by fun_prop)
  refine continuousAt_of_dominated (F := fun v x => xInt f k v x) (bound := fun _ => Cb)
    (Eventually.of_forall fun v => (hxm.comp (measurable_const.prodMk measurable_id)
      ).aestronglyMeasurable) ?_ (integrable_const _) (Eventually.of_forall fun x => ?_)
  · filter_upwards [Metric.closedBall_mem_nhds v₀ one_pos] with v hv
    refine ae_restrict_of_forall_mem fourier_cell_measurable fun x hx => ?_
    have h := hCb (x, v) ⟨fourier_cell_subset hx, hv⟩
    unfold xInt
    rw [norm_mul, norm_cexp_neg_mul_I, one_mul, Complex.norm_real]
    exact h
  · unfold xInt
    refine ContinuousAt.mul continuousAt_const ?_
    exact (Complex.continuous_ofReal.comp
      (hf.comp (Continuous.prodMk continuous_const continuous_id))).continuousAt

/-- The velocity Fourier transform of `f_k(·)` is `φ_k(2π·)`. -/
theorem fourier_xCoeff (f : Vel → Vel → ℝ) (k : Lattice) (ξ : Vel) :
    𝓕 (fun v => xCoeff f k v) ξ = phi f k ((2 * Real.pi) • ξ) := by
  rw [Real.fourier_eq']
  unfold phi
  congr 1
  funext v
  rw [smul_eq_mul, real_inner_smul_left, real_inner_comm]
  push_cast
  ring_nf

/-- `‖𝓕⁻ g v‖ ≤ ∫ ‖g‖`, in `ℝ≥0∞`. -/
private theorem enorm_fourierInv_le (g : Vel → ℂ) (v : Vel) : ‖𝓕⁻ g v‖ₑ ≤ ∫⁻ ξ, ‖g ξ‖ₑ := by
  rw [Real.fourierInv_eq]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  congr 1
  funext ξ
  rw [Circle.smul_def, smul_eq_mul, eNorm_mul, Circle.eNorm_coe, one_mul]

/-- Velocity Fourier inversion (§4.4): `|f_k(t,v)| ≤ M d d_k` for a continuous
slab solution with the `L¹` estimate of (4.3), for all `t ∈ [0,2]`, `k`, `v`. -/
theorem xCoeff_bound_of_fourierBounds {d M : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) (hM : 0 ≤ M)
    (hF : FourierBounds M (scale d⁻¹ (slabSol d)))
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => slabSol d p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ)) :
    ∀ t ∈ Icc (0 : ℝ) 2, ∀ k v, ‖xCoeff (slabSol d t) k v‖ ≤ M * d * dk k := by
  intro t ht k v
  obtain ⟨Ψ, hΨ, hdom⟩ := hF
  obtain ⟨hb, -, -, -, hbd⟩ := slabSol_spec hd hds
  set f := slabSol d t
  have hfc : Continuous (fun p : Vel × Vel => f p.1 p.2) :=
    hc.comp_continuous (f := fun p : Vel × Vel => (t, p.1, p.2)) (by fun_prop)
      (fun p => ⟨ht, mem_univ _⟩)
  have hsl : SliceBound (2 * d) t f :=
    ⟨hfc.measurable, fun x v => by
      rw [abs_of_nonneg (hbd t ht x v).1]; exact (hbd t ht x v).2.1⟩
  set u : Vel → ℂ := fun v => xCoeff f k v
  have hu_cont : Continuous u := xCoeff_continuous hfc k
  have hu_int : Integrable u := by
    refine Integrable.mono' ((W_cell_integrable t).2.const_mul (2 * d))
      (xCoeff_measurable hfc.measurable k).aestronglyMeasurable
      (Eventually.of_forall fun v => hsl.xCoeff_norm_le k v)
  -- domination of the coefficients of `f`
  have hdomf : ∀ η, ‖phi f k η‖ₑ ≤ ENNReal.ofReal d * Ψ k (η - τ t • Kf k) := by
    intro η
    have h := hdom k t ht (η - τ t • Kf k)
    rw [sub_add_cancel] at h
    change ‖phi (fun x v => d⁻¹ * f x v) k η‖ₑ ≤ _ at h
    rw [phi_const_mul, eNorm_mul, ← ofReal_norm (((d⁻¹ : ℝ) : ℂ)), Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hd.le)] at h
    have hfe : phi f k η = ((d : ℝ) : ℂ) * (((d⁻¹ : ℝ) : ℂ) * phi f k η) := by
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hd.ne', Complex.ofReal_one, one_mul]
    rw [hfe, eNorm_mul, eNorm_mul, ← ofReal_norm ((d : ℝ) : ℂ), Complex.norm_real,
      Real.norm_of_nonneg hd.le, ← ofReal_norm (((d⁻¹ : ℝ) : ℂ)), Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
    exact mul_le_mul' le_rfl h
  have hΨm := hΨ.measurable k
  have hlint : ∫⁻ ξ, ‖𝓕 u ξ‖ₑ ≤ ENNReal.ofReal d * (ENNReal.ofReal (((2 * Real.pi) ^ 3)⁻¹) *
      ENNReal.ofReal (M * dk k)) := by
    calc ∫⁻ ξ, ‖𝓕 u ξ‖ₑ ≤ ∫⁻ ξ, ENNReal.ofReal d * Ψ k ((2 * Real.pi) • ξ - τ t • Kf k) := by
          refine lintegral_mono fun ξ => ?_
          rw [show 𝓕 u ξ = phi f k ((2 * Real.pi) • ξ) from fourier_xCoeff f k ξ]
          exact hdomf _
      _ = ENNReal.ofReal d * (ENNReal.ofReal (((2 * Real.pi) ^ 3)⁻¹) * ∫⁻ ζ, Ψ k ζ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_comp_two_pi_sub hΨm]
      _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl (hΨ.l1 k))
  have hFu_int : Integrable (𝓕 u) :=
    ⟨(slice_fourier_continuous hu_int).aestronglyMeasurable,
      lt_of_le_of_lt hlint (by
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))⟩
  have hinv := hu_cont.fourierInv_fourier_eq hu_int hFu_int
  have h1 : ‖u v‖ₑ ≤ ENNReal.ofReal (M * d * dk k) := by
    rw [← hinv]
    refine (enorm_fourierInv_le _ v).trans (hlint.trans ?_)
    have hπ : ((2 * Real.pi) ^ 3)⁻¹ ≤ 1 := by
      refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
      nlinarith [Real.two_le_pi]
    have hdk := dk_pos k
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hd.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ M * dk k := by positivity
    calc d * (((2 * Real.pi) ^ 3)⁻¹ * (M * dk k)) ≤ d * (1 * (M * dk k)) := by gcongr
      _ = M * d * dk k := by ring
  rw [← ofReal_norm] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by have := dk_pos k; positivity)).mp h1

end BoltzmannBlowup.Torus
