module

public import BoltzmannSoft.Phase.Helmholtz

/-!
# Integration by parts in integer Sobolev spaces

In the dyadic argument of §2.4 in Theorem 1 (`theo:main`),
`integer_bound` gives the estimate by the L¹ norm times any sup
bound for (1 − (2π)⁻²Δ)ʲF. We use the exact identity
`integer_pairing` from Plancherel and the integration-by-parts
formula for the transform of the Fréchet derivative. The factors
of 2π normalise the formula to the manuscript's H^j weight.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Filter
open scoped FourierTransform ContDiff RealInnerProductSpace

namespace BoltzmannSoft.Helmholtz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {F G : E → ℂ} {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ E)

/-- Linearity for finite sums of absolutely integrable fields. -/
theorem fourier_sum {ι : Type*} (s : Finset ι) {f : ι → E → ℂ}
    (h : ∀ i ∈ s, Integrable (f i)) (ξ : E) :
    𝓕 (fun x => ∑ i ∈ s, f i x) ξ = ∑ i ∈ s, 𝓕 (f i) ξ := by
  simp only [Real.fourier_eq, Finset.smul_sum]
  exact integral_finsetSum s fun i hi => (Real.fourierIntegral_convergent_iff ξ).mpr (h i hi)

/-- The transform of a directional derivative multiplies by 2πi times
the corresponding frequency coordinate. -/
theorem fourier_dir (h : RegularField F) (e ξ : E) :
    𝓕 (dir e F) ξ = 2 * π * Complex.I * (⟪ξ,e⟫ : ℂ) * 𝓕 F ξ := by
  unfold dir
  rw [← Real.fourier_continuousLinearMap_apply h.fderiv, Real.fourier_fderiv h.integrable
    (contDiff_infty_iff_fderiv.mp h.smooth).1 h.fderiv, VectorFourier.fourierSMulRight_apply]
  simp only [neg_apply, innerSL_apply_apply ℝ, neg_smul, neg_mul_neg,
    Complex.real_smul, smul_eq_mul, mul_assoc]

/-- Coordinate squares sum to the squared Euclidean frequency. -/
theorem fourier_laplace (h : RegularField F) (ξ : E) :
    𝓕 (laplace b F) ξ = -(2 * (π : ℂ)) ^ 2 * (‖ξ‖ : ℂ) ^ 2 * 𝓕 F ξ := by
  have hdir (i : Fin m) := h.dir (b.norm_eq_one i)
  have hd (i : Fin m) := ((hdir i).dir (b.norm_eq_one i)).integrable
  unfold laplace
  rw [fourier_sum _ (f := fun i => dir (b i) (dir (b i) F)) (fun i _ => hd i)]
  have hs : ∑ i, (⟪ξ,b i⟫ : ℂ) ^ 2 = (‖ξ‖ : ℂ) ^ 2 := by
    have heq := b.sum_sq_norm_inner_left ξ
    simp only [Real.norm_eq_abs, sq_abs] at heq
    exact_mod_cast heq
  rw [← hs, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fourier_dir (hdir i), fourier_dir h]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Fourier multiplier for the normalised Helmholtz operator. -/
theorem fourier_step (h : RegularField F) (ξ : E) :
    𝓕 (step b F) ξ = ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕 F ξ := by
  have hi : Integrable (laplace b F) := integrable_finsetSum _ fun i _ =>
    ((h.dir (b.norm_eq_one i)).dir (b.norm_eq_one i)).integrable
  have heq : 𝓕 (step b F) ξ = 𝓕 F ξ - (factor : ℂ) * 𝓕 (laplace b F) ξ := by
    have hsub : 𝓕 (step b F) ξ = 𝓕 F ξ - 𝓕 (factor • laplace b F) ξ := by
      simp only [step, Real.fourier_eq, Pi.sub_apply, smul_sub]
      exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).mpr h.integrable)
        ((Real.fourierIntegral_convergent_iff ξ).mpr (hi.smul factor))
    rw [hsub]
    have hc : factor • laplace b F = (factor : ℂ) • laplace b F := by
      ext x
      simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [hc]
    exact congrArg (𝓕 F ξ - ·) (congrFun (VectorFourier.fourierIntegral_const_smul
      fourierChar volume (innerₗ E) (laplace b F) (factor : ℂ)) ξ)
  rw [heq, fourier_laplace b h]
  simp only [factor, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one]
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

/-- Fourier multiplier of the j-th iterate. -/
theorem fourier_power (h : RegularField F) (j : ℕ) (ξ : E) :
    𝓕 (power b j F) ξ = ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ j * 𝓕 F ξ := by
  induction j with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ j ih => rw [power_succ, fourier_step b (h.power b j), ih, pow_succ' _ j, mul_assoc]

/-- Boundedness and integrability imply square integrability. -/
theorem memLp_two {M : ℝ} (hi : Integrable F) (h : ∀ x, ‖F x‖ ≤ M) : MemLp F 2 := by
  refine (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr ?_
  refine (hi.norm.mul_const M).mono' (hi.aestronglyMeasurable.norm.pow 2)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_left (h x) (norm_nonneg _)

/-- Parseval for different functions, with their classical transforms. -/
theorem parseval (hF : Integrable F) (hG : Integrable G) (h₂F : MemLp F 2) (h₂G : MemLp G 2) :
    Integrable (fun ξ => inner ℂ (𝓕 F ξ) (𝓕 G ξ)) ∧
    (∫ ξ, inner ℂ (𝓕 F ξ) (𝓕 G ξ)) = ∫ x, inner ℂ (F x) (G x) := by
  let u := h₂F.toLp F
  let v := h₂G.toLp G
  have h₁ : (fun ξ => inner ℂ ((𝓕 u) ξ) ((𝓕 v) ξ)) =ᵐ[volume]
      fun ξ => inner ℂ (𝓕 F ξ) (𝓕 G ξ) := by
    filter_upwards [slice_fourier_ae hF h₂F,slice_fourier_ae hG h₂G] with ξ hx hy
    exact congrArg₂ (inner ℂ) hx hy
  have h₂ : (fun x => inner ℂ (u x) (v x)) =ᵐ[volume] fun x => inner ℂ (F x) (G x) := by
    filter_upwards [h₂F.coeFn_toLp,h₂G.coeFn_toLp] with x hx hy
    exact congrArg₂ (inner ℂ) hx hy
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) (𝓕 u) (𝓕 v)).congr h₁, ?_⟩
  have hp := Lp.inner_fourier_eq u v
  rw [L2.inner_def, L2.inner_def] at hp
  exact (integral_congr_ae h₁.symm).trans (hp.trans (integral_congr_ae h₂))

/-- Integration by parts identifies the full inhomogeneous norm with
the pairing of the field and the j-th differential iterate. -/
theorem integer_pairing (h : RegularField F) (j : ℕ) (h₂ : MemLp F 2)
    (h₂j : MemLp (power b j F) 2) :
    Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ j * ‖𝓕 F ξ‖ ^ 2) ∧
    ((∫ ξ, (1 + ‖ξ‖ ^ 2) ^ j * ‖𝓕 F ξ‖ ^ 2 : ℝ) : ℂ) =
      ∫ x, inner ℂ (F x) (power b j F x) := by
  have heq : (fun ξ => inner ℂ (𝓕 F ξ) (𝓕 (power b j F) ξ)) =
      fun ξ => (((1 + ‖ξ‖ ^ 2) ^ j * ‖𝓕 F ξ‖ ^ 2 : ℝ) : ℂ) := by
    funext ξ
    rw [fourier_power b h, ← smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp
  obtain ⟨hi,hp⟩ := parseval h.integrable (h.power b j).integrable h₂ h₂j
  rw [heq] at hi hp
  refine ⟨?_, ?_⟩
  · refine hi.norm.congr (ae_of_all _ fun ξ => ?_)
    dsimp only
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  · rw [← hp, integral_complex_ofReal]

/-- The integer Sobolev estimate by the L¹ norm and any sup bound on
the j-th power of the normalised differential operator. -/
theorem integer_bound (h : RegularField F) (j : ℕ) (h₂ : MemLp F 2)
    {M : ℝ} (hM : ∀ x, ‖power b j F x‖ ≤ M) :
    Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ j * ‖𝓕 F ξ‖ ^ 2) ∧
    (∫ ξ, (1 + ‖ξ‖ ^ 2) ^ j * ‖𝓕 F ξ‖ ^ 2) ≤ (∫ x, ‖F x‖) * M := by
  obtain ⟨hi,hp⟩ := integer_pairing b h j h₂ (memLp_two (h.power b j).integrable hM)
  refine ⟨hi, ?_⟩
  have hnn : 0 ≤ ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ j * ‖𝓕 F ξ‖ ^ 2 :=
    integral_nonneg fun ξ => by positivity
  rw [← Real.norm_of_nonneg hnn, ← Complex.norm_real, hp, ← integral_mul_const]
  exact norm_integral_le_of_norm_le (h.integrable.norm.mul_const M) (ae_of_all _ fun x =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)))

end BoltzmannSoft.Helmholtz
