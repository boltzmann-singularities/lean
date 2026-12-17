module

public import Landau.Threshold.Schwartz
public import Landau.Threshold.Plancherel

/-!
# The focusing datum belongs to the endpoint class

The spatial transform is measurable in frequency and velocity. Apply the
Laplacian form of Plancherel on each Schwartz section, then use the joint
L² majorant for P D². This verifies the Fourier-space hypothesis at σ = 2
in exactly the same convention used in the exponent threshold.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real FourierTransform Laplacian
open scoped SchwartzMap
namespace Landau.Threshold

variable {ε : ℝ}

/-- Joint measurability of the spatial Fourier transform of continuous data. -/
theorem measurable_spatial_transform {F : Phase → ℝ} (hf : Continuous F) :
    Measurable (fun p : Phase => 𝓕 (spatial F p.2) p.1) := by
  simp_rw [Real.fourier_eq']
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Continuous.stronglyMeasurable
  unfold Function.uncurry spatial
  fun_prop

/-- Joint measurability of the density for the focusing datum at every order. -/
theorem measurable_input_density (σ ε : ℝ) :
    Measurable (sobolevDensity σ (input ε)) := by
  have hc : Continuous (input ε) := (datum_analytic ε).continuous
  exact ((measurable_fst.norm.pow_const σ).mul
    (measurable_spatial_transform hc).norm).pow_const (2 : ℕ)

/-- The common second-derivative majorant at the initial time. -/
def endpointMajorant (q : Phase) : ℝ := (P (q.1 + q.2) q.2 * D (bracket q.2) ^ 2) ^ 2

/-- Its joint integrability is the borderline logarithmic test in dimension three. -/
theorem endpointMajorant_integrable : Integrable endpointMajorant := by
  simpa only [one_smul] using! integrable_sq_PD2 1

/-- The section Laplacians are bounded by a single joint integrable function
after squaring. -/
theorem laplacian_input_sq_le (hε : 0 < ε) :
    ∃ M : ℝ, ∀ x v : Vel, ‖Δ (inputSchwartz hε v) x‖ ^ 2 ≤ M * endpointMajorant (x, v) := by
  obtain ⟨C, _, h⟩ := spatial_input_bound 2
  refine ⟨(3 * (ε * C)) ^ 2, ?_⟩
  intro x v
  have hl := (laplacian_norm_le (inputSchwartz hε v) x).trans
    (mul_le_mul_of_nonneg_left (h hε v x) (by norm_num))
  refine (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans_eq ?_
  unfold endpointMajorant
  ring

/-- Plancherel at order two, applied to almost every velocity and then
integrated over all velocities. -/
theorem input_endpoint (hε : 0 < ε) : Integrable (sobolevDensity 2 (input ε)) := by
  have hm := measurable_input_density 2 ε
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨ae_of_all _
    (fun v => (endpoint_section (inputSchwartz hε v)).1), ?_⟩
  obtain ⟨M, hM⟩ := laplacian_input_sq_le hε
  have hi := (endpointMajorant_integrable.const_mul M).integral_prod_right
  have hmeas := hm.stronglyMeasurable.norm.integral_prod_left' (μ := (volume : Measure Vel))
  refine (hi.const_mul ((2 * π) ^ 4)⁻¹).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [(endpointMajorant_integrable.const_mul M).prod_left_ae] with v hv
  let f := inputSchwartz hε v
  have he : (fun ξ => ‖sobolevDensity 2 (input ε) (ξ, v)‖) = homSquare 2 f :=
    funext fun _ => Real.norm_of_nonneg (sq_nonneg _)
  have hn : 0 ≤ ∫ ξ, homSquare 2 f ξ := integral_nonneg (fun _ => sq_nonneg _)
  rw [he, Real.norm_of_nonneg hn, (endpoint_section f).2]
  have hd := ((Δ f).memLp 2).norm.integrable_sq
  exact mul_le_mul_of_nonneg_left (integral_mono hd hv (fun x => hM x v)) (by positivity)

end Landau.Threshold
