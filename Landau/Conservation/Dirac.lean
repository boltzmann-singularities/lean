module

public import Landau.Conservation.Distribution
public import Mathlib.Analysis.Distribution.Distribution

/-!
# Coulomb divergence identities as equalities of distributions

Section 1.1, immediately following (1.1) (`eq:Landau`). We identify both
distributional divergences in Mathlib's distribution space, on every
open subset of three-space. Local integrability of the functions
defining these distributions is proved separately.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric TopologicalSpace LineDeriv
open scoped ContDiff Distributions

namespace Landau.Conservation

/-- Each Coulomb matrix entry is locally integrable. -/
theorem locallyIntegrable_K (i j : Fin 3) : LocallyIntegrable (fun u => K u i j) := by
  intro x
  refine ⟨ball 0 (‖x‖ + 1), isOpen_ball.mem_nhds (by simp), ?_⟩
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) (by norm_num [Vel])
    (by norm_num [Vel]) (.of_forall fun u => ?_) (measurable_K i j).aestronglyMeasurable
  rw [one_mul, Real.rpow_neg (norm_nonneg _), Real.rpow_one]
  exact abs_K_le_inv u i j

/-- The singular drift is locally integrable as well. -/
theorem locallyIntegrable_coulombDrift (i : Fin 3) : LocallyIntegrable (coulombDrift i) := by
  have hm : Measurable (coulombDrift i) := by unfold coulombDrift; fun_prop
  intro x
  refine ⟨ball 0 (‖x‖ + 1), isOpen_ball.mem_nhds (by simp), ?_⟩
  refine integrableOn_ball_of_norm_le_rpow (C := 2) (α := 2) (by norm_num [Vel])
    (by norm_num [Vel]) (.of_forall fun u => ?_) hm.aestronglyMeasurable
  rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two]
  simpa only [Real.norm_eq_abs, coulombDrift, drift, radius_zero] using abs_drift_le 0 i u

/-- Continuous compactly supported functions have the decay required
by the integration by parts argument. -/
theorem Decays.of_compact {f : Vel → ℝ} (hc : Continuous f) (hf : HasCompactSupport f) :
    Decays f := by
  have hs : HasCompactSupport (fun v => f v * (Phi v)⁻¹) := hf.mul_right
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous
    (hc.mul (continuous_Phi.inv₀ (fun v => (Phi_pos v).ne')))
  refine ⟨hc, C, (norm_nonneg _).trans (hC 0), fun v => ?_⟩
  have he := hC v
  rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (Phi_pos v), ← div_eq_mul_inv] at he
  exact (div_le_iff₀ (Phi_pos v)).mp he

variable {Ω : Opens Vel}

/-- Every smooth test function on Ω gives a field to which the
distributional integration by parts applies. -/
theorem field_testFunction (φ : 𝓓(Ω, ℝ)) : Field φ (first φ) := by
  have h : ContDiff ℝ ∞ φ := φ.contDiff
  refine ⟨.of_compact h.continuous φ.hasCompactSupport, ?_, hasPartial_first h⟩
  intro i
  exact .of_compact ((h.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const)
    (φ.hasCompactSupport.fderiv_apply ℝ (basisVec i))

private theorem evaluate_derivative {f : Vel → ℝ} (hf : LocallyIntegrable f)
    (φ : 𝓓(Ω, ℝ)) (i : Fin 3) :
    (∂_{basisVec i} (Distribution.ofFun Ω f volume ⊤)) φ =
      -(∫ v, f v * first φ i v) := by
  have h : ContDiff ℝ ∞ φ := φ.contDiff
  rw [Distribution.lineDerivOp_apply_apply, map_neg,
    Distribution.ofFun_apply (hf.locallyIntegrableOn Ω)]
  congr 1
  refine integral_congr_ae (.of_forall fun v => ?_)
  dsimp only
  rw [TestFunction.lineDerivOp_eq_lineDerivCLM (𝕜 := ℝ),
    TestFunction.lineDerivCLM_apply_of_le (𝕜 := ℝ) le_top,
    ((h.differentiable (by simp)) v).lineDeriv_eq_fderiv, smul_eq_mul, mul_comm]
  rfl

/-- In the space of distributions, ∇·K is the function −2u/|u|³. -/
theorem distributional_div_K (Ω : Opens Vel) (j : Fin 3) :
    (∑ i, ∂_{basisVec i} (Distribution.ofFun Ω (fun u => K u i j) volume ⊤)) =
      Distribution.ofFun Ω (coulombDrift j) volume ⊤ := by
  ext φ
  have he := (field_testFunction φ).div_K 0 j
  simp only [sub_zero] at he
  rw [sum_apply, Distribution.ofFun_apply
    ((locallyIntegrable_coulombDrift j).locallyIntegrableOn Ω)]
  simp only [evaluate_derivative (locallyIntegrable_K _ _), Finset.sum_neg_distrib, he, neg_neg]
  exact integral_congr_ae (.of_forall fun v => mul_comm _ _)

/-- The divergence of the Coulomb drift is −8π times the Dirac mass. -/
theorem distributional_div_drift (Ω : Opens Vel) :
    (∑ i, ∂_{basisVec i} (Distribution.ofFun Ω (coulombDrift i) volume ⊤)) =
      (-8 * Real.pi) • (Distribution.delta 0 : 𝓓'(Ω, ℝ)) := by
  ext φ
  have he := (field_testFunction φ).div_drift 0
  simp only [sub_zero] at he
  rw [sum_apply, smul_apply, Distribution.delta_apply, smul_eq_mul]
  simp only [evaluate_derivative (locallyIntegrable_coulombDrift _), Finset.sum_neg_distrib,
    he, neg_mul]

/-- The second distributional divergence of the original K is −8πδ₀. -/
theorem distributional_div_div_K (Ω : Opens Vel) :
    (∑ j, ∂_{basisVec j}
      (∑ i, ∂_{basisVec i} (Distribution.ofFun Ω (fun u => K u i j) volume ⊤))) =
      (-8 * Real.pi) • (Distribution.delta 0 : 𝓓'(Ω, ℝ)) := by
  simp only [distributional_div_K, distributional_div_drift]

end Landau.Conservation
