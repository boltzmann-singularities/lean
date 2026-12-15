module

public import BoltzmannBlowup.Fluid.Rough.Algebra
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Weak derivatives under the profile scaling

We verify the integration by parts identities for the spatial errors
in `eq:match` and for the quotient in `th:main` (iv). This also checks
the factor r² in the gradient rescaling for a rough target.

Remark 2 after Theorem 1. Main declarations
`weak_classical`, `Weak.dilate`, `error_value`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Rough

variable {A B : Data} {r : ℝ}

/-- Every continuously differentiable field satisfies the weak derivative
identity, without any global growth assumption. -/
theorem weak_classical {v : Vel → Vel} (hv : ContDiff ℝ 1 v) : Weak (classical v) := by
  intro i φ hs hc
  have h₀ : Integrable (fun x => φ x • v x) :=
    (hs.continuous.smul hv.continuous).integrable_of_hasCompactSupport hc.smul_right
  have h₁ : Integrable (fun x => φ x • fderiv ℝ v x (axis i)) :=
    (hs.continuous.smul ((hv.continuous_fderiv (by simp)).clm_apply continuous_const))
      |>.integrable_of_hasCompactSupport hc.smul_right
  have h₂ : Integrable (fun x => fderiv ℝ φ x (axis i) • v x) :=
    (((hs.continuous_fderiv (by simp)).clm_apply continuous_const).smul hv.continuous)
      |>.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ (axis i)).smul_right
  exact ⟨h₁, h₂, integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (f := φ) (g := v)
    (v := axis i) h₂ h₁ h₀ (fun x _ => hs.differentiable (by simp) x)
    (fun x _ => hv.differentiable (by simp) x)⟩

/-- Differences of pairs preserve the weak derivative identities. -/
theorem Weak.sub (ha : Weak A) (hb : Weak B) : Weak (A - B) := by
  intro i φ hs hc
  obtain ⟨ha₁, ha₂, ha₃⟩ := ha i φ hs hc
  obtain ⟨hb₁, hb₂, hb₃⟩ := hb i φ hs hc
  simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, smul_sub]
  refine ⟨ha₁.sub hb₁, ha₂.sub hb₂, ?_⟩
  rw [integral_sub ha₁ hb₁, integral_sub ha₂ hb₂, ha₃, hb₃, neg_sub']

private theorem integrable_scale {g : Vel → Vel} (hg : Integrable g) (hr : 0 < r) :
    Integrable (fun x => r^2 • g (r • x)) := by
  have hi := hg.smul_measure (c := ENNReal.ofReal ((r^3)⁻¹)) ENNReal.ofReal_ne_top
  exact (((measurePreserving_dilate hr).integrable_comp hi.aestronglyMeasurable).mpr hi).smul (r^2)

private theorem deriv_test {φ : Vel → ℝ} (hs : ContDiff ℝ ∞ φ) (hr : 0 < r)
    (i : Idx) (x : Vel) :
    fderiv ℝ (fun y : Vel => φ (r⁻¹ • y)) (r • x) (axis i) =
      r⁻¹ * fderiv ℝ φ x (axis i) := by
  have hd := (hs.differentiable (by simp) (r⁻¹ • r • x)).hasFDerivAt.comp (r • x)
    ((hasFDerivAt_id (𝕜 := ℝ) (r • x)).const_smul r⁻¹)
  change fderiv ℝ (φ ∘ (fun y : Vel => r⁻¹ • y)) (r • x) (axis i) = _
  rw [hd.fderiv]
  simp [inv_smul_smul₀ hr.ne']

/-- A dilation of a weakly differentiable field carries the rescaled
column representatives as its genuine weak derivatives. -/
theorem Weak.dilate (ha : Weak A) (hr : 0 < r) : Weak (scale r A) := by
  intro i φ hs hc
  let ψ := fun y : Vel => φ (r⁻¹ • y)
  have hs' : ContDiff ℝ ∞ ψ := hs.comp (by fun_prop)
  obtain ⟨hi, hj, he⟩ := ha i ψ hs' (hc.comp_smul (inv_ne_zero hr.ne'))
  have h₁ (x : Vel) : φ x • (scale r A).2 i x = r^2 • (ψ (r • x) • A.2 i (r • x)) := by
    simp only [scale, ψ, inv_smul_smul₀ hr.ne']
    exact smul_comm _ _ _
  have h₂ (x : Vel) : fderiv ℝ φ x (axis i) • (scale r A).1 x =
      r^2 • (fderiv ℝ ψ (r • x) (axis i) • A.1 (r • x)) := by
    simp only [scale, rescale, ψ, deriv_test hs hr, smul_smul]
    congr 1
    field_simp
  simp_rw [h₁, h₂]
  refine ⟨integrable_scale hi hr, integrable_scale hj hr, ?_⟩
  simp_rw [integral_smul]
  rw [Measure.integral_comp_smul volume (fun y => ψ y • A.2 i y),
    Measure.integral_comp_smul volume (fun y => fderiv ℝ ψ y (axis i) • A.1 y),
    he, smul_neg, smul_neg]

/-- The first component of the abstract error is the rescaled physical
velocity difference. -/
theorem error_value (T : ℝ) (v w : Field) (dw : Gradient) (t : ℝ) :
    (error T v w dw t).1 = rescale (ell T t) (v t - w t) :=
  (rescale_sub _ _ _).symm

end BoltzmannBlowup.Fluid.Rough
