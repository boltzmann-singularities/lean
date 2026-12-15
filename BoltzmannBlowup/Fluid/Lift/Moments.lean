module

public import BoltzmannBlowup.Fluid.Lift.Radial
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Cancellation of the density and the longitudinal moment

In §3, `sec:inverse`, `eq:lift`, a transverse first moment recovers the
solenoidal velocity. Here the profile is expressed by the derivative of
`cutoff`. Integration by parts gives both cancellations, before any Fourier
transformation. The two identities are `amplitude_mass` and
`amplitude_current`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap Metric
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.Lift

/-- Three scalar Schwartz coordinates of a spatial field. -/
abbrev Coordinates := Fin 3 → 𝓢(Vel, ℝ)

/-- The divergence condition written on the coordinates. -/
def Incompressible (f : Coordinates) : Prop :=
  ∀ x, ∑ i, fderiv ℝ (f i) x (axis i) = 0

/-- Coordinate derivatives of the shell cut-off. -/
def cutoffDeriv (i : Fin 3) : 𝓢(Vel,ℝ) :=
  let g : Vel → ℝ := fun w => fderiv ℝ cutoff w (axis i)
  have hc : HasCompactSupport g :=
    (cutoff_compact.fderiv ℝ).comp_left (g := fun L : Vel →L[ℝ] ℝ => L (axis i)) rfl
  hc.toSchwartzMap ((cutoff_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

/-- Signed phase amplitude associated to a spatial vector field. -/
def amplitude (f : Coordinates) : 𝓢(Phase,ℝ) := -∑ i, tensor (f i) (cutoffDeriv i)

/-- Evaluation of the amplitude. -/
theorem amplitude_apply (f : Coordinates) (x w : Vel) :
    amplitude f (x,w) = -∑ i, f i x * fderiv ℝ cutoff w (axis i) := by
  rw [amplitude, neg_apply, sum_apply]
  rfl

/-- The amplitude is supported in a fixed shell, independently of the field. -/
theorem amplitude_shell (f : Coordinates) : Shell (amplitude f) := by
  rintro ⟨x,w⟩ h
  apply cutoff_deriv_support
  intro he
  apply h
  simp [amplitude_apply, he]

private theorem integral_deriv (g : Vel → ℝ) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (v : Vel) :
    Integrable (fun x => fderiv ℝ g x v) ∧ (∫ x, fderiv ℝ g x v) = 0 := by
  have hi : Integrable (fun x => fderiv ℝ g x v) :=
    ((hg.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const).integrable_of_hasCompactSupport
       ((hc.fderiv ℝ).comp_left (g := fun L : Vel →L[ℝ] ℝ => L v) rfl)
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := fun _ : Vel => (1:ℝ))
    (g := g) (v := v) (μ := volume) (by simp) (by simpa using hi)
    (by simpa using hg.continuous.integrable_of_hasCompactSupport hc)
    (by intros; fun_prop) (fun x _ => hg.differentiable (by simp) x)
  exact ⟨hi, by simpa using he⟩

/-- The scaled primitive still has compact support. -/
theorem cutoff_compact_scaled {K : ℝ} (hK : 0 < K) :
    HasCompactSupport (fun z : Vel => cutoff (K⁻¹ • z)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Vel) (3*K))
  intro z hz
  rw [mem_closedBall, dist_zero_right]
  have h := (cutoff_support (w := K⁻¹ • z) hz).2
  rwa [norm_smul_of_nonneg (by positivity : 0 ≤ K⁻¹), ← div_eq_inv_mul, div_le_iff₀ hK] at h

private def flux (f : Coordinates) (K s : ℝ) (y : Vel) (g : Vel → ℝ) (i : Fin 3) (z : Vel) :=
  cutoff (K⁻¹ • z) * f i (y + s • z) * g z

private theorem flux_deriv (f : Coordinates) (K s : ℝ) (y : Vel) {g : Vel → ℝ}
    (hg : ContDiff ℝ ∞ g) (i : Fin 3) (z : Vel) :
    fderiv ℝ (flux f K s y g i) z (axis i) =
      cutoff (K⁻¹ • z) * (f i (y + s • z) * fderiv ℝ g z (axis i)) +
      (cutoff (K⁻¹ • z) * s * g z) * fderiv ℝ (f i) (y + s • z) (axis i) +
      (K⁻¹ * g z) * (f i (y + s • z) * fderiv ℝ cutoff (K⁻¹ • z) (axis i)) := by
  have h₁ := ((cutoff_smooth.differentiable (by simp)) (K⁻¹ • z)).hasFDerivAt
    |>.comp z ((hasFDerivAt_id z).const_smul K⁻¹)
  have h₂ := ((f i).differentiable (y + s • z)).hasFDerivAt.comp z
    (((hasFDerivAt_id z).const_smul s).const_add y)
  have h₃ := (hg.differentiable (by simp) z).hasFDerivAt
  have he := ((h₁.mul h₂).mul h₃).fderiv
  change fderiv ℝ (flux f K s y g i) z = _ at he
  rw [he]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    map_smul, Pi.mul_apply, Function.comp_apply, Pi.smul_apply, id_eq, smul_eq_mul]
  ring

private theorem flux_sum (f : Coordinates) (hf : Incompressible f) {K : ℝ} (hK : 0 < K)
    (s : ℝ) (y : Vel) {g : Vel → ℝ} (hg : ContDiff ℝ ∞ g) (z : Vel) :
    amplitude f (y + s • z, K⁻¹ • z) * g z = K *
      (cutoff (K⁻¹ • z) * (∑ i, f i (y + s • z) * fderiv ℝ g z (axis i)) -
        ∑ i, fderiv ℝ (flux f K s y g i) z (axis i)) := by
  simp_rw [flux_deriv f K s y hg, Finset.sum_add_distrib, ← Finset.mul_sum,
    hf (y + s • z), mul_zero, amplitude_apply]
  field_simp
  ring

/-- The velocity moment against a scalar observable is the integral against its gradient. -/
theorem amplitude_moment (f : Coordinates) (hf : Incompressible f) {K : ℝ} (hK : 0 < K)
    (s : ℝ) (y : Vel) {g : Vel → ℝ} (hg : ContDiff ℝ ∞ g) :
    (∫ z, amplitude f (y + s • z, K⁻¹ • z) * g z) =
      K * ∫ z, cutoff (K⁻¹ • z) * ∑ i, f i (y + s • z) * fderiv ℝ g z (axis i) := by
  have hc := cutoff_compact_scaled hK
  have hd : ContDiff ℝ ∞ (fun z : Vel => cutoff (K⁻¹ • z)) := cutoff_smooth.comp (by fun_prop)
  have hf' (i : Fin 3) := integral_deriv (flux f K s y g i)
    (hd.mul (by fun_prop : ContDiff ℝ ∞ (fun z => f i (y + s • z))) |>.mul hg)
    (hc.mul_right.mul_right) (axis i)
  have hi : Integrable (fun z => cutoff (K⁻¹ • z) *
      ∑ i, f i (y + s • z) * fderiv ℝ g z (axis i)) := by
    have hg' := (hg.fderiv_right (m := ∞) (by simp)).continuous
    exact (hd.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport hc.mul_right
  simp_rw [flux_sum f hf hK s y hg]
  rw [integral_const_mul, integral_sub hi (integrable_finsetSum _ (fun i _ => (hf' i).1)),
    integral_finsetSum _ (fun i _ => (hf' i).1), Finset.sum_eq_zero (fun i _ => (hf' i).2), sub_zero]

/-- Cancellation of the transported density before averaging in time. -/
theorem amplitude_mass (f : Coordinates) (hf : Incompressible f) {K : ℝ} (hK : 0 < K)
    (s : ℝ) (y : Vel) :
    (∫ z, amplitude f (y + s • z, K⁻¹ • z)) = 0 := by
  simpa using amplitude_moment f hf hK s y (g := fun _ => 1) contDiff_const

/-- The current reduces to a scalar radial averaging problem in each component. -/
theorem amplitude_current (f : Coordinates) (hf : Incompressible f) {K : ℝ} (hK : 0 < K)
    (s : ℝ) (y : Vel) (j : Fin 3) :
    (∫ z, amplitude f (y + s • z, K⁻¹ • z) * z j) =
      K * ∫ z, cutoff (K⁻¹ • z) * f j (y + s • z) := by
  let g : Vel →L[ℝ] ℝ := EuclideanSpace.proj j
  change (∫ z, amplitude f (y + s • z, K⁻¹ • z) * g z) = _
  rw [amplitude_moment f hf hK s y g.contDiff]
  have he (i : Fin 3) : g (axis i) = if j = i then 1 else 0 := by
    simp [g, axis]
  simp only [g.fderiv, he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

end BoltzmannBlowup.Fluid.Lift
