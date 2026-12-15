module

public import BoltzmannBlowup.Fluid.Classical.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Dominated differentiation to all orders

In §5 (`eq:control`) the differentiated Duhamel and collision operators
are first applied to rapid approximations. Dominating functions may
depend on a neighbourhood of the point of differentiation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

variable {E F α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace α] {μ : Measure α}

/-- A smoothly parametrised integral with locally dominated derivatives. -/
structure Dominated (μ : Measure α) (f : α → E → F) : Prop where
  /-- Almost every integrand is smooth. -/
  smooth : ∀ᵐ a ∂μ, ContDiff ℝ ∞ (f a)
  /-- The derivatives depend measurably on the integration variable. -/
  measurable : ∀ (n : ℕ) x, AEStronglyMeasurable (fun a => iteratedFDeriv ℝ n (f a) x) μ
  /-- A local integrable majorant, independent of the parameter in a neighbourhood. -/
  majorant : ∀ (n : ℕ) (x : E), ∃ s ∈ 𝓝 x, ∃ b : α → ℝ, Integrable b μ ∧
    ∀ᵐ a ∂μ, ∀ y ∈ s, ‖iteratedFDeriv ℝ n (f a) y‖ ≤ b a

omit [CompleteSpace F] in
/-- The full differential is reconstructed from its values on a finite basis. -/
theorem clm_basis [FiniteDimensional ℝ E] (D : E →L[ℝ] F) :
    D = ∑ i, ContinuousLinearMap.smulRightL ℝ E F
      (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i))
      (D (Module.finBasis ℝ E i)) := by
  ext x
  simp only [sum_apply, ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.coord_apply, ← map_smul, ← map_sum, Module.Basis.sum_repr]

omit [CompleteSpace F] in
/-- With finite-dimensional parameters, measurability of the derivatives
follows from that of the integrands by taking limits of difference quotients. -/
theorem derivative_measurable [FiniteDimensional ℝ E] {f : α → E → F}
    (hd : ∀ᵐ a ∂μ, Differentiable ℝ (f a))
    (hm : ∀ x, AEStronglyMeasurable (fun a => f a x) μ)
    (x : E) : AEStronglyMeasurable (fun a => fderiv ℝ (f a) x) μ := by
  have hdir (v : E) : AEStronglyMeasurable (fun a => fderiv ℝ (f a) x v) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
      (f := fun n a => (n : ℝ) • (f a (x + (n : ℝ)⁻¹ • v) - f a x))
      (fun n => ((hm _).sub (hm x)).const_smul _) ?_
    filter_upwards [hd] with a ha
    exact (ha x).hasFDerivAt.lim v (c := fun n : ℕ => (n : ℝ))
      (by simpa using (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [funext fun a => clm_basis (fderiv ℝ (f a) x)]
  exact Finset.aestronglyMeasurable_fun_sum _ (fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ E F _).continuous.comp_aestronglyMeasurable (hdir _))

omit [CompleteSpace F] in
/-- Measurability of all derivatives for smooth integrands. -/
theorem jet_measurable [FiniteDimensional ℝ E] {f : α → E → F}
    (hd : ∀ᵐ a ∂μ, ContDiff ℝ ∞ (f a))
    (hm : ∀ x, AEStronglyMeasurable (fun a => f a x) μ) (n : ℕ)
    (x : E) : AEStronglyMeasurable (fun a => iteratedFDeriv ℝ n (f a) x) μ := by
  induction n generalizing x with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.comp_aestronglyMeasurable (hm x)
  | succ n ih =>
    apply (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F).symm.continuous.comp_aestronglyMeasurable
    exact derivative_measurable (f := fun a => iteratedFDeriv ℝ n (f a))
      (hd.mono fun a ha => ha.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top n))
      ih x

namespace Dominated

variable {f : α → E → F} (h : Dominated μ f)
include h

omit [CompleteSpace F] in
/-- Integrability of every derivative. -/
theorem integrable (n : ℕ) (x : E) : Integrable (fun a => iteratedFDeriv ℝ n (f a) x) μ := by
  obtain ⟨s, hs, b, hb, he⟩ := h.majorant n x
  exact hb.mono' (h.measurable n x) (he.mono fun _ ha => ha x (mem_of_mem_nhds hs))

omit [CompleteSpace F] in
private theorem step (n : ℕ) (x : E) :
    HasFDerivAt (fun y => ∫ a, iteratedFDeriv ℝ n (f a) y ∂μ)
      (∫ a, fderiv ℝ (iteratedFDeriv ℝ n (f a)) x ∂μ) x := by
  obtain ⟨s, hs, b, hb, he⟩ := h.majorant (n+1) x
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y a => iteratedFDeriv ℝ n (f a) y)
    (F' := fun y a => fderiv ℝ (iteratedFDeriv ℝ n (f a)) y) hs
    (Eventually.of_forall (h.measurable n)) (h.integrable n x) ?_ ?_ hb ?_
  · simp only [fderiv_iteratedFDeriv, Function.comp_apply]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F).continuous.comp_aestronglyMeasurable
       (h.measurable (n+1) x)
  · filter_upwards [he] with a ha
    simpa only [norm_fderiv_iteratedFDeriv] using ha
  · filter_upwards [h.smooth] with a ha
    exact fun y _ => (ha.differentiable_iteratedFDeriv (m := n)
      (by exact_mod_cast WithTop.coe_lt_top n) y).hasFDerivAt

/-- The integral of an iterated derivative is the corresponding derivative of the integral. -/
theorem formula (n : ℕ) : iteratedFDeriv ℝ n (fun y => ∫ a, f a y ∂μ) =
    fun x => ∫ a, iteratedFDeriv ℝ n (f a) x ∂μ := by
  induction n with
  | zero =>
    funext x
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm.toLinearIsometry.integral_comp_comm
      (μ := μ) (fun a => f a x)).symm
  | succ n ih =>
    funext x
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih, (h.step n x).fderiv]
    exact (LinearIsometry.integral_comp_comm (𝕜 := ℝ) (E := E →L[ℝ] E [×n]→L[ℝ] F)
      (F := E [×(n+1)]→L[ℝ] F) (μ := μ)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) F).symm.toLinearIsometry
      (fun a => fderiv ℝ (iteratedFDeriv ℝ n (f a)) x)).symm

/-- The integral is smooth. -/
theorem contDiff : ContDiff ℝ ∞ (fun y => ∫ a, f a y ∂μ) := by
  have hd (n : ℕ) : Differentiable ℝ (iteratedFDeriv ℝ n (fun y => ∫ a, f a y ∂μ)) := by
    rw [h.formula]
    exact fun x => (h.step n x).differentiableAt
  exact contDiff_iff_continuous_differentiable.mpr
    ⟨fun n _ => (hd n).continuous, fun n _ => hd n⟩

/-- A norm bound requiring only an integrable majorant at the centre. -/
theorem bound (n : ℕ) (x : E) {b : α → ℝ} (hb : Integrable b μ)
    (he : ∀ᵐ a ∂μ, ‖iteratedFDeriv ℝ n (f a) x‖ ≤ b a) :
    ‖iteratedFDeriv ℝ n (fun y => ∫ a, f a y ∂μ) x‖ ≤ ∫ a, b a ∂μ := by
  rw [h.formula]
  exact norm_integral_le_of_norm_le hb he

end Dominated
end BoltzmannBlowup.Fluid.Classical
