module

public import BoltzmannSoft.Plane.Conservation.Law

/-!
# Absolute integrability of the collision terms on spacetime

Section 2.2 uses phase-space integrability with kinetic weight after
passing to the limit. Here each nonnegative term of (1.1),
`eq:be`, is integrable over the full product measure on
`solutionTimes k × ℝ² × ℝ²`. This includes the half-line when γ > −1.
The exceptional time is null for the product measure.
This extends the argument to the dimension-two remark.

Main declarations `integrable_spacetime_of_lineMoment` and
`IsMildFixedPoint.spacetime_collision_integrable_solutionTimes`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace BoltzmannSoft.Plane

/-- A finite moment of the line accumulation implies joint spacetime
integrability of the corresponding nonnegative source. -/
theorem integrable_spacetime_of_lineMoment {W g : Gas} (hW : TransportInvariant W)
    (I : Set ℝ) (hg : BorelGas g) (hn : ∀ s x v, 0 ≤ g s x v)
    (hi : ∀ x v, IntegrableOn (fun u => g u (flight 0 u x v) v) I)
    (hj : Integrable (lineMoment W I g) (volume.prod volume)) :
    Integrable (fun p : ℝ × Vel × Vel => W p.1 p.2.1 p.2.2 * g p.1 p.2.1 p.2.2)
      ((volume.restrict I).prod (volume.prod volume)) := by
  let H := fun p : ℝ × Vel × Vel => W p.1 p.2.1 p.2.2 * g p.1 p.2.1 p.2.2
  have hm : Measurable H := by
    have hw := hW.measurable
    unfold BorelGas at hw hg
    exact hw.mul hg
  have hp (p : ℝ × Vel × Vel) : 0 ≤ H p := mul_nonneg (hW.nonneg _ _ _) (hn _ _ _)
  apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable (ae_of_all _ hp)).mp
  have he (u : ℝ) : (∫⁻ z, ENNReal.ofReal (H (u,z)) ∂volume.prod volume) =
      ∫⁻ x, ∫⁻ v, ENNReal.ofReal (W u x v * g u x v) := by
    have hm' : Measurable (fun z : Vel × Vel => H (u,z)) :=
      hm.comp (show Measurable (fun z : Vel × Vel => (u,z)) by fun_prop)
    exact lintegral_prod _ hm'.ennreal_ofReal.aemeasurable
  rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable, lintegral_congr he,
    ← lintegral_lineMoment hW I hg hn hi, ← ofReal_integral_eq_lintegral_ofReal hj
      (ae_of_all _ (lineMoment_nonneg hW I hn))]
  exact ENNReal.ofReal_ne_top

variable {k : Kernel} {d : ℝ} {f : Gas}

/-- Both collision terms are absolutely integrable with weight `V²`
over any subset of the solution interval. -/
theorem IsMildFixedPoint.spacetime_collision_integrable (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) {I : Set ℝ} (hI : I ⊆ solutionTimes k) :
    let μ := (volume.restrict I).prod
      ((volume : Measure Vel).prod (volume : Measure Vel))
    Integrable (fun p : ℝ × Vel × Vel => bracket p.2.2 ^ 2 *
      gain k f f p.1 p.2.1 p.2.2) μ ∧
    Integrable (fun p : ℝ × Vel × Vel => bracket p.2.2 ^ 2 *
      (f p.1 p.2.1 p.2.2 * loss k f p.1 p.2.1 p.2.2)) μ := by
  let W : Gas := fun _ _ v => bracket v ^ 2
  have hW : TransportInvariant W := by
    refine ⟨by unfold BorelGas W bracket; fun_prop, fun _ _ _ => sq_nonneg _, fun _ _ _ => rfl, ?_⟩
    intro _ _ v w σ hσ
    simp only [W, bracket_sq]
    linarith only [collision_energy v w σ hσ]
  have hg := hf.test_gain_integrable hd hs hI hW (C := 1)
    (fun _ _ => by rw [one_mul]; exact le_add_of_nonneg_right (sq_nonneg _))
  have hl := (hf.1.line_loss_of_gain hW hI hg).1
  exact ⟨integrable_spacetime_of_lineMoment hW I hf.1.gain_measurable hf.1.gain_nonneg
      (fun x v => (hf.1.gain_line_integrable_solutionTimes 0 x v).mono_set hI) hg,
    integrable_spacetime_of_lineMoment hW I hf.1.quadraticLoss_measurable
      hf.1.quadraticLoss_nonneg
        (fun x v => (hf.1.loss_product_integrable_solutionTimes 0 x v).mono_set hI) hl⟩

/-- The weighted spacetime estimate of §2.2 on the full continuation interval. -/
theorem IsMildFixedPoint.spacetime_collision_integrable_solutionTimes (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) :
    let μ := (volume.restrict (solutionTimes k)).prod
      ((volume : Measure Vel).prod (volume : Measure Vel))
    Integrable (fun p : ℝ × Vel × Vel => bracket p.2.2 ^ 2 *
      gain k f f p.1 p.2.1 p.2.2) μ ∧
    Integrable (fun p : ℝ × Vel × Vel => bracket p.2.2 ^ 2 *
      (f p.1 p.2.1 p.2.2 * loss k f p.1 p.2.1 p.2.2)) μ :=
  hf.spacetime_collision_integrable hd hs Subset.rfl

/-- Weighted spacetime integrability on every admissible finite interval starting at zero. -/
theorem IsMildFixedPoint.spacetime_collision_integrable_global (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) {T : ℝ} (hT : inTime k T) :
    let μ := (volume.restrict (Icc (0 : ℝ) T)).prod
      ((volume : Measure Vel).prod (volume : Measure Vel))
    Integrable (fun p : ℝ × Vel × Vel => bracket p.2.2 ^ 2 *
      gain k f f p.1 p.2.1 p.2.2) μ ∧
    Integrable (fun p : ℝ × Vel × Vel => bracket p.2.2 ^ 2 *
      (f p.1 p.2.1 p.2.2 * loss k f p.1 p.2.1 p.2.2)) μ :=
  hf.spacetime_collision_integrable hd hs hT.subset

end BoltzmannSoft.Plane
