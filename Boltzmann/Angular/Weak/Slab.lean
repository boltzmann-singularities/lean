module

public import Boltzmann.Angular.Weak.Incoming

/-!
# The symmetric weak integral on spacetime

Section 5. The pointwise estimates apply to all time and position
slices, and the weighted pair bound is integrable on their product.
We pass to the limit in the spacetime integral as well as in the
velocity pair integral.

Section 5 (`sec:limit`). See `Symmetric.Bounds.integrable_density` and
`Symmetric.Bounds.tendsto_density`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Symmetric
open MeasureTheory Set Geometry Filter Topology Povzner Uniqueness

variable {φ : Test} {M p γ s K : ℝ} {N : Bool} {μ : Measure ℝ}
  {f : Gas} {d : Vel → Vel → ℝ} {A : AngularLaw s N}

/-- Joint measurability up to a null set. Only continuity on the physical
time interval is required of the gas. -/
theorem Bounds.measurable_density (h : Bounds φ M) (hf : Solves γ A.μ d f)
    (μ : Measure ℝ) [SFinite μ] : AEStronglyMeasurable (density γ μ f φ) pairMeasure := by
  classical
  let slab := Icc (0 : ℝ) 2 ×ˢ (univ : Set (Vel × Vel))
  let G := fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2
  have hm : Measurable (slab.piecewise G 0) :=
    hf.continuous.measurable_piecewise continuous_zero.continuousOn
      (measurableSet_Icc.prod MeasurableSet.univ)
  have hg (v : PairSpace → Vel) (hv : Measurable v) :
      AEStronglyMeasurable (fun z => f z.1.1 z.1.2 (v z)) pairMeasure := by
    have hm' := hm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk hv))
    refine hm'.aestronglyMeasurable.congr ?_
    filter_upwards [ae_pair_time] with z hz
    exact piecewise_eq_of_mem slab G 0 (show (z.1.1,z.1.2,v z) ∈ slab from ⟨hz.1, trivial⟩)
  have hr : AEStronglyMeasurable (fun z : PairSpace => ‖z.2.1 - z.2.2‖ ^ γ) pairMeasure :=
    (show Measurable (fun z : PairSpace => ‖z.2.1 - z.2.2‖ ^ γ) by fun_prop).aestronglyMeasurable
  have hψ : Measurable (Function.uncurry (fun z : PairSpace => slice φ z.1.1 z.1.2)) :=
    h.smooth.continuous.measurable.comp
      (measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk measurable_snd))
  exact ((hr.mul (hg _ measurable_snd.fst)).mul (hg _ measurable_snd.snd)).mul
    (measurable_angularJump μ hψ measurable_snd.fst measurable_snd.snd).aestronglyMeasurable

/-- A single majorant uniform in the angular restriction. -/
theorem Bounds.ae_bound (h : Bounds φ M)
    (hg : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x, Profile p t x K (f t x)) (hμ : μ ≤ A.μ) (γ : ℝ) :
    ∀ᵐ z ∂pairMeasure, ‖density γ μ f φ z‖ ≤ angleConstant A M * K ^ 2 * cost p γ z := by
  filter_upwards [ae_pair_time] with z hz
  exact h.increment_bound (hg _ hz.1 z.1.2) hμ γ z.2

/-- Absolute integrability of the symmetrised spacetime density. -/
theorem Bounds.integrable_density (h : Bounds φ M) (hp : Parameters p γ s N)
    (hf : Solves γ A.μ d f)
    (hg : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x, Profile p t x K (f t x)) [SFinite μ] (hμ : μ ≤ A.μ) :
    Integrable (density γ μ f φ) pairMeasure :=
  ((integrable_cost hp).const_mul (angleConstant A M * K ^ 2)).mono'
    (h.measurable_density hf μ) (h.ae_bound hg hμ γ)

/-- Passage to the untruncated angular law in the full spacetime integral. -/
theorem Bounds.tendsto_density (h : Bounds φ M) (hp : Parameters p γ s N)
    (hf : Solves γ A.μ d f)
    (hg : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x, Profile p t x K (f t x)) :
    Tendsto (fun b => ∫ z, density γ (A.μ.restrict (Icc b 1)) f φ z ∂pairMeasure)
      (𝓝[>] 0) (𝓝 (∫ z, density γ A.μ f φ z ∂pairMeasure)) := by
  have : SFinite A.μ := by unfold AngularLaw.μ AngularLaw.thetaMeasure; infer_instance
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => angleConstant A M * K ^ 2 * cost p γ z)
    (Eventually.of_forall fun _ => h.measurable_density hf _)
    (Eventually.of_forall fun _ => h.ae_bound hg Measure.restrict_le_self γ)
    ((integrable_cost hp).const_mul _) (Eventually.of_forall fun z => ?_)
  exact tendsto_const_nhds.mul (h.tendsto_angularJump A z.1.1 z.1.2 z.2.1 z.2.2)

end Boltzmann.Symmetric
