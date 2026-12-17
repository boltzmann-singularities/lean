module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Uniqueness of an invariant probability on one orbit

For the change of frame in §2 (`eq:change` (2.1)) we need uniqueness of the
isotropic law on ordered orthonormal pairs. We prove `eq_of_isotropic`
in general metric spaces. Fubini gives equal masses to balls of fixed
radius with centres in the orbit. Applying it again to balls centred in
a closed set gives the desired comparison by shrinking a neighbourhood.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Set Metric MeasureTheory Filter Topology
open scoped ENNReal

variable {E : Type*} [MetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {S : Set E}

private theorem ball_swap (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (r : ℝ) :
    (∫⁻ x, ν (ball x r) ∂μ) = ∫⁻ y, μ (ball y r) ∂ν := by
  let D : Set (E × E) := {p | dist p.2 p.1 < r}
  have hm : MeasurableSet D :=
    measurableSet_lt (continuous_snd.dist continuous_fst).measurable measurable_const
  have h : Prod.swap ⁻¹' D = D := by
    ext p
    simp only [D, mem_preimage, mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap, dist_comm p.1 p.2]
  change (∫⁻ x, ν (Prod.mk x ⁻¹' D) ∂μ) = ∫⁻ y, μ (Prod.mk y ⁻¹' D) ∂ν
  rw [← Measure.prod_apply hm, ← Measure.prod_apply hm, ← Measure.prod_swap,
    Measure.map_apply measurable_swap hm, h]

omit [SecondCountableTopology E] [IsProbabilityMeasure μ] in
private theorem ball_eq_of_isometry {T : E → E} (ht : Isometry T)
    (hμ : MeasurePreserving T μ μ) (x : E) (r : ℝ) :
    μ (ball x r) = μ (ball (T x) r) := by
  have heq : T ⁻¹' ball (T x) r = ball x r := by
    ext y
    simp only [mem_preimage, mem_ball, ht.dist_eq]
  rw [← heq]
  exact hμ.measure_preimage measurableSet_ball.nullMeasurableSet

private theorem isotropic_le (hm : ∀ᵐ x ∂μ, x ∈ S) (hn : ∀ᵐ x ∂ν, x ∈ S)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∃ T : E → E, Isometry T ∧ T x = y ∧
      MeasurePreserving T μ μ ∧ MeasurePreserving T ν ν)
    {A : Set E} (hA : IsClosed A) : μ A ≤ ν A := by
  obtain ⟨z, hz, hs⟩ := (hm.and (show ∀ᵐ x ∂μ, x ∈ μ.support from
    Measure.support_mem_ae)).exists
  apply ge_of_tendsto (tendsto_measure_thickening_of_isClosed
    (μ := ν) ⟨1, one_pos, measure_ne_top _ _⟩ hA)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hc (y : E) (hy : y ∈ S) :
      μ (ball z r) = μ (ball y r) ∧ ν (ball z r) = ν (ball y r) := by
    obtain ⟨T, hT, rfl, h₁, h₂⟩ := h z hz y hy
    exact ⟨ball_eq_of_isometry hT h₁ z r, ball_eq_of_isometry hT h₂ z r⟩
  have he : ν (ball z r) = μ (ball z r) := by
    calc
      ν (ball z r) = ∫⁻ _ : E, ν (ball z r) ∂μ := by simp
      _ = ∫⁻ x, ν (ball x r) ∂μ := lintegral_congr_ae (hm.mono fun y hy => (hc y hy).2)
      _ = ∫⁻ y, μ (ball y r) ∂ν := ball_swap μ ν r
      _ = ∫⁻ _ : E, μ (ball z r) ∂ν := lintegral_congr_ae (hn.mono fun y hy => (hc y hy).1.symm)
      _ = μ (ball z r) := by simp
  have hpos := (Measure.mem_support_iff_forall z).mp hs _ (ball_mem_nhds z (show 0 < r from hr))
  apply (ENNReal.mul_le_mul_iff_right hpos.ne' (measure_ne_top _ _)).mp
  calc
    μ (ball z r) * μ A = ∫⁻ x in A, ν (ball x r) ∂μ := by
      rw [← setLIntegral_const, ← he]
      exact lintegral_congr_ae (ae_restrict_of_ae (hm.mono fun y hy => (hc y hy).2))
    _ = ∫⁻ y, μ.restrict A (ball y r) ∂ν := ball_swap _ _ _
    _ ≤ ∫⁻ y, (thickening r A).indicator (fun _ => μ (ball z r)) y ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hn] with y hy
      by_cases hyA : y ∈ thickening r A
      · rw [indicator_of_mem hyA, (hc y hy).1]
        exact Measure.restrict_le_self _
      · have hdis : ball y r ∩ A = ∅ := by
          apply eq_empty_of_forall_notMem
          intro x hx
          exact hyA (mem_thickening_iff.mpr ⟨x, hx.2, (dist_comm y x).trans_lt hx.1⟩)
        rw [Measure.restrict_apply measurableSet_ball, hdis, measure_empty]
        exact bot_le
    _ = μ (ball z r) * ν (thickening r A) := by
      rw [lintegral_indicator isOpen_thickening.measurableSet, setLIntegral_const]

/-- Two probability measures on the same orbit of a family of common
measure-preserving isometries agree. No compactness hypothesis is needed. -/
theorem eq_of_isotropic (hm : ∀ᵐ x ∂μ, x ∈ S) (hn : ∀ᵐ x ∂ν, x ∈ S)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∃ T : E → E, Isometry T ∧ T x = y ∧
      MeasurePreserving T μ μ ∧ MeasurePreserving T ν ν) : μ = ν := by
  refine ext_of_generate_finite _ ?_ isPiSystem_isClosed (fun A hA => ?_) (by simp)
  · rw [BorelSpace.measurable_eq (α := E), borel_eq_generateFrom_isClosed]
  refine le_antisymm (isotropic_le hm hn h hA) (isotropic_le hn hm ?_ hA)
  intro x hx y hy
  obtain ⟨T, hT, e, h₁, h₂⟩ := h x hx y hy
  exact ⟨T, hT, e, h₂, h₁⟩

end Boltzmann
