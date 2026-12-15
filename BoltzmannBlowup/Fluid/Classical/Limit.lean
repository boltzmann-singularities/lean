module

public import BoltzmannBlowup.Fluid.Classical.Taylor

/-!
# Differentiating pointwise limits on a time interval

For §5 (`eq:control`) the Taylor estimate is used twice. First it yields
convergence of the spatial derivatives, then it gives their continuity as
the time and phase point move jointly. No time derivatives of the smooth
approximants are needed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

variable {X E F : Type} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {s : Set X} {f : X → E → F} {g : ℕ → X → E → F}

/-- A jointly continuous pointwise limit under a uniform local Taylor estimate
has jointly continuous partial derivatives. -/
theorem partial_limit (hc : ContinuousOn (Function.uncurry f) (s ×ˢ univ))
    (hpt : ∀ t ∈ s, ∀ x, Tendsto (fun n => g n t x) atTop (𝓝 (f t x)))
    (hb : ∀ R : ℝ, ∃ A B : ℝ, ∀ n, ∀ t ∈ s, ∀ x : E, ‖x‖ ≤ R →
      ‖fderiv ℝ (g n t) x‖ ≤ A ∧ Quadratic (g n t) (fderiv ℝ (g n t) x) x B) :
    (∀ t ∈ s, Differentiable ℝ (f t)) ∧
    (∀ t ∈ s, ∀ x, Tendsto (fun n => fderiv ℝ (g n t) x) atTop (𝓝 (fderiv ℝ (f t) x))) ∧
    ContinuousOn (fun p : X × E => fderiv ℝ (f p.1) p.2) (s ×ˢ univ) := by
  have hp (R : ℝ) : ∃ A B : ℝ, ∀ t ∈ s, ∀ x : E, ‖x‖ ≤ R →
      DifferentiableAt ℝ (f t) x ∧
      Tendsto (fun n => fderiv ℝ (g n t) x) atTop (𝓝 (fderiv ℝ (f t) x)) ∧
      ‖fderiv ℝ (f t) x‖ ≤ A ∧ Quadratic (f t) (fderiv ℝ (f t) x) x B := by
    obtain ⟨A,B,h⟩ := hb R
    refine ⟨A,B,?_⟩
    intro t ht x hx
    have hA := Eventually.of_forall (f := atTop) fun n => (h n t ht x hx).1
    have hB := Eventually.of_forall (f := atTop) fun n => (h n t ht x hx).2
    obtain ⟨hd,hc',hq⟩ := Quadratic.limit (g := fun n => g n t) (z := fun _ => x)
      (f := f t) (x := x) (fun z => hpt _ ht (x+z)) hA hB
    exact ⟨hd,hc',le_of_tendsto hc'.norm hA,hq⟩
  refine ⟨fun t ht x => ?_, fun t ht x => ?_, ?_⟩
  · obtain ⟨_,_,h⟩ := hp ‖x‖
    exact (h t ht x le_rfl).1
  · obtain ⟨_,_,h⟩ := hp ‖x‖
    exact (h t ht x le_rfl).2.1
  intro p hps
  have : (𝓝[s ×ˢ (univ : Set E)] p).NeBot := nhdsWithin_neBot_of_mem hps
  have ht : ∀ᶠ q in 𝓝[s ×ˢ (univ : Set E)] p, q.1 ∈ s ∧ ‖q.2‖ ≤ ‖p.2‖ + 1 := by
    filter_upwards [self_mem_nhdsWithin,
      ((continuous_snd.norm.tendsto p).mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (lt_add_one ‖p.2‖))] with q hq hq'
    exact ⟨hq.1,hq'.le⟩
  obtain ⟨_,_,h⟩ := hp (‖p.2‖+1)
  have hx := ht.mono fun q hq => (h q.1 hq.1 q.2 hq.2).2.2
  refine (Quadratic.limit (f := f p.1) (x := p.2) (g := fun q : X × E => f q.1)
    (z := Prod.snd) (d := fun q => fderiv ℝ (f q.1) q.2) ?_
    (hx.mono fun _ hq => hq.1) (hx.mono fun _ hq => hq.2)).2.1
  intro z
  exact (hc.comp (s := s ×ˢ univ) (f := fun q : X × E => (q.1,q.2+z))
    (continuousOn_fst.prodMk (continuousOn_snd.add continuousOn_const))
    (fun _ hq => ⟨hq.1,mem_univ _⟩)) p hps

end BoltzmannBlowup.Fluid.Classical
