module

public import BoltzmannSoft.Singularity.CapMass
public import BoltzmannSoft.Plane.Angular.Arcs
public import BoltzmannSoft.Plane.Angular.Normalisation

/-!
# Angular mass of the two shrinking arcs

Remark 4 (Dimension two) at the end of §2.6. In the planar analogue
of `eq:gain` (2.9), the two arcs have vanishing mass for each fixed
angular density. By rotation invariance this is uniform in the
incoming direction. The gain proof uses a power majorant on the
same circle, allowing a direct application of dominated convergence.

Main declarations `shrinking_arcs_uniform` and `Kernel.shrinking_arcs`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace BoltzmannSoft.Plane

private theorem arc_measurable (e : Dir) (δ : ℝ) :
    MeasurableSet {σ : Dir | 1 - δ < |⟪e.val, σ.val⟫|} :=
  measurableSet_lt measurable_const (continuous_abs.measurable.comp (by fun_prop))

private theorem arc_rotate (b : ℝ → ℝ) (e u : Dir) (δ : ℝ) :
    (∫ σ in {σ : Dir | 1 - δ < |⟪u.val, σ.val⟫|}, b ⟪u.val, σ.val⟫ ∂scattering) =
    ∫ σ in {σ : Dir | 1 - δ < |⟪e.val, σ.val⟫|}, b ⟪e.val, σ.val⟫ ∂scattering := by
  have hn (v : Dir) : ‖v.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using v.property
  rw [← integral_indicator (arc_measurable u δ), ← integral_indicator (arc_measurable e δ)]
  simpa only [indicator_apply, mem_ofPred_eq] using
    integral_change_axis (fun r => if 1 - δ < |r| then b r else 0) ((hn u).trans (hn e).symm)

/-- For any integrable angular law at one axis, the mass of the pair
of arcs shrinks to zero uniformly over all axes. -/
theorem shrinking_arcs_uniform {b : ℝ → ℝ} (e : Dir)
    (hi : Integrable (fun σ : Dir => b ⟪e.val, σ.val⟫) scattering)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u : Dir,
      |∫ σ in {σ : Dir | 1 - δ < |⟪u.val, σ.val⟫|},
        b ⟪u.val, σ.val⟫ ∂scattering| < ε := by
  have h := shrinking_cap_mass (x := fun σ : Dir => ⟪e.val, σ.val⟫) (by fun_prop) hi
    ((scattering_cosine_interior e).mono fun _ h => abs_lt.mpr h)
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with δ hδ
  intro u
  rw [arc_rotate b e u]
  simpa only [Real.dist_eq, sub_zero] using hδ

/-- The two shrinking arcs in Remark 4 have vanishing mass. -/
theorem Kernel.shrinking_arcs (k : Kernel) (e : Dir) :
    Tendsto (fun δ : ℝ =>
      ∫ σ in {σ : Dir | 1 - δ < |⟪e.val, σ.val⟫|}, k.b ⟪e.val, σ.val⟫ ∂scattering)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  shrinking_cap_mass (x := fun σ : Dir => ⟪e.val, σ.val⟫) (by fun_prop)
    (Integrable.of_integral_ne_zero ((k.b_integral e).trans_ne one_ne_zero))
    ((scattering_cosine_interior e).mono fun _ h => abs_lt.mpr h)

end BoltzmannSoft.Plane
