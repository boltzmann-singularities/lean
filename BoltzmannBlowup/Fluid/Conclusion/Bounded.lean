module

public import BoltzmannBlowup.Fluid.Conclusion.Density
public import BoltzmannBlowup.Fluid.Conclusion.Gap
public import BoltzmannBlowup.Fluid.Conclusion.Loss
public import BoltzmannBlowup.Fluid.Quotient.Main

/-!
# The bounded-density alternative

At a selected parameter with density one at the focus, the local
Sobolev estimate for the velocity and the zero-velocity spatial
difference calculation give both conclusions of `th:main` (iv) and
the derivative assertion of Remark 3.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

open BoltzmannBlowup.Fluid.Regular

/-- The bounded-density branch from the smooth free density, its local
gradient limit and the two spatial breakdown conclusions for the gas. -/
theorem bounded_density_of_rate {ε T U B c δ a : ℝ} {u : Field} {G : ℝ → Gas} {H F : Gas}
    (hT : 0 < T) (hU : T ≤ U) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hu : Profile T u)
    (hG : RegularFamily ε U G) (ha : a ∈ parameters ε)
    (hs : ∀ t < T, ContDiff ℝ ∞ (rho H t))
    (hg : ∀ i : Fin 3, ∀ R : ℝ, Tendsto (fun t =>
      (eLpNorm (Pulse.rescaledDensityDerivative T H i t) 3
        (volume.restrict (Metric.ball 0 R))).toReal) (𝓝[<] T) (𝓝 0))
    (hF : Mild.Perturbation ε T U B c δ true (G a) H F)
    (hr : Classical.Regularity ε T F) (hj : Current.Output ε T u H F)
    (h₀ : rho F T 0 = 1) (h₃ : AxisUnbounded 3 T F) (h₂' : SecondDerivativeRate T F) :
    BoundedDensity ε T u F := by
  obtain ⟨hd,L,hL⟩ := density_continuous hG hB hδ ha hF
  obtain ⟨h₁,h₂⟩ := bulk_limit_of_free hT hU hu hs hg hF hr hj hd h₀
  have hb (t) (ht : t ∈ Ico 0 T) := hL t ⟨ht.1,ht.2.le.trans hU⟩
  refine ⟨⟨L,hb⟩,h₁,h₂,h₃,h₂',?_,
    hd.mono (Set.prod_mono (Icc_subset_Icc le_rfl hU) Subset.rfl),h₀⟩
  obtain ⟨g,hi,hg'⟩ := bounded_majorant (T := T) (c := c) hG hB hδ
  intro t ht x
  have ht' : t ∈ Icc 0 U := Icc_subset_Icc le_rfl hU ht
  exact hi.mono' (hF.toSolution.weighted.joint.measurable ht' x).aestronglyMeasurable
    (.of_forall (hg' _ ha hF _ ht' x))

/-- The bounded-density branch, including its derivative breakdown. -/
theorem bounded_density {ε T U B c δ a : ℝ} {u : Field} {G : ℝ → Gas} {H F : Gas}
    (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U) (hU' : U ≤ T+1)
    (hB : 0 < B) (hc : 0 < c) (hδ : 0 ≤ δ) (hu : Profile T u)
    (hG : RegularFamily ε U G) (ha : a ∈ parameters ε)
    (hH : Pulse.Output ε T u true δ H)
    (hF : Mild.Perturbation ε T U B c δ true (G a) H F)
    (hr : Classical.Regularity ε T F) (hj : Current.Output ε T u H F)
    (h₀ : rho F T 0 = 1) : BoundedDensity ε T u F := by
  obtain ⟨_,L,hL⟩ := density_continuous hG hB.le hδ ha hF
  obtain ⟨K,hK⟩ := Perturb.kernel hε hT.le hU'
  obtain ⟨A,hA⟩ := Perturb.solution_bound hG ha hT.le hU hδ hB hH.toBounds hF hK
  have hb (t) (ht : t ∈ Ico 0 T) := hL t ⟨ht.1,ht.2.le.trans hU⟩
  obtain ⟨_,h₃,h₂'⟩ := spatial_breakdown hε hT hU hc hF hb hA hr.phase (hj.gap hT hH)
  exact bounded_density_of_rate hT hU hB.le hδ hu hG ha hH.rho_smooth
    (fun i R => (hH.density_gradient rfl i R).2) hF hr hj h₀ h₃ h₂'

end BoltzmannBlowup.Fluid
