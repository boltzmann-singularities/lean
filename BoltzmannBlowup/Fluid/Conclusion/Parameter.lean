module

public import BoltzmannBlowup.Fluid.Conclusion.Density
public import BoltzmannBlowup.Fluid.Mild.Dependence

/-!
# Selecting the endpoint density

The same pulse is used for all regular backgrounds in (5.1).
The weighted stability estimate controls pointwise dependence on the
parameter even at the focus. A common integrable majorant then gives
continuity of the density for the intermediate value argument in
`eq:rho`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

open Gain Mild BoltzmannBlowup.Fluid.Regular

variable {ε T U B c δ : ℝ} {G F : ℝ → Gas} {H : Gas}

/-- Zero is always an admissible value of the preparation parameter. -/
theorem zero_parameter (ε : ℝ) : (0:ℝ) ∈ parameters ε :=
  ⟨neg_nonpos.mpr (Real.sqrt_nonneg _),Real.sqrt_nonneg _⟩

/-- Pointwise continuity in the preparation parameter at each time and phase point. -/
theorem parameter_continuous (hε : 0 < ε) (hT : 0 < T) (hU : U ≤ T + 1)
    (hG : RegularFamily ε U G) (hB : 0 < B)
    (hF : ∀ b ∈ parameters ε, Perturbation ε T U B c δ true (G b) H (F b))
    {t : ℝ} (ht : t ∈ Icc 0 U) (x v : Vel) :
    ContinuousOn (fun b => F b t x v) (parameters ε) := by
  exact ContinuousOn.comp (joint_parameters hε hT hU hG hB hF)
    (f := fun b => (b,t,x,v)) (by fun_prop) (fun _ hb => ⟨hb,ht,trivial⟩)

/-- Density at the focus depends continuously on the preparation parameter. -/
theorem parameter_density (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U) (hU' : U ≤ T + 1)
    (hG : RegularFamily ε U G) (hB : 0 < B) (hδ : 0 ≤ δ)
    (hF : ∀ b ∈ parameters ε, Perturbation ε T U B c δ true (G b) H (F b)) :
    ContinuousOn (fun b => rho (F b) T 0) (parameters ε) := by
  obtain ⟨g,hg,hg'⟩ := bounded_majorant (T := T) (c := c) hG hB.le hδ
  have ht : T ∈ Icc 0 U := ⟨hT.le,hU⟩
  exact continuousOn_of_dominated (F := fun b => F b T 0)
    (fun b hb => ((hF _ hb).toSolution.weighted.joint.measurable ht 0).aestronglyMeasurable)
    (fun b hb => .of_forall (hg' b hb (hF _ hb) _ ht 0)) hg
    (.of_forall (parameter_continuous hε hT hU' hG hB hF ht 0))

/-- Available perturbation size in density. The heat kernel need not take
a prescribed value at the focus. Only strict separation is used. -/
def densityMargin (ε T : ℝ) (G : ℝ → Gas) : ℝ :=
  min (rho (G (-Real.sqrt ε)) T 0 - 1) (1 - rho (G (Real.sqrt ε)) T 0)

/-- The two endpoint densities lie strictly on opposite sides of one. -/
theorem densityMargin_pos {d : ℝ} {u : Field} (hG : Background ε T U d u G) :
    0 < densityMargin ε T G :=
  lt_min (sub_pos.mpr hG.above) (sub_pos.mpr hG.below)

/-- A single value of the parameter ensures terminal density exactly one. -/
theorem select_parameter {d : ℝ} {u : Field}
    (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U) (hU' : U ≤ T+1)
    (hG : Background ε T U d u G) (hB : 0 < B) (hδ : 0 ≤ δ)
    (hsmall : δ * (∫ v, differenceTail B v) ≤ densityMargin ε T G)
    (hF : ∀ b ∈ parameters ε, Perturbation ε T U B c δ true (G b) H (F b)) :
    ∃ b ∈ parameters ε, rho (F b) T 0 = 1 := by
  have hi := (zero_parameter ε).1.trans (zero_parameter ε).2
  have hd := parameter_density hε hT hU hU' hG.toRegularFamily hB hδ hF
  have hb (b) (h : b ∈ parameters ε) := abs_le.mp
    ((bounded_density_difference hG.toRegularFamily hB.le hδ h (hF b h) ⟨hT.le,hU⟩ 0).trans hsmall)
  refine intermediate_value_Icc' hi hd ?_
  unfold densityMargin at hb
  exact ⟨by linarith only [le_min_iff.mp (hb _ ⟨hi,le_rfl⟩).2 |>.2],
    by have hs := le_min_iff.mp (neg_le.mp (hb _ ⟨le_rfl,hi⟩).1)
       linarith only [hs.1]⟩

end BoltzmannBlowup.Fluid
