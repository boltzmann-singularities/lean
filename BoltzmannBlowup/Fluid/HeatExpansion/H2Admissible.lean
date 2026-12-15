module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2Density

/-!
# Collision algebra for phase representatives

In §2 (`sec:regular`, `eq:approx`) the Maxwellian velocity factor is
spatially constant. Thus we work with phase representatives with square
integrable velocity slices, including both that factor and all elements
of phase L². `Admissible.congr` and `Admissible.add_left` allow rewriting
the collision operator almost everywhere.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

/-- Measurable phase functions whose velocity slices belong to L² almost
everywhere, with no global integration condition in position. -/
structure Admissible (f : Phase → ℝ) : Prop where
  /-- Joint measurability. -/
  measurable : Measurable f
  /-- Almost every velocity slice is in L². -/
  slices : ∀ᵐ x, MemLp (atX f x) 2 volume

namespace Admissible

variable {f g u w : Phase → ℝ} {U : Data} {B : ℝ}

/-- Every represented H² function is admissible. -/
theorem of_rep (h : Represents f U) : Admissible f :=
  ⟨h.measurable,h.square.atX_ae.mono fun _ hx => hx.memLp⟩

/-- Phase L² functions have square-integrable velocity slices almost everywhere. -/
theorem of_square (h : SquareBound phaseVolume f B) : Admissible f :=
  ⟨h.meas,h.atX_ae.mono fun _ hx => hx.memLp⟩

/-- A Maxwellian velocity factor, independent of position. -/
theorem equilibrium : Admissible (fun z => sqrtM z.2) :=
  ⟨continuous_sqrtM.measurable.comp measurable_snd,ae_of_all _ fun _ => unit_sqrtM.memLp⟩

/-- Add admissible functions. -/
theorem add (hf : Admissible f) (hg : Admissible g) : Admissible (f+g) := by
  refine ⟨hf.measurable.add hg.measurable,?_⟩
  filter_upwards [hf.slices,hg.slices] with x hx hy
  exact hx.add hy

/-- Each slice has a valid square bound, up to a null set of positions. -/
theorem square (hf : Admissible f) :
    ∀ᵐ x, SquareBound volume (atX f x) (sliceEnergy f x) :=
  hf.slices.mono fun x hx => SquareBound.of_int
    (hf.measurable.comp (show Measurable (fun v : Vel => (x,v)) by fun_prop)) hx.integrable_sq

private theorem gap_zero_of_ae {p q : Vel → ℝ} (h : p =ᵐ[volume] q) : gap p q = 0 := by
  unfold gap
  rw [integral_congr_ae (g := fun _ => (0:ℝ)) (h.mono fun v hv => by simp [hv])]
  exact integral_zero _ _

/-- Collisions depend only on the two almost-everywhere classes. -/
theorem congr (hf : Admissible f) (hg : Admissible g) (hu : Admissible u)
    (hw : Admissible w) (he : f =ᵐ[phaseVolume] u) (hd : g =ᵐ[phaseVolume] w) :
    collision f g =ᵐ[phaseVolume] collision u w := by
  rw [EventuallyEq,Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (measurable_collision hf.measurable hg.measurable)
    (measurable_collision hu.measurable hw.measurable))]
  filter_upwards [hf.square,hg.square,hu.square,hw.square,
    Measure.ae_ae_of_ae_prod he,Measure.ae_ae_of_ae_prod hd] with x hx hy hz hwx h₁ h₂
  have hi := gap_bound hx hy hz hwx
  rw [gap_zero_of_ae (show atX f x =ᵐ[volume] atX u x from h₁),
    gap_zero_of_ae (show atX g x =ᵐ[volume] atX w x from h₂)] at hi
  have hq := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    ((hx.gamma hy).sub (hz.gamma hwx)).int).mp
    (le_antisymm (hi.trans (by simp)) (integral_nonneg fun _ => sq_nonneg _))
  exact hq.mono fun v hv => sub_eq_zero.mp (sq_eq_zero_iff.mp hv)

/-- Additivity in the first argument, almost everywhere. -/
theorem add_left (hf : Admissible f) (hg : Admissible g) (hu : Admissible u) :
    collision (f+g) u =ᵐ[phaseVolume] collision f u + collision g u := by
  rw [EventuallyEq,Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (measurable_collision (hf.add hg).measurable hu.measurable)
    ((measurable_collision hf.measurable hu.measurable).add
      (measurable_collision hg.measurable hu.measurable)))]
  filter_upwards [hf.square,hg.square,hu.square] with x hx hy hz
  filter_upwards [integrable_term hx hz,integrable_term hy hz] with v ha hb
  simp only [Pi.add_apply,collision,Γ]
  rw [← integral_add ha hb]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [gammaTerm,QplusTerm,atX,Pi.add_apply]
  ring

/-- Homogeneity holds pointwise. -/
theorem smul_left (f g : Phase → ℝ) (c : ℝ) :
    collision (c • f) g = c • collision f g := by
  funext z
  simp only [Pi.smul_apply,smul_eq_mul,collision,Γ,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [gammaTerm,QplusTerm,atX,Pi.smul_apply,smul_eq_mul]
  ring

/-- Consequence for the spatially constant Maxwellian factor. -/
theorem linear_congr (hf : Admissible f) (hg : Admissible g) (he : f =ᵐ[phaseVolume] g) :
    linear f =ᵐ[phaseVolume] linear g :=
  equilibrium.congr hf equilibrium hg EventuallyEq.rfl he

/-- Almost-everywhere linearity of the linearised velocity collision operator. -/
theorem linear_add (hf : Admissible f) (hg : Admissible g) :
    linear (f+g) =ᵐ[phaseVolume] linear f + linear g := by
  unfold linear
  rw [Core.comm,Core.comm _ f,Core.comm _ g]
  exact hf.add_left hg equilibrium

/-- Homogeneity of the linearised velocity collision operator. -/
theorem linear_smul (f : Phase → ℝ) (c : ℝ) : linear (c • f) = c • linear f := by
  unfold linear
  rw [Core.comm,smul_left,Core.comm]

end Admissible

end BoltzmannBlowup.Fluid.H2
