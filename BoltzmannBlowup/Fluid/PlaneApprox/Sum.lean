module

public import BoltzmannBlowup.Fluid.PlaneApprox.Basic

/-!
# Finite sums of admissible prescribed fields

In (3.3), `eq:net`, the finite mixtures arising from the time partition
are formed before the final plane lift. The lemma `Admissible.sum`
shows that the joint transform of the sum still satisfies the hypotheses
of (3.1), `eq:lift`. Possible cancellations only reduce the support.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology Real RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.PlaneApprox

open JointLift

variable {U V : Field}

private theorem integrable_phase (h : Integrable (Function.uncurry U)) (i : Fin 3)
    (p : Space) : Integrable (fun q : Space =>
      Complex.exp ((-phase q p : ℝ) * Complex.I) * coordinate U i q) := by
  let L := Complex.ofRealCLM.comp (EuclideanSpace.proj i : Vel →L[ℝ] ℝ)
  have hc : Integrable (coordinate U i) := L.integrable_comp h
  have he : Continuous (fun q : Space => Complex.exp ((-phase q p : ℝ) * Complex.I)) := by
    unfold phase
    fun_prop
  refine hc.norm.mono' (he.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    (.of_forall fun q => ?_)
  simp [Complex.norm_exp]

/-- Linearity of the unnormalised transform for integrable fields. -/
theorem paper_add (h : Integrable (Function.uncurry U))
    (g : Integrable (Function.uncurry V)) (i : Fin 3) :
    paperTransform (U + V) i = paperTransform U i + paperTransform V i := by
  funext p
  rw [Pi.add_apply,paperTransform,paperTransform,paperTransform,
    ← integral_add (integrable_phase h i p) (integrable_phase g i p)]
  simp only [coordinate,Pi.add_apply,PiLp.add_apply,Complex.ofReal_add,mul_add]

/-- The spatial slices lie in the homogeneous space. -/
theorem Admissible.mem (h : Admissible U) (s : ℝ) : MemX (U s) := by
  obtain ⟨P,_,rfl⟩ := h.packet
  exact P.U_mem s

/-- The zero field supplies the empty mixture. -/
theorem Admissible.zero : Admissible 0 := by
  have hz (i : Fin 3) : paperTransform 0 i = 0 := by
    funext p
    simp [paperTransform,coordinate]
  refine ⟨continuous_const,integrable_zero _ _ _,?_,?_,?_,?_⟩
  · intro t x
    simp [spatialDerivative]
  · intro i
    rw [hz]
    exact contDiff_const
  · intro i
    rw [hz]
    exact HasCompactSupport.zero
  · simp [hz]

/-- Adding two admissible fields preserves the Fourier support conditions
and the divergence constraint on each spatial slice. -/
theorem Admissible.add (h : Admissible U) (g : Admissible V) : Admissible (U + V) := by
  have he := paper_add h.integrable g.integrable
  refine ⟨h.continuous.add g.continuous,h.integrable.add g.integrable,?_,?_,?_,?_⟩
  · intro t x
    change (∑ i, spatialDerivative i (U t + V t) x i) = 0
    simp only [spatialDerivative_add _ (h.mem t).differentiable (g.mem t).differentiable,
      Pi.add_apply,PiLp.add_apply,Finset.sum_add_distrib,h.solenoidal t x,g.solenoidal t x,
      add_zero]
  · intro i
    rw [he]
    exact (h.smooth i).add (g.smooth i)
  · intro i
    rw [he]
    exact (h.compact i).add (g.compact i)
  · intro i p hp
    rw [he] at hp
    exact (tsupport_add (paperTransform U i) (paperTransform V i) hp).elim
      (h.away i p) (g.away i p)

/-- Every finite mixture of admissible fields can be used in (3.1). -/
theorem Admissible.sum {ι : Type} (s : Finset ι) (f : ι → Field)
    (hf : ∀ i, Admissible (f i)) : Admissible (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Admissible.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i).add ih

end BoltzmannBlowup.Fluid.PlaneApprox
