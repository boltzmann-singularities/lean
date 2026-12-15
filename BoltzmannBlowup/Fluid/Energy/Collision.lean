module

public import BoltzmannBlowup.Conservation.Exchange
public import BoltzmannBlowup.Fluid.Energy.Squares
public import BoltzmannBlowup.Fluid.Expansion.Gaussian

/-!
# Collision geometry in velocity L²

For the estimate in §2, `sec:regular`, the incoming and outgoing pairs
give the same joint measure. The collision term is the integral of a
difference of symmetric tensors, against the L² unit vector `sqrtM`.
The contraction estimate `SquareBound.gamma` follows directly.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BoltzmannBlowup.Fluid.Energy

open BoltzmannBlowup.Fluid.Regular

/-- Measure on the two velocities and the deflection angle. -/
abbrev collisionVolume : Measure (Vel × CollisionSpace) := volume.prod collisionMeasure

/-- Incoming velocity pair. -/
def beforePair (p : Vel × CollisionSpace) : Vel × Vel := (p.1, p.2.1)

/-- Outgoing velocity pair. -/
def afterPair (p : Vel × CollisionSpace) : Vel × Vel :=
  (postV p.1 p.2.1 p.2.2.val, postW p.1 p.2.1 p.2.2.val)

/-- Swap the incoming velocities while retaining the angle. -/
def swapPair (p : Vel × CollisionSpace) : Vel × CollisionSpace := (p.2.1, p.1, p.2.2)

/-- The incoming distribution is product Lebesgue measure. -/
theorem before_preserving : MeasurePreserving beforePair collisionVolume (volume.prod volume) :=
  (measurePreserving_fst (ν := scattering)).comp
    (measurePreserving_prodAssoc (volume : Measure Vel) (volume : Measure Vel) scattering).symm

/-- Conservation of the distribution of velocity pairs, with no
assumption on the incoming test weight. -/
theorem after_preserving : MeasurePreserving afterPair collisionVolume (volume.prod volume) := by
  have hm : Measurable afterPair := by unfold afterPair postV postW; fun_prop
  have hp := measurePreserving_prodAssoc (volume : Measure Vel) (volume : Measure Vel) scattering
  refine ⟨hm, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  rw [lintegral_map hF hm]
  have h := hp.lintegral_comp (hF.comp hm)
  exact h.symm.trans ((lintegral_prod (μ := volume.prod volume) (ν := scattering)
    _ ((hF.comp hm).comp hp.measurable).aemeasurable).trans (lintegral_collision_exchange hF))

/-- Swapping incoming velocities does not change the measure. -/
theorem swap_preserving : MeasurePreserving swapPair collisionVolume collisionVolume := by
  have hp := measurePreserving_prodAssoc (volume : Measure Vel) (volume : Measure Vel) scattering
  have hs : MeasurePreserving (@Prod.swap Vel Vel) (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap
  exact hp.comp ((hs.prod (MeasurePreserving.id scattering)).comp hp.symm)

/-- A swap of the inputs leaves the outgoing pair unchanged. -/
theorem after_swap (p : Vel × CollisionSpace) : afterPair (swapPair p) = afterPair p := by
  simp only [afterPair, swapPair, postV, postW, add_comm p.2.1 p.1, norm_sub_rev p.2.1 p.1]

/-- The symmetric tensor attached to two velocity functions. -/
def symTensor (f g : Vel → ℝ) (p : Vel × Vel) : ℝ :=
  (f p.1 * g p.2 + g p.1 * f p.2) / 2

/-- Collision difference evaluated on the velocity pair. -/
def jump (f g : Vel → ℝ) (p : Vel × CollisionSpace) : ℝ :=
  symTensor f g (afterPair p) - symTensor f g (beforePair p)

/-- The jump is symmetric in the incoming velocities. -/
theorem jump_swap (f g : Vel → ℝ) (p : Vel × CollisionSpace) :
    jump f g (swapPair p) = jump f g p := by
  rw [jump, jump, after_swap]
  simp only [beforePair, swapPair, symTensor]
  ring

/-- The Maxwellian square root is an L² unit vector. -/
theorem unit_sqrtM : SquareBound volume sqrtM 1 := by
  refine ⟨continuous_sqrtM.measurable, ?_, ?_⟩
  · simpa only [sqrtM_sq] using (show Integrable (fun v => M v) from integrable_M)
  · simp only [sqrtM_sq, integral_M, le_refl]

/-- The same bound for the partner variable with scattering angle. -/
theorem unit_partner :
    SquareBound collisionMeasure (fun p : CollisionSpace => sqrtM p.1) 1 :=
  unit_sqrtM.comp (measurePreserving_fst (ν := scattering))

namespace SquareBound

variable {f g : Vel → ℝ} {A B : ℝ}

/-- Estimate on the symmetric tensor. -/
theorem symm_tensor (hf : SquareBound volume f A) (hg : SquareBound volume g B) :
    SquareBound (volume.prod volume) (symTensor f g) (A * B) :=
  (hf.tensor hg).average ((hg.tensor hf).widen (mul_comm B A).le)

/-- L² control of the collision difference. -/
theorem difference (hf : SquareBound volume f A) (hg : SquareBound volume g B) :
    SquareBound collisionVolume (jump f g) (4 * (A * B)) := by
  have h := hf.symm_tensor hg
  exact ((h.comp after_preserving).sub (h.comp before_preserving)).widen (by linarith)

/-- The bilinear collision operator is bounded on velocity L². -/
theorem gamma (hf : SquareBound volume f A) (hg : SquareBound volume g B) :
    SquareBound volume (Γ f g) (4 * (A * B)) :=
  unit_partner.project (hf.difference hg)

end SquareBound

end BoltzmannBlowup.Fluid.Energy
