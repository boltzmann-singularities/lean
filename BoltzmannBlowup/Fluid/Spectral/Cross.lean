module

public import BoltzmannBlowup.Fluid.Spectral.Basic
public import BoltzmannBlowup.Fluid.Energy.Absorption
public import BoltzmannBlowup.Collision.GainSymmetry

/-!
# Expansion of the Maxwell collision form

For Remark 4 after `sec:conclude`, both incoming and outgoing
particle pairs have Lebesgue law. By particle symmetry, all four
mixed products of the linearised densities have the same integral.
We choose the mixed product involving the outgoing partner to use
the radial formula for that variable.
The main declarations are `cross` and `mixed`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Spectral

open Energy (beforePair afterPair collisionVolume before_preserving after_preserving
  preserved_integral swapPair swap_preserving after_swap)
open Expansion (memLp_sqrtM)

/-- The incoming factor that carries the test fluctuation. -/
def incoming (f : Vel → ℝ) (p : Vel × CollisionSpace) : ℝ :=
  f p.1 * sqrtM p.2.1

/-- The outgoing factor with the fluctuation in the second slot. -/
def outgoing (f : Vel → ℝ) (p : Vel × CollisionSpace) : ℝ :=
  sqrtM (afterPair p).1 * f (afterPair p).2

/-- The mixed term in the linearised collision form. -/
def cross (f : Vel → ℝ) : ℝ :=
  ∫ p, incoming f p * outgoing f p ∂collisionVolume

variable {f : Vel → ℝ}

/-- Input measurability for the mixed term. -/
theorem incoming_meas (hm : Measurable f) : Measurable (incoming f) :=
  (hm.comp measurable_fst).mul (continuous_sqrtM.measurable.comp
    (measurable_fst.comp measurable_snd))

/-- Output measurability for the mixed term. -/
theorem outgoing_meas (hm : Measurable f) : Measurable (outgoing f) :=
  (continuous_sqrtM.measurable.comp (measurable_fst.comp after_preserving.measurable)).mul
    (hm.comp (measurable_snd.comp after_preserving.measurable))

/-- Input L² bound. -/
theorem incoming_memLp (hf : MemLp f 2 volume) : MemLp (incoming f) 2 collisionVolume :=
  (tensor_memLp hf memLp_sqrtM).comp_measurePreserving before_preserving

/-- Output L² bound. -/
theorem outgoing_memLp (hf : MemLp f 2 volume) : MemLp (outgoing f) 2 collisionVolume :=
  (tensor_memLp memLp_sqrtM hf).comp_measurePreserving after_preserving

/-- The mixed term is absolutely integrable. -/
theorem cross_int (hf : MemLp f 2 volume) :
    Integrable (fun p => incoming f p * outgoing f p) collisionVolume :=
  (incoming_memLp hf).integrable_mul (outgoing_memLp hf)

/-- Reverse the scattering direction at fixed incoming velocities. -/
private def turn (p : Vel × CollisionSpace) : Vel × CollisionSpace := (p.1,p.2.1,-p.2.2)

private theorem turn_preserving : MeasurePreserving turn collisionVolume collisionVolume :=
  (MeasurePreserving.id (volume : Measure Vel)).prod
    ((MeasurePreserving.id (volume : Measure Vel)).prod measurePreserving_scattering_neg)

private theorem outgoing_turn (f : Vel → ℝ) (p : Vel × CollisionSpace) :
    outgoing f (turn p) = f (afterPair p).1 * sqrtM (afterPair p).2 := by
  simp only [turn,outgoing,afterPair,coe_neg_sphere,postV,postW,smul_neg,sub_eq_add_neg,neg_neg]
  rw [mul_comm]

private theorem first_mixed (hm : Measurable f) (hf : MemLp f 2 volume) :
    (∫ p, incoming f p * sum f (afterPair p) ∂collisionVolume) = 2 * cross f := by
  let H (p : Vel × CollisionSpace) := incoming f p * outgoing f p
  have hp : Measurable H := (incoming_meas hm).mul (outgoing_meas hm)
  have hi : Integrable H collisionVolume := cross_int hf
  have he (p : Vel × CollisionSpace) :
      incoming f p * sum f (afterPair p) = (H ∘ turn) p + H p := by
    dsimp only [H, Function.comp_apply]
    rw [outgoing_turn,sum,mul_add]
    rfl
  simp_rw [he]
  rw [integral_add (turn_preserving.integrable_comp_of_integrable hi) hi,two_mul]
  exact congrArg (· + cross f) (preserved_integral turn_preserving hp)

/-- The four terms obtained by expanding the two linearised densities
are equal after integration. -/
theorem mixed (hm : Measurable f) (hf : MemLp f 2 volume) :
    (∫ p, sum f (beforePair p) * sum f (afterPair p) ∂collisionVolume) = 4 * cross f := by
  let H (p : Vel × CollisionSpace) := incoming f p * sum f (afterPair p)
  have hs : Measurable (sum f) := by
    have := continuous_sqrtM.measurable
    unfold sum
    fun_prop
  have hp : Measurable H := (incoming_meas hm).mul (hs.comp after_preserving.measurable)
  have hi : Integrable H collisionVolume :=
    (incoming_memLp hf).integrable_mul ((sum_memLp hf).comp_measurePreserving after_preserving)
  have he (p : Vel × CollisionSpace) :
      sum f (beforePair p) * sum f (afterPair p) = H p + (H ∘ swapPair) p := by
    simp only [H,Function.comp_apply,after_swap]
    simp only [sum,beforePair,incoming,swapPair]
    ring
  simp_rw [he]
  rw [integral_add hi (swap_preserving.integrable_comp_of_integrable hi)]
  have h₁ : (∫ p, H p ∂collisionVolume) = 2 * cross f := first_mixed hm hf
  have h₂ : (∫ p, (H ∘ swapPair) p ∂collisionVolume) = 2 * cross f :=
    (preserved_integral swap_preserving hp).trans h₁
  rw [h₁,h₂]
  ring

end BoltzmannBlowup.Fluid.Spectral
