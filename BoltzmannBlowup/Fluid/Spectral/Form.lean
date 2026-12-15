module

public import BoltzmannBlowup.Fluid.Spectral.Cross

/-!
# The identity and compact part of the collision form

For the spectral estimate of Remark 4 after `sec:conclude`, expansion
of the collision energy leaves the velocity norm, a nonnegative
mass correction and the mixed term. The latter will be shown to
be continuous on bounded weakly converging sequences.
The main declaration is `dirichlet_eq`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Spectral

open Energy (beforePair afterPair collisionVolume before_preserving after_preserving
  preserved_integral)
open Expansion (memLp_sqrtM)

variable {f : Vel → ℝ}

/-- Squared norm of the incoming tensor. -/
theorem incoming_energy (hm : Measurable f) :
    (∫ p, incoming f p ^ 2 ∂collisionVolume) = ∫ v, f v ^ 2 := by
  let F (q : Vel × Vel) := f q.1 ^ 2 * M q.2
  have hF : Measurable F := (hm.comp measurable_fst).pow_const 2 |>.mul
    (continuous_M.measurable.comp measurable_snd)
  simp only [incoming,mul_pow,sqrtM_sq]
  refine (preserved_integral before_preserving hF).trans ?_
  unfold F
  rw [integral_prod_mul (fun v => f v ^ 2) M, integral_M, mul_one]

/-- Squared norm of the outgoing tensor. -/
theorem outgoing_energy (hm : Measurable f) :
    (∫ p, outgoing f p ^ 2 ∂collisionVolume) = ∫ v, f v ^ 2 := by
  let F (q : Vel × Vel) := M q.1 * f q.2 ^ 2
  have hF : Measurable F := (continuous_M.measurable.comp measurable_fst).mul
    ((hm.comp measurable_snd).pow_const 2)
  simp only [outgoing,mul_pow,sqrtM_sq]
  refine (preserved_integral after_preserving hF).trans ?_
  unfold F
  rw [integral_prod_mul M (fun v => f v ^ 2), integral_M, one_mul]

/-- Squared norm of the sum of the two linearised factors. -/
theorem sum_energy (hf : MemLp f 2 volume) :
    (∫ q, sum f q ^ 2 ∂volume.prod volume) =
      2 * (∫ v, f v ^ 2) + 2 * (∫ v, sqrtM v * f v) ^ 2 := by
  have he (q : Vel × Vel) : sum f q ^ 2 =
      (f q.1 ^ 2 * M q.2 + M q.1 * f q.2 ^ 2) +
        2 * ((sqrtM q.1 * f q.1) * (sqrtM q.2 * f q.2)) := by
    simp only [sum,← sqrtM_sq]
    ring
  have hi := hf.integrable_sq.mul_prod integrable_M
  have hj := integrable_M.mul_prod hf.integrable_sq
  have hk : Integrable (fun v => sqrtM v * f v) := memLp_sqrtM.integrable_mul hf
  have hl : Integrable (fun q : Vel × Vel => f q.1 ^ 2 * M q.2 + M q.1 * f q.2 ^ 2)
      (volume.prod volume) := hi.add hj
  simp_rw [he]
  rw [integral_add hl ((hk.mul_prod hk).const_mul 2), integral_add hi hj,
    integral_const_mul,integral_prod_mul (fun v => f v ^ 2) M,
    integral_prod_mul M (fun v => f v ^ 2),integral_M,
    integral_prod_mul (fun v => sqrtM v * f v) (fun v => sqrtM v * f v)]
  ring

/-- The Maxwell collision form as identity, mass, and mixed terms. -/
theorem dirichlet_eq (hm : Measurable f) (hf : MemLp f 2 volume) :
    dirichlet f =
      4 * (∫ v, f v ^ 2) + 4 * (∫ v, sqrtM v * f v) ^ 2 - 8 * cross f := by
  let U := sum f ∘ beforePair
  let V := sum f ∘ afterPair
  have hu : MemLp U 2 collisionVolume := (sum_memLp hf).comp_measurePreserving before_preserving
  have hv : MemLp V 2 collisionVolume := (sum_memLp hf).comp_measurePreserving after_preserving
  have hs : Measurable (fun q => sum f q ^ 2) := by
    have := continuous_sqrtM.measurable
    unfold sum
    fun_prop
  have hi : Integrable (fun p => U p ^ 2 + V p ^ 2) collisionVolume :=
    hu.integrable_sq.add hv.integrable_sq
  have hj : Integrable (fun p => U p * V p) collisionVolume := hu.integrable_mul hv
  have he (p : Vel × CollisionSpace) :
      jump f p ^ 2 = (U p ^ 2 + V p ^ 2) - 2 * (U p * V p) := by
    change (V p - U p) ^ 2 = _
    ring
  simp only [dirichlet,he]
  rw [integral_sub hi (hj.const_mul _), integral_add hu.integrable_sq hv.integrable_sq,
    integral_const_mul]
  simp only [U,V,Function.comp_apply]
  rw [preserved_integral before_preserving hs, preserved_integral after_preserving hs,
    sum_energy hf,mixed hm hf]
  ring

end BoltzmannBlowup.Fluid.Spectral
