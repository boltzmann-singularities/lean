module

public import Landau.Conservation.Divergence
public import Landau.Conservation.Pair

/-!
# Conservation at positive regularisation scale

Section 4.1, weak form of the collision contribution in (1.1)
(`eq:Landau`). We integrate the divergence in the first velocity, then
exchange velocities to show that the remaining weak term vanishes.
`Slice.weak_identity` gives an identity of absolutely convergent
integrals before passing to the singular limit.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Landau.Conservation

/-- Diffusion against a collision invariant, before evaluating the
convolution in the second velocity. -/
def diffusionIntegrand (k : Fin 3 → Fin 3 → Vel → ℝ) (p : Invariant) (h : Vel → ℝ)
    (z : Vel × Vel) : ℝ :=
  ∑ i, ∑ j, pairWeight (k i j) (fun v => p.test v * second h i j v) h z

/-- Source against a collision invariant, before evaluating the
convolution in the second velocity. -/
def sourceIntegrand (δ : ℝ) (p : Invariant) (h : Vel → ℝ) : Vel × Vel → ℝ :=
  pairWeight (source δ) (fun v => p.test v * h v) h

/-- Weak form of the regularised collision integrand. -/
def weakIntegrand (δ : ℝ) (p : Invariant) (h : Vel → ℝ) (z : Vel × Vel) : ℝ :=
  weakCoeff δ p z.1 z.2 * h z.1 * h z.2

private theorem expand_weak (δ : ℝ) (p : Invariant) (h : Vel → ℝ) :
    weakIntegrand δ p h =
      fun z => p.curvature * (∑ i, pairWeight (reg δ i i) h h z) +
        2 * (∑ i, pairWeight (drift δ i) (fun v => p.grad i v * h v) h z) := by
  funext z
  simp only [weakIntegrand, weakCoeff, pairWeight, add_mul, mul_assoc, Finset.sum_mul]

private theorem expand_diffusion (δ : ℝ) (p : Invariant) (h : Vel → ℝ) (v w : Vel) :
    diffusionIntegrand (reg δ) p h (v, w) = p.test v * regHess δ h v w * h w := by
  simp only [diffusionIntegrand, regHess, pairWeight, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- Swapping velocities negates the weak form. -/
theorem integral_weak_zero (δ : ℝ) (p : Invariant) (h : Vel → ℝ) :
    (∫ z, weakIntegrand δ p h z ∂volume.prod volume) = 0 := by
  have he : (fun z : Vel × Vel => weakIntegrand δ p h z.swap) =
      (fun z => -weakIntegrand δ p h z) := by
    funext z
    obtain ⟨v, w⟩ := z
    have hc := eq_neg_of_add_eq_zero_left (weakCoeff_cancel δ p w v)
    simp only [weakIntegrand, Prod.swap_prod_mk, hc]
    ring
  have hs := integral_prod_swap (μ := volume) (ν := volume) (weakIntegrand δ p h)
  rw [he, integral_neg] at hs
  linarith

namespace Slice

variable {h : Vel → ℝ} {δ : ℝ} (hh : Slice h)
include hh

/-- Absolute convergence of the regularised diffusion integral. -/
theorem integrable_diffusion (hδ : 0 < δ) (p : Invariant) :
    Integrable (diffusionIntegrand (reg δ) p h) (volume.prod volume) := by
  unfold diffusionIntegrand
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_pairWeight (bounded_reg hδ i j) ((hh.second i j).test p) hh.value.decays

/-- Absolute convergence of the regularised source integral. -/
theorem integrable_source (hδ : 0 < δ) (p : Invariant) :
    Integrable (sourceIntegrand δ p h) (volume.prod volume) :=
  integrable_pairWeight (bounded_source hδ) (hh.value.test p) hh.value.decays

/-- Absolute convergence of the regularised weak form integral. -/
theorem integrable_weak (hδ : 0 < δ) (p : Invariant) :
    Integrable (weakIntegrand δ p h) (volume.prod volume) := by
  rw [expand_weak]
  have h₁ (i : Fin 3) := integrable_pairWeight (bounded_reg hδ i i) hh.value.decays hh.value.decays
  have h₂ (i : Fin 3) :=
    integrable_pairWeight (bounded_drift hδ i) (hh.value.grad p i) hh.value.decays
  exact ((integrable_finsetSum Finset.univ fun i _ => h₁ i).const_mul p.curvature).add
    ((integrable_finsetSum Finset.univ fun i _ => h₂ i).const_mul 2)

/-- Exact conservation against each invariant for every positive
regularisation scale. -/
theorem weak_identity (hδ : 0 < δ) (p : Invariant) :
    (∫ z, diffusionIntegrand (reg δ) p h z ∂volume.prod volume) +
      (∫ z, sourceIntegrand δ p h z ∂volume.prod volume) = 0 := by
  have ha := hh.integrable_diffusion hδ p
  have hb := hh.integrable_source hδ p
  have hc := hh.integrable_weak hδ p
  have hab : Integrable (fun z => diffusionIntegrand (reg δ) p h z + sourceIntegrand δ p h z)
      (volume.prod volume) := ha.add hb
  rw [← integral_weak_zero δ p h, ← sub_eq_zero, ← integral_add ha hb, ← integral_sub hab hc,
    integral_prod_symm _ (show Integrable (fun z => diffusionIntegrand (reg δ) p h z +
      sourceIntegrand δ p h z - weakIntegrand δ p h z) (volume.prod volume) from hab.sub hc)]
  have he (v w : Vel) :
      (diffusionIntegrand (reg δ) p h (v, w) + sourceIntegrand δ p h (v, w)) -
        weakIntegrand δ p h (v, w) = (∑ i, dFlux δ p h w i v) * h w := by
    rw [expand_diffusion, divergence_eq hδ]
    simp only [weakIntegrand, sourceIntegrand, pairWeight, sub_mul, add_mul]
  simp only [he, integral_mul_const, hh.integral_divergence_zero hδ, zero_mul, integral_zero]

end Slice
end Landau.Conservation
