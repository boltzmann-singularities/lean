module

public import Landau.Conservation.EntropySquare

/-!
# Local entropy dissipation for a velocity slice

Section 4.1, identity obtained by testing (1.1) (`eq:Landau`) with
1 + log h. The mass of the double divergence and the mixed terms of the
quadratic form combine to give the full reaction contribution. No
differentiation under the singular kernel is assumed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real

namespace Landau.Conservation

private def testedDiffusion (h : Vel → ℝ) (v : Vel) : ℝ :=
  ∑ i, ∑ j, collisionMatrix h v i j * entropyHess h i j v

private def testedReaction (h : Vel → ℝ) (v : Vel) : ℝ :=
  8 * π * (h v * h v + entropyValue h v * h v)

private theorem tested_collision_eq (h : Vel → ℝ) :
    (fun v => (1 + log (h v)) * collision h v) =
      fun v => testedDiffusion h v + testedReaction h v := by
  funext v
  rw [collision, mul_add]
  congr 1
  · simp only [testedDiffusion, entropyHess, multiplier, second, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · unfold testedReaction entropyValue
    ring

namespace EntropySlice

variable {h : Vel → ℝ} (hh : EntropySlice h)
include hh

private theorem integrable_testedDiffusion : Integrable (testedDiffusion h) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_matrix_mul i j (hh.entropyHess_decay i j) hh.value.decays

private theorem integral_testedDiffusion :
    (∫ v, testedDiffusion h v) = ∑ i, ∑ j, pairing i j (entropyHess h i j) h := by
  have hi (i j : Fin 3) :=
    integrable_matrix_mul i j (hh.entropyHess_decay i j) hh.value.decays
  unfold testedDiffusion
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun j _ =>
    (pairing_matrix i j (hh.entropyHess_decay i j) hh.value.decays).symm

private theorem integrable_mass_sq : Integrable (fun v => h v * h v) :=
  (hh.value.decays.coeff_mul hh.value.decays.bounded).integrable

private theorem integrable_entropy_mul : Integrable (fun v => entropyValue h v * h v) :=
  (hh.value.decays.coeff_mul hh.field_entropy.value.bounded).integrable

private theorem integrable_testedReaction : Integrable (testedReaction h) :=
  (hh.integrable_mass_sq.add hh.integrable_entropy_mul).const_mul (8 * π)

private theorem integral_testedReaction :
    (∫ v, testedReaction h v) =
      8 * π * ((∫ v, h v * h v) + ∫ v, entropyValue h v * h v) := by
  unfold testedReaction
  rw [integral_const_mul, integral_add hh.integrable_mass_sq hh.integrable_entropy_mul]

/-- The logarithmically tested collision term is absolutely integrable. -/
theorem integrable_collision_entropy :
    Integrable (fun v => (1 + log (h v)) * collision h v) := by
  rw [tested_collision_eq]
  exact hh.integrable_testedDiffusion.add hh.integrable_testedReaction

/-- The local dissipation identity in §4.1, with symmetry factor 1/2. -/
theorem collision_entropy :
    (∫ v, (1 + log (h v)) * collision h v) =
      -((∫ z, entropyPair h z ∂volume.prod volume) / 2) := by
  rw [tested_collision_eq, integral_add hh.integrable_testedDiffusion hh.integrable_testedReaction,
    hh.integral_testedDiffusion, hh.integral_testedReaction, hh.half_pair_expansion]
  linarith only [hh.paired_entropy]

end EntropySlice
end Landau.Conservation
