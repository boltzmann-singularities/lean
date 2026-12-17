module

public import Landau.Conservation.EntropyField

/-!
# Symmetrisation of the entropy production

Section 4.1, entropy identity. The square of the difference of the
logarithmic gradients is a sum of a one-sided expression and its
velocity exchange. Every term is integrable on the product. This gives
the symmetry factor 1/2 in the entropy formula.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Landau.Conservation

/-- One half before symmetrisation of the entropy production. -/
def production (h : Vel → ℝ) (z : Vel × Vel) : ℝ :=
  ∑ i, ∑ j, (pairWeight (entry i j) (diagonal h i j) h z -
    pairWeight (entry i j) (first h j) (first h i) z)

namespace EntropySlice

variable {h : Vel → ℝ} (hh : EntropySlice h)
include hh

/-- The logarithmic gradient times the density gives the ordinary gradient. -/
theorem first_eq (i : Fin 3) (v : Vel) : first h i v = logVelocity h v i * h v :=
  (div_mul_cancel₀ _ (hh.pos v).ne').symm

/-- Exact pointwise expansion of the symmetric quadratic form. -/
theorem entropyPair_eq (z : Vel × Vel) : entropyPair h z = production h z + production h z.swap := by
  simp only [entropyPair, form, PiLp.sub_apply, production, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [pairWeight, diagonal, entry, Prod.fst_swap, Prod.snd_swap, hh.first_eq]
  rw [K_sub_swap z.2 z.1]
  ring

private theorem integrable_piece (i j : Fin 3) :
    Integrable (fun z => pairWeight (entry i j) (diagonal h i j) h z -
      pairWeight (entry i j) (first h j) (first h i) z) (volume.prod volume) :=
  (integrable_pairK i j (hh.diagonal_decay i j) hh.value.decays).sub
    (integrable_pairK i j (hh.first j).decays (hh.first i).decays)

/-- Integrability of the unsymmetrised entropy production. -/
theorem integrable_production : Integrable (production h) (volume.prod volume) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hh.integrable_piece i j

private theorem integrable_production_swap :
    Integrable (fun z : Vel × Vel => production h z.swap) (volume.prod volume) :=
  Measure.measurePreserving_swap.integrable_comp_of_integrable hh.integrable_production

/-- Absolute convergence of the entropy production for each velocity slice. -/
theorem integrable_pair : Integrable (entropyPair h) (volume.prod volume) := by
  rw [show entropyPair h = fun z => production h z + production h z.swap from
    funext hh.entropyPair_eq]
  exact hh.integrable_production.add hh.integrable_production_swap

/-- The integral of the two exchanged contributions is twice the first. -/
theorem half_pair_eq : (∫ z, entropyPair h z ∂volume.prod volume) / 2 =
    ∫ z, production h z ∂volume.prod volume := by
  simp only [hh.entropyPair_eq]
  rw [integral_add hh.integrable_production hh.integrable_production_swap, integral_prod_swap]
  ring

/-- Expanded formula for the half integral of the entropy production. -/
theorem half_pair_expansion : (∫ z, entropyPair h z ∂volume.prod volume) / 2 =
    (∑ i, ∑ j, pairing i j (diagonal h i j) h) - 8 * Real.pi * (∫ v, h v * h v) := by
  rw [hh.half_pair_eq, ← hh.toSlice.paired_cross]
  unfold production
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hh.integrable_piece i j)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hh.integrable_piece i j), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_sub (integrable_pairK i j (hh.diagonal_decay i j) hh.value.decays)
    (integrable_pairK i j (hh.first j).decays (hh.first i).decays)

end EntropySlice
end Landau.Conservation
