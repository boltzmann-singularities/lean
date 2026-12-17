module

public import Landau.Conservation.Distribution
public import Landau.Conservation.Diffusion

/-!
# Pairing a Coulomb kernel entry with two decaying functions

Section 4.1, entropy identity. The same integral may be evaluated by
first integrating the convolution partner, by applying the distributional
kernel identities, or by differentiating in the simultaneous translation
of the two velocities. Here we establish absolute convergence and the
first two of these formulas.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Landau.Conservation

/-- Coulomb interaction between two velocity functions. -/
def pairing (i j : Fin 3) (f g : Vel → ℝ) : ℝ :=
  ∫ z, pairWeight (entry i j) f g z ∂volume.prod volume

variable {f g h : Vel → ℝ}

/-- Absolute convergence of the integral defining the Coulomb pairing. -/
theorem integrable_pairK (i j : Fin 3) (hf : Decays f) (hg : Decays g) :
    Integrable (pairWeight (entry i j) f g) (volume.prod volume) := by
  refine (integrable_pairMajorant hf hg).mono'
    (measurable_pairWeight (measurable_K i j) hf.continuous.measurable
      hg.continuous.measurable).aestronglyMeasurable (.of_forall fun z => ?_)
  exact norm_pairWeight_le (fun u => abs_K_le_inv u i j) _ _ z

/-- The pairing is symmetric in its two spatial inputs. -/
theorem pairing_swap (i j : Fin 3) (f g : Vel → ℝ) : pairing i j f g = pairing i j g f := by
  unfold pairing
  rw [← integral_prod_swap (pairWeight (entry i j) f g)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [pairWeight, entry, Prod.fst_swap, Prod.snd_swap]
  rw [K_sub_swap, mul_right_comm]

/-- Linearity in the first argument. -/
theorem pairing_add (i j : Fin 3) (hf : Decays f) (hg : Decays g) (hh : Decays h) :
    pairing i j (fun v => f v + g v) h = pairing i j f h + pairing i j g h := by
  unfold pairing
  rw [← integral_add (integrable_pairK i j hf hh) (integrable_pairK i j hg hh)]
  simp only [pairWeight, mul_add, add_mul]

private theorem integral_first (i j : Fin 3) (f g : Vel → ℝ) (w : Vel) :
    (∫ v, pairWeight (entry i j) f g (v, w)) =
      (∫ v, K (v - w) i j * f v) * g w := by
  simp only [pairWeight, entry, integral_mul_const]

/-- Absolute convergence after integrating in the first variable. -/
theorem integrable_inner_pairing (i j : Fin 3) (hf : Decays f) (hg : Decays g) :
    Integrable (fun w => (∫ v, K (v - w) i j * f v) * g w) :=
  (integrable_pairK i j hf hg).integral_prod_right.congr
    (.of_forall (integral_first i j f g))

/-- Evaluating the first integral gives a convolution in the partner variable. -/
theorem pairing_eq (i j : Fin 3) (hf : Decays f) (hg : Decays g) :
    pairing i j f g = ∫ w, (∫ v, K (v - w) i j * f v) * g w := by
  rw [pairing, integral_prod_symm _ (integrable_pairK i j hf hg)]
  simp only [integral_first]

/-- The collision matrix tested against a decaying function is integrable. -/
theorem integrable_matrix_mul (i j : Fin 3) (hf : Decays f) (hg : Decays g) :
    Integrable (fun v => collisionMatrix g v i j * f v) := by
  refine (integrable_inner_pairing i j hg hf).congr (.of_forall fun v => ?_)
  simp only [collisionMatrix, Matrix.of_apply]
  congr 1
  exact integral_congr_ae (.of_forall fun w => congrArg (· * g w) (K_sub_swap w v i j))

/-- Integrating the second variable gives the actual collision matrix. -/
theorem pairing_matrix (i j : Fin 3) (hf : Decays f) (hg : Decays g) :
    pairing i j f g = ∫ v, collisionMatrix g v i j * f v := by
  rw [pairing_swap, pairing_eq i j hg hf]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [collisionMatrix, Matrix.of_apply]
  congr 1
  exact integral_congr_ae (.of_forall fun w => congrArg (· * g w) (K_sub_swap w v i j))

/-- Pairing the distributional double divergence with two fields produces
their diagonal product with the Coulomb reaction coefficient. -/
theorem Field.paired_div_div_K {df : Fin 3 → Vel → ℝ} {ddf : Fin 3 → Fin 3 → Vel → ℝ}
    (hf : Field f df) (hd : ∀ j, Field (df j) (fun i => ddf i j)) (hg : Decays g) :
    ∑ i, ∑ j, pairing i j (ddf i j) g = -(8 * Real.pi * ∫ w, f w * g w) := by
  have he (i j : Fin 3) := pairing_eq i j ((hd j).grad i) hg
  have hi (i j : Fin 3) := integrable_inner_pairing i j ((hd j).grad i) hg
  simp only [he]
  have he' (i : Fin 3) := integral_finsetSum Finset.univ (fun j _ => hi i j)
  simp only [← he']
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp only [← Finset.sum_mul, hf.div_div_K hd, neg_mul, mul_assoc, integral_neg, integral_const_mul]

end Landau.Conservation
