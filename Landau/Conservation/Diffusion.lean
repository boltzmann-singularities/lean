module

public import Landau.Conservation.Weak

/-!
# Removing the regularisation from the diffusion term

Section 4.1, weak form of (1.1) (`eq:Landau`). The local integrability
of the Coulomb kernel permits dominated convergence on pairs. Evaluating
the inner integral returns the actual matrix from the equation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology

namespace Landau.Conservation

/-- The Coulomb kernel in the index order used to regularise it. -/
def entry (i j : Fin 3) (u : Vel) : ℝ := K u i j

/-- The diffusion term of the original collision operator at fixed v. -/
def diffusionTerm (h : Vel → ℝ) (v : Vel) : ℝ :=
  ∑ i, ∑ j, collisionMatrix h v i j * second h i j v

namespace Slice

variable {h : Vel → ℝ} (hh : Slice h)
include hh

private theorem integrable_entry (p : Invariant) (i j : Fin 3) :
    Integrable (pairWeight (entry i j) (fun v => p.test v * Conservation.second h i j v) h)
      (volume.prod volume) := by
  have hf := (hh.second i j).test p
  refine (integrable_pairMajorant hf hh.value.decays).mono'
    (measurable_pairWeight (measurable_K i j) hf.continuous.measurable
      hh.value.continuous.measurable).aestronglyMeasurable (.of_forall fun z => ?_)
  exact norm_pairWeight_le (fun u => abs_K_le_inv u i j) _ _ z

/-- Integrability at the singular endpoint on the full velocity product. -/
theorem integrable_singular_diffusion (p : Invariant) :
    Integrable (diffusionIntegrand entry p h) (volume.prod volume) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hh.integrable_entry p i j

private theorem limit_pair (p : Invariant) :
    Tendsto (fun δ => ∫ z, diffusionIntegrand (reg δ) p h z ∂volume.prod volume)
      (𝓝[>] 0) (𝓝 (∫ z, diffusionIntegrand entry p h z ∂volume.prod volume)) := by
  let bound := fun z => ∑ i, ∑ j, pairMajorant (fun v => p.test v * Conservation.second h i j v) h z
  have hi : Integrable bound (volume.prod volume) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_pairMajorant ((hh.second i j).test p) hh.value.decays
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hi ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (hh.integrable_diffusion hδ p).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    refine .of_forall fun z => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    exact norm_pairWeight_le (abs_reg_le_inv hδ i j) _ _ z
  refine .of_forall fun z => tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact (((tendsto_reg i j (z.1 - z.2)).mono_left nhdsWithin_le_nhds).mul_const
    (p.test z.1 * Conservation.second h i j z.1)).mul_const (h z.2)

/-- Evaluating the inner integral gives the Coulomb diffusion matrix. -/
theorem integral_partner (p : Invariant) (v : Vel) :
    (∫ w, diffusionIntegrand entry p h (v, w)) = p.test v * diffusionTerm h v := by
  have he (i j : Fin 3) (w : Vel) :
      pairWeight (entry i j) (fun u => p.test u * Conservation.second h i j u) h (v, w) =
        p.test v * ((K (v - w) i j * h w) * Conservation.second h i j v) := by
    simp only [entry, pairWeight]
    ring
  have hi (i j : Fin 3) := ((hh.value.decays.finiteCollision v i j).mul_const
    (Conservation.second h i j v)).const_mul (p.test v)
  simp only [diffusionIntegrand, he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  simp only [diffusionTerm, Finset.mul_sum, collisionMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [integral_const_mul, integral_mul_const]

/-- Absolute integrability of the actual tested diffusion term. -/
theorem integrable_diffusionTerm (p : Invariant) :
    Integrable (fun v => p.test v * diffusionTerm h v) := by
  exact (hh.integrable_singular_diffusion p).integral_prod_left.congr
    (.of_forall (hh.integral_partner p))

/-- Convergence to the tested diffusion contribution from (1.1). -/
theorem limit_diffusion (p : Invariant) :
    Tendsto (fun δ => ∫ z, diffusionIntegrand (reg δ) p h z ∂volume.prod volume)
      (𝓝[>] 0) (𝓝 (∫ v, p.test v * diffusionTerm h v)) := by
  have ht := hh.limit_pair p
  rw [integral_prod _ (hh.integrable_singular_diffusion p)] at ht
  simpa only [hh.integral_partner] using ht

end Slice
end Landau.Conservation
