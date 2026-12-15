module

public import BoltzmannBlowup.Fluid.LerayEntropy.KornTest
public import BoltzmannBlowup.Fluid.LerayEntropy.WeakLinear

/-!
# Distributional Korn inequality and the Leray energy estimate

Remark 4, `sec:conclude`. The weak stress identity gives a spatial
velocity gradient in space-time L². The sharp lower bound is obtained
by approximation on the whole space, without a boundary contribution.
Together with the projected entropy inequality it yields the fluid
energy inequality with viscosity two.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Averaging LerayAveraging

namespace Korn

variable {u : Field} {S G : MatrixField} {B : ℝ}

/-- Square integrability of the stress on the whole half-line. -/
theorem Data.stress_global (h : Data u S B) (i j : Fin 3) :
    MemLp (S i j) 2 future := by
  refine (future_bound (C := B) (fun U hU => ?_)).1
  have hi (i j) := h.stress_mem i j U hU
  exact ⟨hi i j,(integral_mono (hi i j).integrable_sq (matrix_integral hi).1
    (entry_sq_le _ i j)).trans (h.stress_bound U hU)⟩

/-- Identification of the mollified stress as an almost everywhere equality. -/
theorem Data.trial_eq (h : Data u S B) {k : Vel → ℝ} (hk : Kernel k) (i j : Fin 3) :
    spatial k (S i j) =ᵐ[future] fun z =>
      -2 * (trial k u i j z + trial k u j i z) := by
  let P (t : ℝ) (x : Vel) := spatial k (S i j) (t,x) =
    -2 * (trial k u i j (t,x) + trial k u j i (t,x))
  have hm : MeasurableSet {z : ST | P z.1 z.2} :=
    measurableSet_eq_fun (hk.meas (h.stress_meas i j))
      (((h.trial_meas hk i j).add (h.trial_meas hk j i)).const_mul _)
  exact (Measure.ae_prod_iff_ae_ae (p := fun z : ST => P z.1 z.2) hm).mpr
    ((Measure.ae_ae_comm hm).mpr (ae_of_all _ (h.law_at hk i j)))

/-- The original stress is the symmetric part of the recovered gradient, with the
normalization dictated by the collision law. -/
theorem Selected.stress {σ : ℕ → ℕ} (hw : Selected u σ G) (hσ : StrictMono σ)
    (h : Data u S B) (i j : Fin 3) :
    S i j =ᵐ[future] fun z => -2 * (G i j z + G j i z) := by
  have hs := (spatial_weak (h.stress_meas i j) (h.stress_global i j)).subseq hσ
  have hg := ((hw i j).2.add (hw j i).2).scale (-2)
  exact hs.unique (hg.congr (fun n => h.trial_eq (kernel_test (σ n)) i j)
    EventuallyEq.rfl)

/-- Sharp whole-space distributional Korn bound from the integrated stress estimate. -/
theorem Data.gradient (h : Data u S B) : ∃ G, WeakGradient u G ∧
    (∀ i j, S i j =ᵐ[future] fun z => -2 * (G i j z + G j i z)) ∧
    ∀ U ≥ 0, 8 * (∫ z, matrixSq G z ∂slab U) ≤ ∫ z, matrixSq S z ∂slab U := by
  obtain ⟨σ,hσ,G,hw⟩ := h.select
  exact ⟨G,hw.gradient hσ h,hw.stress hσ h,fun _ => hw.bound h⟩

end Korn

/-- The Leray energy bound with viscosity two, valid when the limiting stress and
the velocity satisfy their distributional relation. -/
theorem Convergence.leray_energy {e : ℕ → ℝ} {F : ℕ → Gas}
    {h : Gas} {q : Rate} {C E : ℝ}
    (hc : Convergence e F h q) (ha : Family e F C)
    (he : Tendsto (initialScale e F) atTop (𝓝 E))
    (hs : StressLaw (velocity h) (stressField q)) :
    ∃ G, WeakGradient (velocity h) G ∧
      (∀ i j, stressField q i j =ᵐ[future] fun z => -2 * (G i j z + G j i z)) ∧
      ∀ᵐ t ∂volume.restrict (Ici 0), MemLp (velocity h t) 2 volume ∧
        (1/2:ℝ) * (∫ x, ‖velocity h t x‖ ^ 2) +
          2 * (∫ z, matrixSq G z ∂slab t) ≤ E := by
  obtain ⟨G,hG,hS,hb⟩ := (Korn.of_convergence hc ha hs).gradient
  refine ⟨G,hG,hS,?_⟩
  filter_upwards [hc.fluid_energy ha he,ae_restrict_mem measurableSet_Ici] with t ht ht₀
  exact ⟨ht.1,by linarith only [ht.2,hb t ht₀]⟩

end BoltzmannBlowup.Fluid.LerayEntropy
