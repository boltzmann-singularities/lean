module

public import BoltzmannBlowup.Fluid.LerayEntropy.KornBound

/-!
# Extraction of the spatial gradient on the entire time axis

A single subsequence gives every component of the gradient in Remark 4
of `sec:conclude`. Lower semicontinuity on each finite slab retains the
sharp bound by the squared norm of the stress.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy.Korn

open Pressure (D D_comm smooth_D)

open Averaging LerayAveraging

private theorem select_finite {ι : Type*} [Fintype ι]
    {P : ι → (ℕ → ℕ) → Prop}
    (stable : ∀ i (σ τ : ℕ → ℕ), P i σ → StrictMono τ → P i (σ ∘ τ))
    (extract : ∀ i (σ : ℕ → ℕ), ∃ τ : ℕ → ℕ, StrictMono τ ∧ P i (σ ∘ τ)) :
    ∃ σ, StrictMono σ ∧ ∀ i, P i σ := by
  classical
  suffices ∀ s : Finset ι, ∃ σ, StrictMono σ ∧ ∀ i ∈ s, P i σ by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨σ,hσ,hp⟩ := ih
    obtain ⟨τ,hτ,hq⟩ := extract i σ
    refine ⟨σ ∘ τ,hσ.comp hτ,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hq
    · exact stable _ _ _ (hp j hj) hτ

variable {u : Field} {S G : MatrixField} {U B : ℝ} {σ : ℕ → ℕ}

/-- Componentwise weak convergence of the selected gradients. -/
def Selected (u : Field) (σ : ℕ → ℕ) (G : MatrixField) : Prop :=
  ∀ i j, Measurable (G i j) ∧
    Weak future (fun n => trial (kernel (σ n)) u i j) (G i j)

/-- Simultaneous selection of all nine components of the derivative. -/
theorem Data.select (h : Data u S B) : ∃ σ, StrictMono σ ∧ ∃ G, Selected u σ G := by
  let P (z : Fin 3 × Fin 3) (σ : ℕ → ℕ) := ∃ g, Measurable g ∧
    Weak future (fun n => trial (kernel (σ n)) u z.1 z.2) g
  have hs : ∀ i σ τ, P i σ → StrictMono τ → P i (σ ∘ τ) := by
    rintro i σ τ ⟨g,hg,hw⟩ hτ
    exact ⟨g,hg,hw.subseq hτ⟩
  have he (i : Fin 3 × Fin 3) (σ : ℕ → ℕ) : ∃ τ, StrictMono τ ∧ P i (σ ∘ τ) := by
    have : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
    have : MeasureTheory.IsSeparable future := instIsSeparableOfCountablyGeneratedOfSFinite _
    obtain ⟨τ,hτ,g,hg,hw,_⟩ := weak_compact
      (fun n => (h.uniform (σ n) i.1 i.2).1)
      (fun n => (h.uniform (σ n) i.1 i.2).2)
    exact ⟨τ,hτ,g,hg,hw⟩
  obtain ⟨σ,hσ,hp⟩ := select_finite hs he
  unfold P at hp
  choose g hg hw using hp
  exact ⟨σ,hσ,fun i j => g (i,j),fun i j => ⟨hg (i,j),hw (i,j)⟩⟩

/-- The weak limit satisfies the full squared-integral estimate on each slab. -/
theorem Selected.bound (hw : Selected u σ G) (h : Data u S B) (hU : 0 ≤ U) :
    8 * (∫ z, matrixSq G z ∂slab U) ≤ ∫ z, matrixSq S z ∂slab U := by
  have hc (i j : Fin 3) := (hw i j).2.slab U
  rw [(matrix_integral fun i j => (hc i j).limit).2]
  let test (n : ℕ) (i j : Fin 3) := ∫ z,
    sqTest (trial (kernel (σ n)) u i j z) (G i j z) ∂slab U
  have ht (i j) : Tendsto (fun n => test n i j) atTop
      (𝓝 (∫ z, G i j z ^ 2 ∂slab U)) := by
    simpa only [test,sqTest_self] using (hc i j).quadratic (hc i j).limit
  have hl : Tendsto (fun n => ∑ i, ∑ j, test n i j) atTop
      (𝓝 (∑ i, ∑ j, ∫ z, G i j z ^ 2 ∂slab U)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ht i j
  refine le_of_tendsto' (hl.const_mul 8) fun n => le_trans ?_ (h.integrated hU (σ n))
  rw [(matrix_integral (h.trial_mem (kernel_test (σ n)) hU)).2]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => sqTest_bound ((hc i j).seq n) (hc i j).limit) (by norm_num)

end BoltzmannBlowup.Fluid.LerayEntropy.Korn
