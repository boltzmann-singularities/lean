module

public import BoltzmannBlowup.Fluid.LogLimit.Boxes
public import BoltzmannBlowup.Fluid.Global.Approximation

/-!
# A diagonal sequence of pairs with summable costs

For Remark 4 (`sec:conclude`) small comparison cost is a property of
a pair of indices. We extract a diagonal ensuring the cost for each
successive pair on the next expanding phase box. Initial equality on
that box is arranged at the same step.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Global

namespace LogLimit

/-- Diagonal extraction for a countable sequence of pair conditions. -/
theorem diagonal {P : ℕ → ℕ → ℕ → Prop}
    (h : ∀ n (σ : ℕ → ℕ), StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, P n (σ (τ i)) (σ (τ j))) :
    ∃ δ : ℕ → ℕ, StrictMono δ ∧ ∀ n, P n (δ n) (δ (n+1)) := by
  let S := {σ : ℕ → ℕ // StrictMono σ}
  have hrefine (n : ℕ) (σ : S) : ∃ τ : S, ∀ i j, P n (σ.val (τ.val i)) (σ.val (τ.val j)) := by
    obtain ⟨τ,hτ,N,hN⟩ := h n _ σ.property
    exact ⟨⟨fun i => τ (N+i),fun _ _ hh => hτ (Nat.add_lt_add_left hh _)⟩,fun i j =>
      hN _ (Nat.le_add_right N i) _ (Nat.le_add_right N j)⟩
  choose r hr using hrefine
  let next (n : ℕ) (σ : S) : S := ⟨σ.val ∘ (r n σ).val,σ.property.comp (r n σ).property⟩
  let A : ℕ → S := Nat.rec ⟨id,strictMono_id⟩ next
  have hA (n i j : ℕ) : P n ((A (n+1)).val i) ((A (n+1)).val j) := hr n (A n) i j
  refine ⟨fun n => (A (n+1)).val n,strictMono_nat_of_lt_succ ?_,?_⟩
  · intro n
    exact (A (n+1)).property ((Nat.lt_succ_self n).trans_le ((r (n+1) (A (n+1))).property.id_le _))
  · intro n
    exact hA n n ((r (n+1) (A (n+1))).val (n+1))

/-- A summable family dominating adjacent trajectory differences on
the expanding sequence of time and phase cylinders. -/
structure Budget (ε : ℝ) (F : ℕ → Gas) (E : ℕ → Phase → ℝ) : Prop where
  /-- Each scalar cost is nonnegative. -/
  nonneg : ∀ i z, 0 ≤ E i z
  /-- The cost is integrable over initial points. -/
  integrable : ∀ i, Integrable (E i) (volume.prod volume)
  /-- Total cost falls geometrically. -/
  le : ∀ i, (∫ z, E i z ∂volume.prod volume) ≤ (1/2:ℝ)^i
  /-- The cost controls the difference uniformly along the complete time segment. -/
  bound : ∀ i : ℕ, ∀ z ∈ block (i+1) (i+1), ∀ t ∈ Icc (0:ℝ) (i+1),
    |trajectory ε (F i) z t - trajectory ε (F (i+1)) z t| ≤ E i z

variable {ε : ℝ} {a : ℕ → ℝ} {f : Vel → Vel → ℝ} {F : ℕ → Gas}

private def Pair (ε : ℝ) (a : ℕ → ℝ) (F : ℕ → Gas) (n i j : ℕ) : Prop :=
  let R := (n:ℝ) + 1
  comparisonCost R (radius ε R R) R (a i) (a j) (F i) (F j) ≤ ε^2 * (1/2:ℝ)^n ∧
  ∀ z ∈ block R R, F i 0 z.1 z.2 = F j 0 z.1 z.2

private theorem select (h : Approximation ε f a F) (he : CompactCosts a F) :
    ∃ δ : ℕ → ℕ, StrictMono δ ∧ ∀ n, Pair ε a F n (δ n) (δ (n+1)) := by
  apply diagonal
  intro n σ hσ
  let R := (n:ℝ) + 1
  have hε := h.knudsen
  have hR : 0 < R := by unfold R; positivity
  have hr : 0 < radius ε R R := by unfold radius; positivity
  obtain ⟨τ,hτ,N,hN⟩ := he R _ R (ε^2 * (1/2:ℝ)^n) hR hr hR (by positivity) σ hσ
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((hσ.comp hτ).tendsto_atTop.eventually (h.initial R))
  refine ⟨τ,hτ,max N M,fun i hi j hj =>
    ⟨hN i (le_of_max_le_left hi) j (le_of_max_le_left hj),?_⟩⟩
  intro z hz
  obtain ⟨hx,hv⟩ := mem_block.mp hz
  exact (hM i (le_of_max_le_right hi) _ _ hx hv).trans
    (hM j (le_of_max_le_right hj) _ _ hx hv).symm

/-- Small comparison costs on subsequences give a single summable
control of the successive logarithmic trajectories. -/
theorem extraction (h : Approximation ε f a F) (he : CompactCosts a F) :
    ∃ δ : ℕ → ℕ, StrictMono δ ∧ ∃ E, Budget ε (F ∘ δ) E := by
  obtain ⟨δ,hδ,hd⟩ := select h he
  let R (n : ℕ) := (n:ℝ)+1
  let e (n : ℕ) := charge ε (R n) (a (δ n)) (a (δ (n+1))) (F (δ n)) (F (δ (n+1)))
  have hs (n : ℕ) := (block_compact (R n) (R n)).measurableSet
  have hi (n : ℕ) := charge_integral (h.solution (δ n)) (h.solution (δ (n+1))) (R n) (R n)
  have hb (n : ℕ) (z : Phase) (hz : z ∈ block (R n) (R n))
      (t : ℝ) (ht : t ∈ Icc 0 (R n)) :=
    compare_abs (h.solution (δ n)) (h.solution (δ (n+1))) z ((hd n).2 z hz) ht
  refine ⟨δ,hδ,fun n => (block (R n) (R n)).indicator (e n),
    fun n z => ?_,fun n => (integrable_indicator_iff (hs n)).mpr (hi n).1,
    fun n => ?_,fun n z hz t ht => ?_⟩
  · exact indicator_nonneg (fun y hy =>
      (abs_nonneg _).trans (hb n y hy 0 ⟨le_rfl,by unfold R; positivity⟩)) z
  · rw [integral_indicator (hs n)]
    exact (hi n).2.trans ((inv_mul_le_iff₀ (pow_pos h.knudsen 2)).mpr (hd n).1)
  · rw [indicator_of_mem hz]
    exact hb n z hz t ht

end LogLimit
end BoltzmannBlowup.Fluid.Global
