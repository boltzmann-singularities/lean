module

public import BoltzmannBlowup.Fluid.GapEnergy.Graph

/-!
# Differentiated collision estimates at exactly two spatial derivatives

The smoothness of the gas provides the representatives in the product
rule in §2.2 (`sec:regular`). `collision_jets` controls the differentiated
collision using only the H² norms of the two factors. Its orthogonality
holds at each space point, before the scalar product is taken.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Fluid.GapEnergy

open Energy

/-- Evaluate a family of differentiated source terms at one time. -/
def snapshot (q : H2.Index → Series) (t : ℝ) : Family := fun i => q i t

/-- The product rule for a collision together with the exact H² estimate,
the absolute integrability used for the energy balance, and orthogonality. -/
structure CollisionJets (S : ℝ) (f g : Gas) (q : H2.Index → Series) : Prop where
  /-- Classical differentiation along coordinate lines. -/
  chain : ∀ j, Chain S j.val (fun t => collision (jet [] f t) (jet [] g t)) (q j)
  /-- Auxiliary integrability on any time interval of existence. -/
  square : ∃ B : ℝ, ∀ j, ∀ t ∈ Icc 0 S, SquareBound phaseVolume (q j t) B
  /-- The collision has no components in the five macroscopic modes. -/
  zero : ∀ t ∈ Icc 0 S, ∀ j x, Spectral.P (atX (q j t) x) = 0
  /-- The sharp derivative count in the bilinear inequality. -/
  bound : ∀ t ∈ Icc 0 S,
    length (snapshot q t) ≤ Real.sqrt H2.collisionConstant * E f t * E g t

variable {S A B t : ℝ} {f g e : Gas} {q : H2.Index → Series}

/-- Spatially differentiated collision data exist in the same graph and
agree with the collision of the two represented functions. -/
theorem collision_jets (hf : Controlled S f A) (hg : Controlled S g B) :
    ∃ q, CollisionJets S f g q := by
  choose q hq hbound using fun i : H2.Index =>
    uniform_collision_chain hf hg ((mem_words.mp i.property).trans (by decide : 2 ≤ 6))
  have hs (j) (t) (ht : t ∈ Icc 0 S) := (hbound j t ht).square
  refine ⟨q,hq,⟨_,hs⟩,fun _ ht j => collision_zero hf hg ht (hq j),?_⟩
  intro t ht
  have hv : Valid (fun j => q j t) := Valid.of_square fun i => hs i t ht
  have hw := chain_represents hq ht hv
  obtain ⟨W,hW,h⟩ := (derivatives_represents hf ht).collision (derivatives_represents hg ht)
  rw [hW.unique hw Filter.EventuallyEq.rfl,hv.graph_norm,
    (derivatives_valid hf ht).graph_norm,(derivatives_valid hg ht).graph_norm] at h
  exact h

/-- The spatial scalar product of a differentiated collision can be bounded
using Z in place of the full error norm E for the test factor. -/
theorem CollisionJets.pair_bound (h : CollisionJets S f g q)
    (he : Controlled S e A) (ht : t ∈ Icc 0 S) :
    |pair (derivatives e t) (snapshot q t)| ≤
      Z e t * (Real.sqrt H2.collisionConstant * E f t * E g t) := by
  obtain ⟨_,hs⟩ := h.square
  have hv : Valid (fun j => q j t) := Valid.of_square fun i => hs i t ht
  exact ((derivatives_valid he ht).abs_pair_micro hv (h.zero t ht)).trans
    (mul_le_mul_of_nonneg_left (h.bound t ht) (length_nonneg _))

end BoltzmannBlowup.Fluid.GapEnergy
