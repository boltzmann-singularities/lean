module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2Phase

/-!
# The spatial H² bilinear estimate on the tensor core

For §2 (`sec:regular`, `eq:approx`), `Core.estimate` sums the
product rule terms for Γ over all ordered words of length at most
two. The result is uniform in the number of tensor summands and
in their velocity supremum bounds.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

/-- One fixed constant for the squared H² norm of a collision. -/
def collisionConstant : ℝ := (words 2).card * (4 ^ 2 * (4 * scalarConstant))

/-- Positivity of the H² collision constant. -/
theorem collisionConstant_pos : 0 < collisionConstant := by
  have hp : 0 < (words 2).card :=
    Finset.card_pos.mpr ⟨[],mem_words.mpr (by simp)⟩
  have := scalarConstant_pos
  unfold collisionConstant
  positivity

namespace Core

variable {f g : Phase → ℝ}

private theorem differentiate (hf : Core f) (hg : Core g) (l : List Idx)
    {i j : List Idx} (hl : i.length + j.length + l.length ≤ 2) :
    SquareBound phaseVolume (slot l (collision (slot i f) (slot j g)))
      (4 ^ l.length * (4 * (scalarConstant * coreSq f * coreSq g))) := by
  induction l using List.reverseRecOn generalizing i j with
  | nil =>
    simp only [List.length_nil,pow_zero,one_mul]
    exact hf.product_collision hg (by simpa using hl)
  | append_singleton l d ih =>
    simp only [List.length_append,List.length_singleton] at hl
    have ha := hf.derivative i
    have hb := hg.derivative j
    have hd := ih (i := d :: i) (j := j) (by rw [List.length_cons]; omega)
    have he := ih (i := i) (j := d :: j) (by rw [List.length_cons]; omega)
    rw [slot_append,ha.product_rule hb,
      ((ha.derivative [d]).collide hb).slot_add (ha.collide (hb.derivative [d]))]
    refine (hd.add he).widen ?_
    rw [List.length_append,List.length_singleton,pow_succ]
    exact le_of_eq (by ring)

/-- Uniform bound on every differentiated collision through order two. -/
theorem derivative_bound (hf : Core f) (hg : Core g) {l : List Idx}
    (hl : l.length ≤ 2) :
    SquareBound phaseVolume (slot l (collision f g))
      (4 ^ 2 * (4 * (scalarConstant * coreSq f * coreSq g))) := by
  have hb := hf.differentiate hg l (i := []) (j := []) (by simpa using hl)
  refine hb.widen (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hl) ?_)
  have := scalarConstant_pos
  have := coreSq_nonneg f
  have := coreSq_nonneg g
  positivity

/-- The bilinear H² estimate before completion. -/
theorem estimate (hf : Core f) (hg : Core g) :
    coreSq (collision f g) ≤ collisionConstant * coreSq f * coreSq g := by
  refine (Finset.sum_le_sum (s := words 2) fun l hl =>
    (hf.derivative_bound hg (mem_words.mp hl)).le).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,collisionConstant]
  ring

/-- A squared-norm inequality for the sum of two tensor fields. -/
theorem add_bound (hf : Core f) (hg : Core g) :
    coreSq (f + g) ≤ 2 * (coreSq f + coreSq g) := by
  rw [coreSq,coreSq,coreSq,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [hf.slot_add hg]
  exact ((hf.square l).add (hg.square l)).le

/-- Estimate for a difference of collisions in the same spatial norm. -/
theorem difference_bound {f' g' : Phase → ℝ} (hf : Core f) (hg : Core g) (hf' : Core f')
    (hg' : Core g') :
    coreSq (collision f g - collision f' g') ≤
      2 * (collisionConstant * coreSq (f-f') * coreSq g + collisionConstant * coreSq f' * coreSq (g-g')) := by
  rw [hf.difference hg hf' hg']
  exact (((hf.sub hf').collide hg).add_bound (hf'.collide (hg.sub hg'))).trans
    (mul_le_mul_of_nonneg_left (add_le_add ((hf.sub hf').estimate hg)
      (hf'.estimate (hg.sub hg'))) (by norm_num))

end Core

end BoltzmannBlowup.Fluid.H2
