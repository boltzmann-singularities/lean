module

public import Boltzmann.Limit.Increments
public import Boltzmann.Construction.PhaseExpansion
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Equicontinuity of the phase derivatives in §5

Split the difference at two spacetime points along a characteristic
through the first point and a segment in phase at the final time.
The common integrable majorant controls the first leg. The next higher
phase derivative controls the second.

Section 5 (`sec:limit`). See `PhaseBounds.phase_lipschitz` and `PhaseBounds.equicontinuous`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Filter Topology
open scoped ContDiff

/-- The closed time slab with both phase variables unrestricted. -/
abbrev SlabPoint := ↥(Icc (0 : ℝ) 2 ×ˢ (univ : Set (Vel × Vel)))

/-- View a phase derivative as a function of a point on the closed slab. -/
def phaseOnSlab (j : ℕ) (g : Gas) (z : SlabPoint) : PhaseTensor j :=
  phaseD j g z.1.1 z.1.2.1 z.1.2.2

variable {F : ℕ → Gas}

/-- Uniform Lipschitz control in phase at fixed time. -/
theorem PhaseBounds.phase_lipschitz (h : PhaseBounds F) (j : ℕ) :
    ∃ B : ℝ, ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 2, ∀ a b : Vel × Vel,
      ‖phaseD j (F n) t a.1 a.2 - phaseD j (F n) t b.1 b.2‖ ≤ B * ‖a - b‖ := by
  obtain ⟨B, hB⟩ := h.bound (j + 1)
  refine ⟨B, ?_⟩
  intro n t ht a b
  let g := fun z : Vel × Vel => F n t z.1 z.2
  have hd : Differentiable ℝ (iteratedFDeriv ℝ j g) :=
    (h.smooth n t ht).differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top j)
  apply (convex_univ (𝕜 := ℝ) (E := Vel × Vel)).norm_image_sub_le_of_norm_fderiv_le
    (f := iteratedFDeriv ℝ j g) (𝕜 := ℝ) (fun z _ => hd z) _ (mem_univ b) (mem_univ a)
  intro z _
  rw [norm_fderiv_iteratedFDeriv]
  exact hB n t ht z.1 z.2

/-- Equicontinuity in all seven variables, including at time 1. -/
theorem PhaseBounds.equicontinuous (h : PhaseBounds F) (hT : PhaseIncrements F) (j : ℕ) :
    Equicontinuous (fun n => phaseOnSlab j (F n)) := by
  intro z
  let s := z.1.1
  let x := z.1.2.1
  let v := z.1.2.2
  let y := x - s • v
  have hys : y + s • v = x := sub_add_cancel _ _
  obtain ⟨B, hB⟩ := h.phase_lipschitz j
  obtain ⟨A, hA, htime⟩ := hT.modulus j (‖v‖ + 1) (by positivity)
  let L (z' : SlabPoint) :=
    |A s - A z'.1.1| + B * ‖(y + z'.1.1 • v, v) - z'.1.2‖
  have hL : Continuous L := by
    have hA' : Continuous (fun z' : SlabPoint => A z'.1.1) :=
      hA.comp_continuous (continuous_subtype_val.fst) fun z' => z'.2.1
    unfold L
    exact (continuous_const.sub hA').abs.add (continuous_const.mul (by fun_prop))
  have hz : L z = 0 := by
    change |A s - A s| + B * ‖(y + s • v, v) - (x, v)‖ = 0
    simp [hys]
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  filter_upwards [hL.continuousAt.eventually (gt_mem_nhds (hz.trans_lt hε))] with z' hz'
  intro n
  rw [dist_eq_norm_sub]
  apply lt_of_le_of_lt _ hz'
  let t := z'.1.1
  have h₁ := htime n y v (by simp) t z'.2.1 s z.2.1
  unfold phaseAlong at h₁
  rw [hys] at h₁
  exact (norm_sub_le_norm_sub_add_norm_sub _ (phaseD j (F n) t (y + t • v) v) _).trans <|
    add_le_add h₁ (hB n t z'.2.1 (y + t • v, v) z'.1.2)

end Boltzmann
