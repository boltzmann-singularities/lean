module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2Graph

/-!
# Convergence of the collision graphs

The H² estimate for the kinetic source in §2 (`sec:regular`, `eq:approx`)
is uniform on the tensor core. Hence it persists on completion.
`collision_limit` constructs the derivative data and their norm bound.
The separate identification argument will recover their base component
from the velocity integral formula.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

variable {F G : ℕ → Phase → ℝ} {U V : Data}
  {hF : ∀ n, Core (F n)} {hG : ∀ n, Core (G n)}

private theorem tendsto_sq (h : Tendsto (fun n => graph (hF n)) atTop (𝓝 U)) :
    Tendsto (fun n => coreSq (F n)) atTop (𝓝 (‖U‖ ^ 2)) := by
  simpa only [graph_norm] using h.norm.pow 2

private theorem tendsto_diff (h : Tendsto (fun n => graph (hF n)) atTop (𝓝 U)) :
    Tendsto (fun p : ℕ × ℕ => coreSq (F p.1 - F p.2)) atTop (𝓝 0) := by
  have hc := cauchySeq_iff_tendsto_dist_atTop_0.mp h.cauchySeq
  simpa only [graph_dist,show (0:ℝ) ^ 2 = 0 by norm_num] using hc.pow 2

private theorem cauchy (hf : Tendsto (fun n => graph (hF n)) atTop (𝓝 U))
    (hg : Tendsto (fun n => graph (hG n)) atTop (𝓝 V)) :
    CauchySeq (fun n => graph ((hF n).collide (hG n))) := by
  have ha : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have hb : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  let B (p : ℕ × ℕ) := 2 * (collisionConstant * coreSq (F p.1-F p.2) * coreSq (G p.1) +
    collisionConstant * coreSq (F p.2) * coreSq (G p.1-G p.2))
  have ht : Tendsto B atTop (𝓝 0) := by
    have h₁ := ((tendsto_diff hf).const_mul collisionConstant).mul ((tendsto_sq hg).comp ha)
    have h₂ := (((tendsto_sq hf).comp hb).const_mul collisionConstant).mul (tendsto_diff hg)
    simpa only [B,Function.comp_def,mul_zero,zero_mul,zero_add] using (h₁.add h₂).const_mul 2
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  refine squeeze_zero (g := fun p => Real.sqrt (B p)) (fun _ => dist_nonneg)
    (fun p => Real.le_sqrt_of_sq_le ?_) (by simpa using ht.sqrt)
  rw [graph_dist]
  exact (hF p.1).difference_bound (hG p.1) (hF p.2) (hG p.2)

/-- The collision graph of any two convergent sequences converges, with the
same product estimate on the limit as on the core. -/
theorem collision_limit (hf : Tendsto (fun n => graph (hF n)) atTop (𝓝 U))
    (hg : Tendsto (fun n => graph (hG n)) atTop (𝓝 V)) :
    ∃ W : Data, Tendsto (fun n => graph ((hF n).collide (hG n))) atTop (𝓝 W) ∧
      ‖W‖ ^ 2 ≤ collisionConstant * ‖U‖ ^ 2 * ‖V‖ ^ 2 := by
  obtain ⟨W,hW⟩ := cauchySeq_tendsto_of_complete (cauchy hf hg)
  refine ⟨W,hW,?_⟩
  exact le_of_tendsto_of_tendsto' (tendsto_sq hW)
    (((tendsto_sq hf).const_mul collisionConstant).mul (tendsto_sq hg))
    fun n => (hF n).estimate (hG n)

end BoltzmannBlowup.Fluid.H2
