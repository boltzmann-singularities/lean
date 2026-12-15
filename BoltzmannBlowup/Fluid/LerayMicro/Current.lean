module

public import BoltzmannBlowup.Fluid.LerayMicro.CurrentVector
public import BoltzmannBlowup.Fluid.LerayEntropy.MacroEnergy

/-!
# Strong local convergence of the physical current

The solution of Remark 4 (`sec:conclude`) satisfies this local L¹
conclusion on every finite box. The linear velocity error converges
in L² by the acoustic argument and the quadratic error converges
in L¹ by the uniform entropy estimate.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Averaging LerayAveraging LerayMicro.Physical

variable {e : ℕ → ℝ} {F : ℕ → Gas} {h : Gas} {q : Rate} {U R C : ℝ}

/-- The physical Boltzmann current converges in L¹ on each bounded
space-time box to the macroscopic velocity. -/
theorem Convergence.current_strong (hc : Convergence e F h q)
    (hF : Family e F C) (hU : 0 < U) (hR : 0 < R) :
    (∀ n, Integrable (Function.uncurry (current (e n) (F n))) (box U R)) ∧
    Integrable (Function.uncurry (velocity h)) (box U R) ∧
    Tendsto (fun n => ∫ z, ‖current (e n) (F n) z.1 z.2 - velocity h z.1 z.2‖ ∂box U R)
      atTop (𝓝 0) := by
  obtain ⟨hi,he⟩ := gap_limit hF hU.le R
  obtain ⟨hj,ht⟩ := projected_limit hc hF hU hR
  have hp := vanishing_l1 hj ht
  have hl : box U R ≤ slab U := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hk : Integrable (Function.uncurry (velocity h)) (box U R) :=
    ((hc.velocity_mem hU.le).mono_measure hl).integrable (by norm_num)
  have hx (n) := (hj n).integrable (by norm_num)
  let d (n : ℕ) (z : ST) := current (e n) (F n) z.1 z.2 - velocity h z.1 z.2
  have hd (n) : Integrable (d n) (box U R) := by
    refine ((hi n).add (hx n)).congr (ae_of_all _ fun z => ?_)
    simp only [d, Function.uncurry, Pi.add_apply, gap, Pi.sub_apply,
      LerayMicro.Physical.projected, sub_add_sub_cancel]
  refine ⟨fun n => ((hd n).add hk).congr (ae_of_all _ fun z => ?_),hk,?_⟩
  · simp only [d,Function.uncurry,Pi.add_apply,sub_add_cancel]
  have ho := he.add hp
  rw [zero_add] at ho
  refine squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) ho
  refine (integral_mono (hd n).norm ((hi n).norm.add (hx n).norm) ?_).trans_eq
    (integral_add' (hi n).norm (hx n).norm)
  intro z
  change ‖d n z‖ ≤ _
  rw [show d n z = gap (e n) (F n) z.1 z.2 + LerayMicro.Physical.projected (e n) (F n) h z from
    (sub_add_sub_cancel _ (velocity (fluct (e n) (F n)) z.1 z.2) _).symm]
  exact norm_add_le _ _

end BoltzmannBlowup.Fluid.LerayEntropy
