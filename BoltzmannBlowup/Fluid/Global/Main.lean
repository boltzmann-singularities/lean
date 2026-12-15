module

public import BoltzmannBlowup.Fluid.Global.Compact
public import BoltzmannBlowup.Fluid.Global.Response
public import BoltzmannBlowup.Fluid.BalanceLimit.Main
public import BoltzmannBlowup.Fluid.LogLimit.Main
public import BoltzmannBlowup.Fluid.Renormalized.FatouEntropy
public import BoltzmannBlowup.Fluid.Renormalized.Trace
public import BoltzmannBlowup.Fluid.Renormalized.Shift

/-!
# Global renormalised existence from a continuous trace

Remark 4 (`sec:conclude`). For the specific Maxwellian kernel in the
manuscript the required existence and gluing assertions are proved
here. The limiting gas has both the normalised equations with traces
and the local mass law, as well as the entropy inequality.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

namespace Global

variable {ε T U B : ℝ} {f : Vel → Vel → ℝ} {F : Gas}

/-- Global existence for continuous strictly positive data
of finite relative entropy, with the prescribed representative at zero. -/
theorem Restart.existence (h : Restart f) (hε : 0 < ε) :
    ∃ G : Gas, G 0 = f ∧ Renormalized.Global ε 0 G := by
  obtain ⟨a,A,ha⟩ := h.approximation hε
  obtain ⟨σ,hσ,G,hg,hc⟩ := ha.log_limit ha.compactCosts
  obtain ⟨τ,hτ,ht⟩ := (ha.subseq hσ).response hg
  have hb := (ha.subseq hσ).subseq hτ
  have hl := hg.subseq hτ
  refine ⟨G,hg.initial,fun U hU => ⟨hε,hU,⟨G,hg.measurable,fun _ _ => rfl⟩,
    fun t hm => .of_forall fun _ => hg.nonnegative t hm.1 _ _,hc U hU,
    hb.limit_collision hl hU,hb.limit_source_integrable hl ht hU,
    hb.limit_kinetic hl ht hU,hb.limit_mass hl hU,hb.limit_entropy hl ht hU⟩⟩

/-- A mild solution with strong entropy trace and a Gaussian lower
bound on its slab has a global renormalised continuation that
agrees pointwise up to and including the end of the slab. -/
theorem continuation (hε : 0 < ε) (hT : 0 ≤ T) (hU : 0 ≤ U)
    (hF : Mild.Solution ε T U B F) (ht : Moments.Trace ε U F)
    {c : ℝ} (hc : 0 < c) (hlo : ∀ t ∈ Icc 0 U, ∀ x v, c * thermalTail c v ≤ F t x v) :
    ∃ G : Gas, Renormalized.Global ε 0 G ∧ ∀ t ≤ U, G t = F t := by
  have hq := Renormalized.of_trace hε hT hU hF (fun t h x v =>
    (mul_pos hc (thermalTail_pos c v)).trans_le (hlo t h x v)) ht
  have h₁ : U ∈ Icc 0 U := ⟨hU,le_rfl⟩
  have hr : Restart (F U) := ⟨hF.continuous.comp_continuous (f := fun z : Phase => (U,z))
    (by fun_prop) (fun _ => ⟨h₁,trivial⟩),fun x v => (mul_pos hc (thermalTail_pos c v)).trans_le (hlo U h₁ x v),hq.entropy_law.finite U h₁⟩
  obtain ⟨G,hg,hG⟩ := hr.existence hε
  exact ⟨_,Renormalized.restart hq hG hg,fun _ h => ite_eq_left h⟩

end Global

end BoltzmannBlowup.Fluid
