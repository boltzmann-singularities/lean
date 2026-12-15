module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2Estimate

/-!
# Completion in the spatial H² norm

For §2 (`sec:regular`, `eq:approx`) use the graph closure of finite
sums of smooth compact spatial functions times bounded continuous
L² velocity factors. `Data` is the Hilbert product of phase L² spaces
indexed by all coordinate words of length at most two. `Represents`
identifies an element of the closure with a measurable representative
of its zeroth component.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

/-- The empty word, the three first derivatives and the nine ordered second derivatives. -/
abbrev Index := ↥(words 2)

/-- The index of the undifferentiated representative. -/
def base : Index := ⟨[],mem_words.mpr (by simp)⟩

/-- The Hilbert product used for the graph norm. -/
abbrev Data := PiLp 2 (fun _ : Index => Lp ℝ 2 phaseVolume)

/-- The graph of a member of the tensor core. -/
def graph {f : Phase → ℝ} (hf : Core f) : Data :=
  WithLp.toLp 2 fun l => (hf.derivative l.val).mem.toLp (slot l.val f)

/-- Membership in the completed spatial H² space of velocity-valued functions,
with an actual measurable representative of the zeroth slot. -/
structure Represents (f : Phase → ℝ) (U : Data) : Prop where
  /-- Representative on phase space. -/
  measurable : Measurable f
  /-- The base component is the given function almost everywhere. -/
  base_eq : U base =ᵐ[phaseVolume] f
  /-- The data belong to the graph closure in the Hilbert product. -/
  approximable : ∃ (F : ℕ → Phase → ℝ) (hF : ∀ n, Core (F n)),
    Tendsto (fun n => graph (hF n)) atTop (𝓝 U)

variable {f g : Phase → ℝ} {U : Data}

/-- Each classical graph slot equals the corresponding pointwise derivative. -/
theorem graph_ae (hf : Core f) (i : Index) :
    graph hf i =ᵐ[phaseVolume] slot i.val f := (hf.derivative _).mem.coeFn_toLp

/-- Every core function represents its own graph. -/
theorem graph_represents (hf : Core f) : Represents f (graph hf) :=
  ⟨hf.continuous.measurable,graph_ae hf base,fun _ => f,fun _ => hf,tendsto_const_nhds⟩

/-- A Sobolev representative is square-integrable on phase space. -/
theorem Represents.square (h : Represents f U) :
    SquareBound phaseVolume f (∫ z, f z ^ 2 ∂phaseVolume) :=
  SquareBound.of_int h.measurable ((Lp.memLp _).ae_eq h.base_eq).integrable_sq

/-- The Hilbert norm agrees with the sum of all squared derivative norms. -/
theorem graph_norm (hf : Core f) : ‖graph hf‖ ^ 2 = coreSq f := by
  rw [PiLp.norm_sq_eq_of_L2,coreSq,← Finset.sum_coe_sort (words 2)]
  exact Finset.sum_congr rfl fun (l : Index) _ => LerayEntropy.norm_square (hf.derivative l.val).mem

/-- The graph map respects differences on the core. -/
theorem graph_sub (hf : Core f) (hg : Core g) : graph (hf.sub hg) = graph hf - graph hg := by
  refine PiLp.ext fun i => ?_
  change ((hf.sub hg).derivative i.val).mem.toLp _ =
    (hf.derivative i.val).mem.toLp _ - (hg.derivative i.val).mem.toLp _
  rw [← MemLp.toLp_sub]
  apply Lp.ext
  exact (((hf.sub hg).derivative i.val).mem.coeFn_toLp.trans
    (EventuallyEq.of_eq (hf.slot_sub hg _))).trans
      (((hf.derivative i.val).mem.sub (hg.derivative i.val).mem).coeFn_toLp.symm)

/-- Squared graph distance between two core elements. -/
theorem graph_dist (hf : Core f) (hg : Core g) :
    dist (graph hf) (graph hg) ^ 2 = coreSq (f-g) := by
  rw [dist_eq_norm,← graph_sub,graph_norm]

/-- Convergence of each derivative in the completed space. -/
theorem tendsto_component {F : ℕ → Phase → ℝ} {hF : ∀ n, Core (F n)}
    (h : Tendsto (fun n => graph (hF n)) atTop (𝓝 U)) (i : Index) :
    Tendsto (fun n => graph (hF n) i) atTop (𝓝 (U i)) :=
  ((PiLp.continuous_apply 2 (fun _ : Index => Lp ℝ 2 phaseVolume) i).tendsto U).comp h

end BoltzmannBlowup.Fluid.H2
