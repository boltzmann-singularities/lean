module

public import BoltzmannBlowup.Fluid.Capped.Lipschitz
public import BoltzmannBlowup.Fluid.Mild.Local

/-!
# Joint continuity of the capped collision response

The time slabs for the capped version of `eq:BE` have no singular time.
In the transport API of §5 we can choose the exceptional time one unit
after the endpoint, where the time weight is identically one on the slab.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Capped

variable {ε n t U B : ℝ} {F : Gas}

/-- Every time of the slab is regular with the auxiliary time U + 1. -/
theorem regular (U : ℝ) : Mild.regularTimes (U+1) U = Icc 0 U :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h,(h.2.trans_lt (lt_add_one U)).ne⟩⟩

/-- The time weight is one with the auxiliary time U + 1. -/
theorem unit_weight (ht : t ∈ Icc 0 U) : timeWeight (U+1) t = 1 := by
  have h : 1 ≤ |U+1-t| := le_trans (by linarith only [ht.2]) (le_abs_self _)
  rw [timeWeight, timeScale, min_eq_left h, Real.one_rpow]

/-- Continuous velocity class on a compact time interval. -/
structure Slab (U B : ℝ) (F : Gas) : Prop where
  /-- Strict positivity of the velocity bound. -/
  pos : 0 < B
  /-- Joint continuity on the time interval times phase space. -/
  joint : Mild.Joint (Icc 0 U) F
  /-- Membership on each velocity slice. -/
  slice : ∀ t ∈ Icc 0 U, ∀ x, Slice B (F t x)

/-- The velocity class implies control in the envelope used in §5. -/
theorem Slab.weighted (h : Slab U B F) (ε T : ℝ) : Mild.Weighted ε T U B F := by
  refine ⟨h.joint, fun t ht x v => ?_⟩
  refine ((h.slice t ht x).decay (by norm_num : (9:ℝ)/2 ≤ 12) v).trans ?_
  rw [← neg_div]
  exact mul_le_mul_of_nonneg_left (Gain.power_le_envelope ε T t x v) h.pos.le

/-- Domination on neighbourhoods in time and position. -/
theorem Slab.tail (h : Slab U B F) : Mild.LocalTail (U+1) U 12 F := by
  intro p _
  refine ⟨B,h.pos,?_⟩
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (h.slice q.1 hq.1.1 q.2.1).decay le_rfl

/-- Joint continuity of the mass. -/
theorem Slab.rho_joint (h : Slab U B F) : Mild.Joint (Icc 0 U) (fun t x _ => rho F t x) := by
  simpa only [regular] using h.tail.density (by norm_num) h.joint

/-- Joint continuity of the gain. -/
theorem Slab.gain_joint (h : Slab U B F) :
    Mild.Joint (Icc 0 U) (fun t x v => Qplus (F t x) (F t x) v) := by
  simpa only [regular] using h.tail.gain h.tail (by norm_num) h.joint h.joint

/-- Joint continuity of the jump term. -/
theorem Slab.jump_joint (h : Slab U B F) (ε : ℝ) (hn : 0 < n) :
    Mild.Joint (Icc 0 U) (fun t x v => jump ε n (F t x) v) := by
  have hd : Mild.Joint (Icc 0 U) (fun t x _ => factor n (rho F t x)) := by
    refine (ContinuousOn.add continuousOn_const
      (ContinuousOn.div_const h.rho_joint n)).inv₀ ?_
    intro p hp
    exact (denominator hn (h.slice p.1 hp.1 p.2.1).mass_nonneg).ne'
  exact ContinuousOn.mul hd (ContinuousOn.add (ContinuousOn.const_mul h.joint _)
    (ContinuousOn.const_mul h.gain_joint _))

/-- The signed collision source is continuous on the slab. -/
theorem Slab.source_joint (h : Slab U B F) (ε : ℝ) (hn : 0 < n) :
    Mild.Joint (Icc 0 U) (source ε n F) := by
  refine (ContinuousOn.sub (h.jump_joint ε hn)
    (ContinuousOn.const_mul h.joint (frequency ε n))).congr ?_
  intro p hp
  change _ = jump ε n (F p.1 p.2.1) p.2.2 - frequency ε n * F p.1 p.2.1 p.2.2
  rw [(h.slice p.1 hp.1 p.2.1).jump_eq ε hn, add_sub_cancel_left]
  rfl

/-- The jump term multiplied by the integrating factor. -/
def forcing (ε n : ℝ) (F : Gas) : Gas := fun t x v =>
  Real.exp (frequency ε n * t) * jump ε n (F t x) v

/-- The forcing is an admissible transport source on each finite slab. -/
theorem Slab.forcing_source (h : Slab U B F) (hε : 0 < ε) (hn : 0 < n) :
    Mild.Source (U+1) U (forcing ε n F) := by
  have hν := frequency_pos hε hn
  have hk := growth_pos hε hn
  have hB := h.pos
  refine ⟨?_, Real.exp (frequency ε n * U) * (growth ε n * B), ?_⟩
  · rw [regular]
    exact ContinuousOn.mul (show ContinuousOn (fun p : ℝ × Phase =>
      Real.exp (frequency ε n * p.1)) (Icc 0 U ×ˢ univ) by fun_prop) (h.jump_joint ε hn)
  intro s hs x v
  have hf := h.slice s hs.1 x
  rw [unit_weight hs.1, mul_one, forcing, abs_of_nonneg
    (mul_nonneg (Real.exp_pos _).le (hf.jump_nonneg hε hn _))]
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.1.2 hν.le))
    ((hf.jump_bound hε hn v).trans (mul_le_of_le_one_right (by positivity)
      (Gain.decay_le_one (by norm_num) v))) (hf.jump_nonneg hε hn v) (by positivity)

end BoltzmannBlowup.Fluid.Capped
