module

public import BoltzmannBlowup.Fluid.Capped.Contraction

/-!
# Damped mild equation and bounds at the limit

Convergence of the iterates for the approximate `eq:BE` is uniform on
slabs. The limit solves the damped mild equation pointwise and retains
the Maxwellian lower bound.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Capped

variable {ε n A t U : ℝ} {d : Vel → Vel → ℝ} {F : Gas}

/-- Continuous functions on all finite slabs are continuous on the full half-axis. -/
theorem global_joint (h : ∀ U ≥ 0, Mild.Joint (Icc 0 U) F) : Mild.Joint (Ici 0) F := by
  intro p hp
  have ht : 0 ≤ p.1 := hp.1
  refine (h (p.1+1) (by positivity) p ⟨⟨ht,(lt_add_one p.1).le⟩,trivial⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin,
    continuous_fst.continuousWithinAt.eventually (gt_mem_nhds (lt_add_one p.1))] with q hq hl
  exact ⟨⟨hq.1,hl.le⟩,trivial⟩

/-- Uniform convergence on a finite slab. -/
theorem Approaches.uniform (hf : Approaches ε n d F) (h : Setup ε n A d) (U : ℝ) :
    TendstoUniformlyOn (fun j (p : ℝ × Phase) => iterate ε n d j p.1 p.2.1 p.2.2)
      (fun p => F p.1 p.2.1 p.2.2) atTop (Icc 0 U ×ˢ univ) := by
  obtain ⟨L,k⟩ := h.contract U
  have hL := k.pos
  let B := major A (growth ε n) U
  have hB : 0 < B := major_pos h.background.pos _ _
  have hdec : Tendsto (fun j : ℕ => major (4*B*(1/2)^j) (2*L) U) atTop (𝓝 0) := by
    simpa only [major, mul_zero, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ) < 1)).const_mul
        (4*B)).mul_const (Real.exp (2*L*U))
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  filter_upwards [hdec.eventually_lt_const hδ] with j hj
  intro p hp
  rw [dist_comm, Real.dist_eq]
  refine (hf.rate h k j p.1 hp.1 p.2.1 p.2.2).trans_lt (lt_of_le_of_lt ?_ hj)
  have hr : 0 ≤ 4*B*(1/2)^j := by positivity
  exact (mul_le_of_le_one_right (mul_nonneg hr (Real.exp_pos _).le)
    (Gain.decay_le_one (by norm_num) _)).trans (major_mono hr (by positivity) hp.1.2)

/-- The limit retains the bounds of each finite slab. -/
theorem Approaches.slab (hf : Approaches ε n d F) (h : Setup ε n A d) (U : ℝ) :
    Slab U (major A (growth ε n) U) F := by
  have hB := major_pos h.background.pos (growth ε n) U
  have hc : Mild.Joint (Icc 0 U) F := (hf.uniform h U).continuousOn
    (Frequently.of_forall fun j => (h.slab U j).joint)
  refine ⟨hB,hc,fun t ht x => ⟨hB,hc.measurable ht x,fun v => ?_,fun v => ?_⟩⟩
  · exact ge_of_tendsto (hf t ht.1 x v)
      (Eventually.of_forall fun j => ((h.slab U j).slice t ht x).nonneg v)
  · exact le_of_tendsto (hf t ht.1 x v)
      (Eventually.of_forall fun j => ((h.slab U j).slice t ht x).upper v)

/-- A fixed point on the entire positive time axis. -/
theorem Approaches.fixed (hf : Approaches ε n d F) (h : Setup ε n A d)
    (ht : 0 ≤ t) (x v : Vel) : F t x v = respond ε n d F t x v := by
  obtain ⟨L,k⟩ := h.contract t
  let B := major A (growth ε n) t
  have hB : 0 < B := major_pos h.background.pos _ _
  have h₁ : Tendsto (fun j => iterate ε n d (j+1) t x v) atTop (𝓝 (F t x v)) :=
    (hf t ht x v).comp (tendsto_add_atTop_nat 1)
  have h₂ : Tendsto (fun j : ℕ => major (4*B*(1/2)^j / 2) (2*L) t * bracket v ^ (-(12:ℝ)))
      atTop (𝓝 0) := by
    simpa only [major, mul_zero, zero_div, zero_mul] using
      ((((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ) < 1)).const_mul
        (4*B)).div_const 2).mul_const (Real.exp (2*L*t))).mul_const (bracket v ^ (-(12:ℝ)))
  have he : |F t x v - respond ε n d F t x v| ≤ 0 :=
    le_of_tendsto_of_tendsto (h₁.sub_const (respond ε n d F t x v)).abs h₂
      (Eventually.of_forall fun j =>
        k.estimate (h.slab t j) (hf.slab h t) d
          (by positivity : 0 ≤ 4*B*(1/2)^j) (hf.rate h k j) t ⟨ht,le_rfl⟩ x v)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp he)

/-- The fixed point starts at the prescribed datum. -/
theorem Approaches.initial (hf : Approaches ε n d F) (h : Setup ε n A d) : F 0 = d := by
  funext x v
  rw [hf.fixed h le_rfl, respond]
  simp [Mild.transportIntegral, Mild.freeX_zero]

/-- The initial Maxwellian lower bound persists with exponential attenuation. -/
theorem Approaches.lower (hf : Approaches ε n d F) (h : Setup ε n A d)
    (U : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc 0 U, ∀ x v, c * M v ≤ F t x v := by
  obtain ⟨c,hc,hlo⟩ := h.data.lower
  have hν := frequency_pos h.knudsen h.cap
  refine ⟨Real.exp (-(frequency ε n * U)) * c, by positivity, ?_⟩
  intro t ht x v
  rw [hf.fixed h ht.1, mul_assoc]
  refine le_trans ?_ ((hf.slab h U).respond_lower h.knudsen h.cap ht d x v)
  exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ht.2 hν.le)))
    (hlo _ _) (mul_nonneg hc.le (M_pos _).le) (Real.exp_pos _).le

end BoltzmannBlowup.Fluid.Capped
