module

public import BoltzmannBlowup.Fluid.CappedEntropy.Weights
public import BoltzmannBlowup.Fluid.Renormalized.Mass

/-!
# The signed entropy rate in the capped equation

In the approximation for Remark 4 (`sec:conclude`), the logarithm of
the ratio to equilibrium costs two powers of velocity. This is absorbed
by the signed source bound before applying the entropy chain rule in
`eq:BE`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Capped

open Renormalized

/-- The signed Eulerian entropy rate before division by ε². -/
def entropyRate (n : ℝ) (F : Gas) (t : ℝ) (z : Phase) :=
  factor n (rho F t z.1) * Moments.phaseRate (F t) z

namespace Solution

variable {ε n U t : ℝ} {f : Vel → Vel → ℝ} {F : Gas}

/-- The cap multiplies the collision term by a number in the unit interval. -/
theorem factor_bounds (h : Solution ε n f F) (ht : 0 ≤ t) (x : Vel) :
    0 < factor n (rho F t x) ∧ factor n (rho F t x) ≤ 1 := by
  have hr : 0 ≤ rho F t x := integral_nonneg fun v => (h.positive t ht x v).le
  exact ⟨factor_pos h.cap hr,factor_le h.cap hr⟩

/-- The cap is continuous in all the independent variables. -/
theorem factor_joint (h : Solution ε n f F) (U : ℝ) :
    ContinuousOn (fun p : ℝ × Phase => factor n (rho F p.1 p.2.1)) (Icc 0 U ×ˢ univ) := by
  have hr := h.rho_continuous.comp (s := Icc 0 U ×ˢ univ)
    (f := fun p : ℝ × Phase => (p.1,p.2.1)) (by fun_prop) (fun _ hq => ⟨hq.1.1,trivial⟩)
  refine (continuousOn_const.add (hr.div_const n)).inv₀ ?_
  intro p hp
  exact (denominator h.cap (show 0 ≤ rho F p.1 p.2.1 from integral_nonneg
    fun _ => (h.positive _ hp.1.1 _ _).le)).ne'

/-- Joint continuity of the logarithmic ratio on a finite slab. -/
theorem ratio_log (h : Solution ε n f F) (U : ℝ) :
    ContinuousOn (fun p : ℝ × Phase => Moments.logRatio p.2.2 (F p.1 p.2.1 p.2.2))
      (Icc 0 U ×ˢ univ) := by
  have hm : Continuous (fun p : ℝ × Phase => M p.2.2) := continuous_M.comp continuous_snd.snd
  have hh : Mild.Joint (Icc 0 U) F := h.joint.mono fun _ ht => ht.1
  refine (ContinuousOn.div hh hm.continuousOn (fun _ _ => (M_pos _).ne')).log ?_
  exact fun _ hp => (div_pos (h.positive _ hp.1.1 _ _) (M_pos _)).ne'

/-- The signed entropy rate is continuous in all variables. -/
theorem rate_continuous (h : Solution ε n f F) (hU : 0 ≤ U) :
    ContinuousOn (Function.uncurry (entropyRate n F)) (Icc 0 U ×ˢ univ) :=
  (h.factor_joint U).mul (ContinuousOn.mul (h.collision_joint hU) (h.ratio_log U))

/-- The logarithm grows at most quadratically in velocity on every finite slab. -/
theorem log_bound (h : Solution ε n f F) (hU : 0 ≤ U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc 0 U, ∀ x v,
      |Moments.logRatio v (F t x v)| ≤ K * bracket v ^ (2:ℝ) := by
  obtain ⟨B,hB,hb⟩ := h.upper U hU
  obtain ⟨c,hc,hl⟩ := h.lower U hU
  refine ⟨Moments.logConstant c B,(Moments.logConstant_pos ..).le,fun t ht x v => ?_⟩
  exact Moments.log_bound hc (hl _ ht x v) ((hb _ ht x v).trans
    (mul_le_of_le_one_right hB.le (Gain.decay_le_one (by norm_num) _)))

/-- Entropy is finite on every slice. -/
theorem entropy_integrable (h : Solution ε n f F) (hf : Spatial f) (ht : 0 ≤ t) :
    Integrable (fun z : Phase => entropyTerm z.2 (F t z.1 z.2)) (volume.prod volume) := by
  obtain ⟨_,_,hl⟩ := h.log_bound ht
  obtain ⟨_,hd⟩ := h.deviation hf ht
  exact Moments.entropy_int (hd t ⟨ht,le_rfl⟩) (h.positive t ht) (hl t ⟨ht,le_rfl⟩)

/-- Pointwise domination of the signed entropy rate by the second
velocity moment of the unscaled source. -/
theorem rate_bound (h : Solution ε n f F) (hU : 0 ≤ U) :
    ∃ K : ℝ, ∀ t ∈ Icc 0 U, ∀ z : Phase, ‖entropyRate n F t z‖ ≤
      K * phaseWeight 2 (Moments.collision (F t) (F t)) z := by
  obtain ⟨K,_,hl⟩ := h.log_bound hU
  refine ⟨K,fun t ht z => ?_⟩
  obtain ⟨hp,hp'⟩ := h.factor_bounds ht.1 z.1
  rw [entropyRate,Real.norm_eq_abs,abs_mul,abs_of_pos hp]
  refine (mul_le_of_le_one_left (abs_nonneg _) hp').trans ?_
  simp only [Moments.phaseRate,Moments.entropyRate,abs_mul,phaseWeight,Moments.collision]
  rw [← mul_assoc,mul_comm]
  exact mul_le_mul_of_nonneg_right (hl t ht z.1 z.2) (abs_nonneg _)

/-- The signed entropy rate is integrable over the full phase space. -/
theorem rate_integrable (h : Solution ε n f F) (hf : Spatial f) (ht : 0 ≤ t) :
    Integrable (entropyRate n F t) (volume.prod volume) := by
  obtain ⟨K,hk⟩ := h.rate_bound ht
  obtain ⟨_,hc⟩ := h.collision_bound hf ht
  have hct : Continuous (entropyRate n F t) :=
    (h.rate_continuous ht).comp_continuous (f := fun z => (t,z))
      (by fun_prop) (fun _ => ⟨⟨ht,le_rfl⟩,trivial⟩)
  exact ((hc t ⟨ht,le_rfl⟩).integrable.const_mul K).mono' hct.aestronglyMeasurable
    (ae_of_all _ (hk t ⟨ht,le_rfl⟩))

/-- Absolute integrability of the entropy rate on the full time slab. -/
theorem rate_spacetime (h : Solution ε n f F) (hf : Spatial f) (hU : 0 ≤ U) :
    Integrable (Function.uncurry (entropyRate n F)) (Renormalized.slab 0 U) := by
  obtain ⟨K,hk⟩ := h.rate_bound hU
  refine ((h.weighted_source hf hU).const_mul K).mono'
    (continuous_meas (h.rate_continuous hU)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Icc)] with p hp
  exact hk p.1 hp p.2

end Solution
end BoltzmannBlowup.Fluid.Capped
