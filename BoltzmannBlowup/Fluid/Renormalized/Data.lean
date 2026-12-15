module

public import BoltzmannBlowup.Fluid.Renormalized.Flight
public import BoltzmannBlowup.Fluid.Moments.Identity

/-!
# Trace estimates used by the renormalised formulation

For Remark 4, `sec:conclude`, the stronger global trace of
Theorem 1 gives local continuity and the required finite velocity
integrals. The main lemmas `MildData.local_phase`,
`MildData.collision`, and `MildData.entropy_law` also apply on
an interval which straddles the focus.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Renormalized

/-- Hypotheses provided by the positive mild solution of Theorem 1
and its global moment and entropy estimates. -/
structure MildData (ε T U B : ℝ) (F : Gas) : Prop extends Mild.Solution ε T U B F where
  /-- Positive Knudsen number. -/
  knudsen : 0 < ε
  /-- Nonnegative focus time. -/
  focus : 0 ≤ T
  /-- Nonnegative endpoint of the time slab. -/
  endpoint : 0 ≤ U
  /-- Strictly positive pointwise representative on the slab. -/
  positive : ∀ t ∈ Icc 0 U, ∀ x v, 0 < F t x v
  /-- Strong trace, signed integrability, and entropy identity. -/
  trace : Moments.Trace ε U F

variable {ε T U B t : ℝ} {F : Gas}

/-- Measurability on a slab from continuity restricted to it. -/
theorem continuous_meas {g : ℝ × Phase → ℝ}
    (h : ContinuousOn g (Icc 0 U ×ˢ univ)) :
    AEStronglyMeasurable g (slab 0 U) := by
  rw [slab, Measure.restrict_prod_eq_prod_univ]
  exact h.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)

/-- The full unscaled collision source, as a function on spacetime. -/
def raw (F : Gas) (p : ℝ × Phase) := Q (F p.1 p.2.1) (F p.1 p.2.1) p.2.2

namespace MildData

/-- Joint continuity, including both boundary slices. -/
theorem joint (h : MildData ε T U B F) : Mild.Joint (Icc 0 U) F := h.continuous

/-- A measurable extension of the chosen representative. -/
theorem extension (h : MildData ε T U B F) :
    ∃ G : Gas, Moments.Joint G ∧ ∀ t ∈ Icc 0 U, G t = F t :=
  ⟨_, Moments.joint_extend h.endpoint h.continuous, fun _ ht => Moments.extend_eq F ht⟩

/-- The trace implies the local phase norm statement of Definition 2.1. -/
theorem local_phase (h : MildData ε T U B F) : Local 0 U F := by
  refine ⟨fun t ht _ hK => (h.joint.phase ht).continuousOn.integrableOn_compact hK, ?_⟩
  intro t ht K _
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
    ?_ (h.trace.continuous t ht)
  obtain ⟨A,_,hb⟩ := h.trace.bounded
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hd := (hb s hs).sub (hb t ht)
  rw [sub_sub_sub_cancel_right] at hd
  have h₀ := hd.exact_norm.lower zero_le_two
  have h₁ := (setIntegral_le_integral (s := K) h₀.integrable
    (ae_of_all _ (Moments.phaseWeight_nonneg _ _))).trans h₀.le
  simpa only [phaseWeight, Real.rpow_zero, one_mul, Pi.sub_apply] using h₁

/-- Both collision terms exist at almost every velocity for almost
every position, separately at each time. -/
theorem collision (h : MildData ε T U B F) (ht : t ∈ Icc 0 U) :
    ∀ᵐ x, Integrable (F t x) ∧ ∀ᵐ v,
      Integrable (QplusTerm (F t x) (F t x) v) collisionMeasure := by
  obtain ⟨_,_,hb⟩ := h.trace.bounded
  filter_upwards [(hb t ht).slices] with x hx
  have hm := hx.add Moments.equilibrium_moment
  have he : (F t - Moments.equilibrium) x + M = F t x := sub_add_cancel _ _
  rw [he] at hm
  have hv := hm.int zero_le_two
  exact ⟨hv, Moments.gain_int_ae hv hv⟩

/-- The signed collision source is absolutely integrable in spacetime. -/
theorem raw_int (h : MildData ε T U B F) : Integrable (raw F) (slab 0 U) := by
  obtain ⟨G,hG,he⟩ := h.extension
  have hm : AEStronglyMeasurable (raw F) (slab 0 U) := by
    refine (Measurable.aestronglyMeasurable (hG.collide hG)).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Icc)] with z hz
    simp only [raw, Moments.collision, he _ hz]
  refine h.trace.source.mono' hm (ae_of_all _ fun z => ?_)
  exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_rpow (Moments.bracket_one _) zero_le_two)

/-- Integrability of the second moment in spacetime after subtracting M. -/
theorem fluctuation_int (h : MildData ε T U B F) :
    Integrable (fun z : ℝ × Phase => phaseWeight 2 (F z.1 - Moments.equilibrium) z.2)
      (slab 0 U) := by
  obtain ⟨A,_,hb⟩ := h.trace.bounded
  have hi : IntegrableOn (fun _ => A) (Icc 0 U) := continuousOn_const.integrableOn_Icc
  have hm : ContinuousOn (fun z : ℝ × Phase => (F z.1 - Moments.equilibrium) z.2.1 z.2.2)
      (Icc 0 U ×ˢ univ) :=
    h.continuous.sub (continuous_M.comp continuous_snd.snd).continuousOn
  exact (Moments.phase_bounds (F := fun t => F t - Moments.equilibrium) (continuous_meas hm) hi
    ((ae_restrict_mem measurableSet_Icc).mono hb)).1

/-- The entropy inequality holds as an equality for this solution. Strict
positivity rules out infinite values of the local production density. -/
theorem entropy_law (h : MildData ε T U B F) : Entropy ε 0 U F := by
  refine ⟨h.trace.entropy_integrable, ?_, h.trace.production_integrable,
    h.trace.dissipation_integrable, fun t ht => (h.trace.identity t ht).le⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  refine ae_of_all _ fun z => ?_
  have hp := h.positive s hs z.1
  simp only [FinitePair, QplusTerm, mul_eq_zero, (hp _).ne']

end MildData

end BoltzmannBlowup.Fluid.Renormalized
