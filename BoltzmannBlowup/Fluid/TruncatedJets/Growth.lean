module

public import BoltzmannBlowup.Fluid.TruncatedJets.Scheme
public import BoltzmannBlowup.Fluid.TruncatedJets.Value

/-!
# Closed-interval smoothness in the phase variables

§5.2, `eq:control`. Each finite truncation satisfies the mild and differential
equations with an arbitrary later reference time in its envelope. Thus
the phase regularity argument works uniformly through the true focus,
with constants depending on the truncation. At this stage phase jet m
is allowed to grow like the m-th power of the position radius.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket bracket_le_norm)
open BoltzmannBlowup.Fluid.Classical (jet)
namespace BoltzmannBlowup.Fluid.TruncatedJets


variable {ε T U τ B c δ d a : ℝ} {F H : Gas} {G : ℝ → Gas} {u : Field} {bounded : Bool}

/-- Phase smoothness with joint continuity up to the endpoints and a preliminary
polynomial bound for every derivative. -/
structure Growth (U : ℝ) (F : Gas) : Prop where
  /-- Phase derivatives are unrestricted, also on the last time slice. -/
  phase : ∀ t ∈ Icc 0 U, ContDiff ℝ ∞ (Function.uncurry (F t))
  /-- The phase jets are continuous in all variables. -/
  continuous : ∀ m, ContinuousOn (Function.uncurry (jet m F)) (Icc 0 U ×ˢ univ)
  /-- Polynomial derivative loss at infinity. -/
  growth : ∀ m, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 U, ∀ z : Phase, ‖jet m F t z‖ ≤ C * (1 + ‖z‖)^m

/-- Choosing an arbitrary new reference time in the envelope for a solution with
sufficient velocity decay. In particular the flow derivative also exists at the
original reference time. -/
theorem change_reference (hε : 0 < ε) (hu : 0 ≤ U) (hτ : U < τ)
    (hf : Mild.Solution ε T U B F) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ t ∈ Icc 0 U, ∀ x v, |F t x v| ≤ D * bracket v ^ (-(↑(6:ℕ) : ℝ))) :
    Mild.Solution ε τ U D F := by
  have hw : Mild.Weighted ε τ U D F := by
    refine ⟨hf.continuous,fun t ht x v => (h t ht x v).trans ?_⟩
    rw [← tail_eq]
    exact mul_le_mul_of_nonneg_left ((Classical.inverse_le_weight ε τ t x v).trans
      (Classical.weight_le ε τ t x v)) hD
  obtain ⟨C,hc⟩ := Mild.kernel_bounds (U := U) hε (hu.trans hτ.le) (by linarith)
  have hs := hc.signed_source hε hD hw
  refine ⟨hf.continuous,hw.bound,hf.integrable,hf.mild,fun t ht hne y v => ?_⟩
  have hd := Mild.primitive_deriv (hs.joint.line ε y v) (hf.integrable y v)
    (show t ∈ Mild.regularTimes τ U from ⟨ht,hne⟩)
  exact (hd.const_add (F 0 y v)).congr (fun s hs => hf.mild s hs y v) (hf.mild t ht y v)

/-- The initial datum of any exact finite cut satisfies the smooth data estimates
for every reference time. -/
theorem finite_data (hu : 0 ≤ U) (hg : Regular.Background ε T U d u G)
    (ha : a ∈ Regular.parameters ε) (hh : Pulse.Bounds ε T δ bounded H)
    (hc : HasCompactSupport (Function.uncurry (H 0)))
    (hf : Mild.Perturbation ε T U B c δ bounded (G a) H F) (τ : ℝ) :
    Classical.Data ε τ F (fun _ => F) := by
  have hz : (0:ℝ) ∈ Icc 0 U := ⟨le_rfl,hu⟩
  have hg₀ : Classical.Rapid (Function.uncurry (G a 0)) := by
    refine ⟨hg.phase a ha 0 hz,fun m k => ?_⟩
    obtain ⟨L,hL,hl⟩ := hg.velocity m k
    exact ⟨L,hL,hl a ha 0 hz⟩
  have hr : Classical.Rapid (Function.uncurry (F 0)) := by
    have he : Function.uncurry (F 0) = (fun z : Phase =>
        Function.uncurry (G a 0) z + Real.exp (T/ε^2) * Function.uncurry (H 0) z) :=
      funext fun _ => hf.initial _ _
    rw [he]
    exact hg₀.combine (Classical.compact_rapid (hh.smooth 0) hc) (Real.exp_pos _).le
  obtain ⟨R,hR,hg'⟩ := hg.support
  have hk : IsCompact (tsupport (Function.uncurry (H 0))) := hc
  obtain ⟨L,hL⟩ := hk.exists_bound_of_continuousOn (f := fun z : Phase => z.1)
    continuous_fst.continuousOn
  have hP : 0 < max R (L+1) := lt_max_of_lt_left hR
  suffices hs : ∀ x v, max R (L+1) ≤ ‖x‖ → F 0 x v = M v by
    refine Classical.Data.of_joint (fun _ => hr) (fun η hη => .of_forall fun _ x v => ?_)
      (fun m => ?_) (fun m => ?_)
    · rw [sub_self,abs_zero]
      exact mul_nonneg hη.le (Gain.envelope_pos ..).le
    · obtain ⟨K,hK,hk⟩ := hr.ordinary ε τ m
      exact ⟨K,hK,fun _ => hk⟩
    · obtain ⟨K,hK,hk⟩ := hr.joint hP hs ε τ m
      exact ⟨K,hK,fun _ => hk⟩
  intro x v hx
  have hne : (x,v) ∉ tsupport (Function.uncurry (H 0)) := by
    intro hs
    have hl : ‖x‖ ≤ L := hL (x,v) hs
    exact (lt_add_one L).not_ge ((max_le_iff.mp hx).2.trans hl)
  have he : H 0 x v = 0 := image_eq_zero_of_notMem_tsupport (f := Function.uncurry (H 0)) hne
  rw [hf.initial,hg' _ ha x v (max_le_iff.mp hx).1,he,mul_zero,add_zero]

/-- Before the reference time, every phase derivative has at most polynomial growth. -/
theorem growth (hε : 0 < ε) (hu : 0 ≤ U) (hτ : U < τ) (hB : 0 < B)
    (hf : Mild.Solution ε τ U B F) (hg : Classical.Data ε τ F (fun _ => F)) :
    Growth U F := by
  obtain ⟨q,_,_⟩ := exact_scheme hε hu hτ hB hf hg
  obtain ⟨_,he⟩ := Classical.estimates hε hu hτ
  obtain ⟨hp,hc,h⟩ := q.regular hε hu hτ he hf.continuous
  refine ⟨hp,hc,fun m => ?_⟩
  obtain ⟨D,hD,hd⟩ := h m
  refine ⟨2*D,by positivity,fun t ht z => ?_⟩
  have hb := (bracket_le_norm z.1).trans (add_le_add le_rfl (norm_fst_le z))
  have hw := (Classical.weight_le ε τ t z.1 z.2).trans (Gain.envelope_le_two ..)
  exact (hd t ht z.1 z.2).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bracket_pos z.1).le hb m) hD)
      hw (Classical.weight_pos ..).le (by positivity)).trans_eq (by ring))

/-- The same phase regularity holds through the given slab for all compact pulses. -/
theorem finite_growth (hε : 0 < ε) (hT : 0 < T) (hTU : T ≤ U) (hU : U ≤ T + 1)
    (hg : Regular.Background ε T U d u G) (ha : a ∈ Regular.parameters ε) (hB : 0 < B)
    (hh : Pulse.Bounds ε T δ bounded H) (hc : HasCompactSupport (Function.uncurry (H 0)))
    (hf : Mild.Perturbation ε T U B c δ bounded (G a) H F) : Growth U F := by
  obtain ⟨D,hD,hd⟩ := Mild.finite_power hε hT hTU hU hg.toRegularFamily ha hB hh hc hf 6
  have hu := hT.le.trans hTU
  have hτ := lt_add_one U
  exact growth hε hu hτ hD (change_reference hε hu hτ hf.toSolution hD.le hd)
    (finite_data hu hg ha hh hc hf _)

end BoltzmannBlowup.Fluid.TruncatedJets
