module

public import BoltzmannBlowup.Fluid.Classical.Main
public import BoltzmannBlowup.Fluid.Conclusion.Bounded
public import BoltzmannBlowup.Fluid.Conclusion.Choose
public import BoltzmannBlowup.Fluid.Conclusion.Initial
public import BoltzmannBlowup.Fluid.Conclusion.Ready
public import BoltzmannBlowup.Fluid.Current.Comparison
public import BoltzmannBlowup.Fluid.FocusTrace.Main
public import BoltzmannBlowup.Fluid.Mild.Attenuation
public import BoltzmannBlowup.Fluid.Moments.Results
public import BoltzmannBlowup.Fluid.Perturb.Main

/-!
# Both alternatives at a fixed scale

With the regular family at hand, the choice of a pulse yields
three solutions at one Knudsen number. We retain the bounds on the
continuation interval and the initial moment errors for Remarks 3–4.
Theorem 1, `th:main`, §6 after `eq:diff`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

open BoltzmannBlowup.Fluid.Regular

variable {ε T U S d : ℝ} {u w : Field} {G : ℝ → Gas}

/-- All properties of one of the singular solutions before diagonal extraction. -/
structure Focused (ε T U S d : ℝ) (u w : Field) (b : Bool) (F : Gas) : Prop
    extends Ready ε T S d u F where
  /-- The singular current has the prescribed profile. -/
  matching : Matches ε T w F
  /-- The forward mild solution continues across T. -/
  continued : Continued ε T F
  /-- The branch-dependent assertion on density and breakdown. -/
  behaviour : if b then BoundedDensity ε T w F else Concentrates T F
  /-- The moment of the spatial supremum in the introductory observation diverges. -/
  heavy : Heavy F
  /-- Moment integrals, the time cusp and transport across the bounded focus. -/
  origin : FocusTrace.Endpoint ε T U b F
  /-- The mild equation, entropy and positivity bounds on the longer interval. -/
  extended : Moments.Trace ε U F ∧ ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ Mild.Solution ε T U B F ∧
    ∀ t ∈ Icc 0 U, ∀ x v, c * thermalTail c v ≤ F t x v
  /-- Initial and pre-focusing error bounds relative to a regular comparison solution. -/
  comparison : ∃ G : ℝ → Gas, Background ε T U d u G ∧
    ∃ a ∈ parameters ε, Small ε S (G a) F


/-- The two singular solutions, retaining the parameter, the pulse
and the exact identity for the perturbed datum (5.1). -/
theorem focused_perturbation (hε : 0 < ε) (hT : 0 < T) (hU : T < U) (hU' : U ≤ T+1)
    (hS : S ∈ Ico 0 T) (hu : Continuous (u 0)) (hG : Background ε T U d u G)
    (hw : Profile T w) (b : Bool) : ∃ F, Focused ε T U S d u w b F ∧
      ∃ a ∈ parameters ε, ∃ δ > (0:ℝ), ∃ H : Gas, Incoming ε T w b δ H ∧
        (b = false → a = 0) ∧ ∀ x v, F 0 x v = G a 0 x v + Real.exp (T / ε ^ 2) * H 0 x v := by
  obtain ⟨B,c,δ,a,H,F,hB,hc,hδ,ha,hin,hF,hs,hh,hzero,h₀⟩ :=
    choose_perturbation hε hT hU.le hU' hS hG hw b
  have hg := hG.toRegularFamily
  have hH := hin.toOutput
  have hi := perturbed_initial hT hU.le hg ha hH hF
  have hr := Classical.perturbationRegularity hε hT hU.le (hT.trans hU).le hB.le hG ha hH hF
  have he := perturbed_classical hε hT hU.le hU' hB.le hF hr
  obtain ⟨ht,-,hd⟩ := Moments.perturbation hε hT.le hU.le hU' le_rfl hg ha
    hB hc hδ hH.toBounds hF
  have hk := Mild.attenuation hε hT hU.le hU' hB hδ.le hg ha hF
  have hp := Perturb.output hε hT hU.le hU' hB hδ.le hg ha hH.toBounds hF hr hk
  have hj := Current.comparison hε hT hU.le hU.le hB.le hδ.le hw hg ha hH hF hr hp (hd hp.spatial)
  refine ⟨F,?_,a,ha,δ,hδ,H,hin,hzero,hF.initial⟩
  refine ⟨ready hε hT hU.le hS.2 hu hG ha hs hi he (ht.mono hU.le),hj.matches hT hw,
    perturbed_continued hε hT hU hU' hB.le hF ht,?_,hh,
    FocusTrace.endpoint hε hT hU.le hU' hG ha hB hc hδ.le hH hF hin.origin h₀,
    ⟨ht,B,c,hB,hc,hF.toSolution,hF.lower⟩,⟨G,hG,a,ha,hs⟩⟩
  cases b with
  | false => exact concentrates hε hT hU.le hB.le hc hH hF he
  | true => exact bounded_density hε hT hU.le hU' hB hc hδ.le hw hg ha hH hF hr hj (h₀ rfl)

/-- The two singular solutions at a single Knudsen number. -/
theorem focused (hε : 0 < ε) (hT : 0 < T) (hU : T < U) (hU' : U ≤ T+1)
    (hS : S ∈ Ico 0 T) (hu : Continuous (u 0)) (hG : Background ε T U d u G)
    (hw : Profile T w) (b : Bool) : ∃ F, Focused ε T U S d u w b F := by
  obtain ⟨F,hf,_⟩ := focused_perturbation hε hT hU hU' hS hu hG hw b
  exact ⟨F,hf⟩

/-- The regular comparison uses zero thermal amplitude. -/
theorem through_zero (hε : 0 < ε) (hT : 0 < T) (hU : T < U)
    (hS : S < T) (hu : Continuous (u 0)) (hG : Background ε T U d u G) :
    Ready ε T S d u (G 0) ∧ SmoothThrough ε T (G 0) := by
  have ha := zero_parameter ε
  have hg := hG.toRegularFamily
  exact ⟨ready hε hT hU.le hS hu hG ha (small_refl _ _ _)
    (hg.initial (hT.trans hU).le ha) (hg.classical hU.le ha)
    (Moments.regular_trace hε hT.le hU.le hg ha),hg.smooth_through hU ha⟩

/-- The smooth comparison solution uses the very same Knudsen number. -/
theorem through (hε : 0 < ε) (hT : 0 < T) (hU : T < U)
    (hS : S < T) (hu : Continuous (u 0)) (hG : Background ε T U d u G) :
    ∃ F, Ready ε T S d u F ∧ SmoothThrough ε T F :=
  ⟨G 0, through_zero hε hT hU hS hu hG⟩

end BoltzmannBlowup.Fluid
