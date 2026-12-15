module

public import BoltzmannBlowup.Fluid.FocusTrace.Bounded
public import BoltzmannBlowup.Fluid.FocusTrace.Shape
public import BoltzmannBlowup.Fluid.Classical.Main
public import BoltzmannBlowup.Fluid.Conclusion.Equation

/-!
# The singularity on the actual tails used for the fluid construction

For `eq:pulse` and `th:main` (iv), the same pulse yields the two-sided
rates in physical time, the exceptional moment at the trace, and the
velocity profile of the time increment on the concentrating branch.
The numerical exponents below refer to the compactly cut off packets.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace BoltzmannBlowup.Fluid

namespace FocusTrace

variable {ε T U B c d a δ : ℝ} {b : Bool} {F H : Gas} {G : ℝ → Gas} {u w : Field}

/-- Power of the density in the remaining time in the concentrating case. -/
theorem concentration_exponent : exponent false 0 = 6/2965 := by
  norm_num [exponent,growth,Pulse.α,Pulse.κ,Pulse.β,Pulse.densityPower]

/-- Physical growth exponents for the absolute first velocity moment. -/
theorem Observed.speed_rate (h : Observed T b F) :
    Law T (if b then 791049/1518080 else 1563/2965) (fun t => ∫ v, ‖v‖ * F t 0 v) := by
  have he : (if b then (791049:ℝ)/1518080 else 1563/2965) =
      (1+Pulse.κ-Pulse.densityPower b)/Pulse.α := by
    cases b <;> norm_num [Pulse.α,Pulse.κ,Pulse.β,Pulse.densityPower]
  rw [he]
  exact h.first_rate

/-- The full trace conclusions, including the distinction between the
two types of time regularity in the construction. -/
structure Endpoint (ε T U : ℝ) (b : Bool) (F : Gas) : Prop extends Result T b F where
  /-- Approaching the focus from any direction, the absolute first
  moment tends to positive infinity on either branch. -/
  first : Tendsto (fun z : ℝ × Vel => ∫ v, ‖v‖ * F z.1 z.2 v) (approach T) atTop
  /-- The density also diverges along every approach in the concentrating case. -/
  number : b = false → Tendsto (Function.uncurry (rho F)) (approach T) atTop
  /-- The time derivative has a velocity profile after division by the density. -/
  loss : b = false → LossProfile ε T F
  /-- The normalized time increments converge with a polynomial velocity weight. -/
  increment : b = false → IncrementProfile T F
  /-- Two-sided bounds for the actual partial time derivative and time
  increment at every fixed velocity, with velocity-dependent constants. -/
  orders : b = false → ∀ v,
    Law T (6/2965) (fun t => -deriv (fun s => F s 0 v) t) ∧
    Cusp T (2959/2965) (fun t => F t 0 v)
  /-- The bounded branch has a continuous transport derivative through T. -/
  transport : b = true → Through ε U F

/-- Exact density rate in physical time. -/
theorem Endpoint.density_rate (h : Endpoint ε T U false F) :
    Law T (6/2965) (fun t => rho F t 0) := by
  rw [← concentration_exponent]
  exact h.density

/-- Positivity, the nonlinear estimates and classical regularity all hold
for the very same perturbation, giving the additional trace conclusions. -/
theorem endpoint (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U) (hU' : U ≤ T+1)
    (hG : Regular.Background ε T U d u G) (ha : a ∈ Regular.parameters ε)
    (hB : 0 < B) (hc : 0 < c) (hδ : 0 ≤ δ) (hH : Pulse.Output ε T w b δ H)
    (hF : Mild.Perturbation ε T U B c δ b (G a) H F)
    (ho : Observed T b H) (h₀ : b = true → rho F T 0 = 1) :
    Endpoint ε T U b F := by
  have hg := hG.toRegularFamily
  have h := result hε hT hU hg ha hB hc hδ hH.toBounds hF ho h₀
  have hp : ∀ t ∈ Icc 0 T, ∀ x v, 0 ≤ F t x v :=
    fun _ ht _ _ => (hF.positive _ ⟨ht.1,ht.2.trans hU⟩ _ _).le
  have hv := h.speed_diverges hT.le hU hF.toSolution hp
  cases b
  · have hr := Classical.perturbationRegularity hε hT hU (hT.le.trans hU) hB.le hG ha hH hF
    have he := perturbed_classical hε hT hU hU' hB.le hF hr
    obtain ⟨K,hK⟩ := Perturb.kernel hε hT.le hU'
    obtain ⟨A,hA⟩ := Perturb.solution_bound hg ha hT.le hU hδ hB hH.toBounds hF hK
    have hl := h.uniform_loss hε hT.le hU hF.toSolution hA he hp
    have hs := hF.positive T ⟨hT.le,hU⟩ 0
    refine ⟨h,hv,fun _ => h.density_diverges hT.le hU hF.toSolution hp,fun _ => hl,
      fun _ => hl.increment hε hT hU hB.le hF.toSolution he h.toObserved (hs 0),?_,by simp⟩
    intro _ v
    rw [show (2959:ℝ)/2965 = 1-6/2965 by norm_num,← concentration_exponent]
    exact ⟨hl.rate hε hT h.toObserved (hs v),hl.cusp hε hT hU hF.toSolution he h.toObserved (hs v)⟩
  exact ⟨h,hv,by simp,by simp,by simp,by simp,fun _ => through hg ha hB.le hδ hF⟩

end FocusTrace

namespace Pulse

/-- For fixed parameters, all sufficiently late tails obey the full free
estimates. Every normalized perturbation of such a tail on the regular
background then has the stronger trace and time regularity properties. -/
theorem Tracks.eventually_endpoint {ε T U δ d : ℝ} {S : Packets}
    {u w : Field} {G : ℝ → Gas} (hS : Tracks T w S) (hε : 0 < ε) (hT : 0 < T)
    (hU : T ≤ U) (hU' : U ≤ T+1) (hG : Regular.Background ε T U d u G)
    (hw : Profile T w) (b : Bool) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, let H := pulse ε T S (densityPower b) N
      Output ε T w b δ H ∧ peakMoment (H 0) = ⊤ ∧ FocusTrace.Observed T b H ∧
      ∀ a ∈ Regular.parameters ε, ∀ B > (0:ℝ), ∀ c > (0:ℝ), ∀ F,
        Mild.Perturbation ε T U B c δ b (G a) H F →
        (b = true → rho F T 0 = 1) → FocusTrace.Endpoint ε T U b F := by
  filter_upwards [hS.output hε hT hw b hδ,S.ready_from] with N hn hr
  have ho := FocusTrace.observed hr hε T b
  exact ⟨hn,hr.peak hε T (densityPower_upper b),ho,fun _ ha _ hB _ hc _ hF h₀ =>
    FocusTrace.endpoint hε hT hU hU' hG ha hB hc hδ.le hn hF ho h₀⟩

end Pulse

end BoltzmannBlowup.Fluid
