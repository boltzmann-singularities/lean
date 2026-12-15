module

public import BoltzmannBlowup.Fluid.GaussianPulse.Curvature.Perturbation
public import BoltzmannBlowup.Fluid.GaussianPulse.Gap.Uniform
public import BoltzmannBlowup.Fluid.GaussianPulse.Floor.Main

/-!
# Normalisation of the curvature bound for Gaussian perturbations

A density gap and a lower bound at the origin independent of the
Knudsen number permit a unit coefficient in the curvature estimate
of Remark 3. The windows in `eq:diff` are kept exactly as printed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

open Mild

variable {S : Packets} {ε T U B c δ a k l : ℝ} {G : ℝ → Gas} {H F : Gas}

/-- A sufficient condition for unit coefficient, stated directly
in terms of the free density gap and a lower bound for the gas at
the phase origin on the last half of the time interval. -/
theorem GapAt.unit_rate_of_floor (h : GapAt T H k) (hk : 0 < k)
    (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U) (hU' : U ≤ T+1)
    (hB : 0 < B) (hc : 0 < c) (hδ : 0 < δ)
    (hg : Regular.RegularFamily ε U G) (ha : a ∈ Regular.parameters ε)
    (hH : Pulse.Bounds ε T δ true H) (hh : ∀ t ∈ Ico 0 T, Current.Slice H t)
    (he : Perturbation ε T U B c δ true (G a) H F)
    (hs : Classical.Regularity ε T F)
    (hl : 0 < l) (hlo : ∀ t ∈ Ico (T/2) T, l ≤ F t 0 0) (hsmall : 16*ε^2 ≤ k*l) :
    AxisUnbounded 2 T F ∧ AxisUnbounded 3 T F ∧ SecondDerivativeRate T F := by
  have hd := h.of_mild hk hε hT hU hU' hB hc hδ hg ha hH hh he hs
  obtain ⟨h₂,h₃,hrate⟩ := hd.breakdown_of_floor (half_pos hk) hε hT hU hU' hB hδ.le
    hl hlo hg ha hH he hs
  refine ⟨h₂,h₃,rate_one_iff.mp (hrate.mono ?_)⟩
  rw [le_div_iff₀ (by positivity)]
  linarith only [hsmall]

/-- Choose the Knudsen cutoff before any pulse tolerance, background
parameter or truncation. The two upper bounds on its square ensure
time for the origin lower bound and the desired curvature coefficient. -/
theorem curvature_cutoff (hT : 0 < T) (hk : 0 < k) (hl : 0 < l) :
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo 0 ε₀, ε^2 ≤ T/2 ∧ 16*ε^2 ≤ k*l := by
  refine ⟨Real.sqrt (min (T/2) (k*l/16)),by positivity,fun ε hε => ?_⟩
  obtain ⟨ha,hb⟩ := lt_min_iff.mp ((Real.lt_sqrt hε.1.le).mp hε.2)
  exact ⟨ha.le,by linarith only [hb]⟩

/-- With a given positive floor the unit rate holds for every
sufficiently late series, uniformly in the regular family and the
preparation parameter. The time condition is available for any
argument establishing the floor. -/
theorem unit_rate_series_of_floor (hS : Slow S) (hT : 0 < T) (hl : 0 < l) :
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo 0 ε₀, ∀ᶠ N in atTop,
      let H := series ε T S (exponent true) N
      ∀ {U B c δ a d : ℝ} {G : ℝ → Gas} {u : Field} {F : Gas},
        T ≤ U → U ≤ T+1 → 0 < B → 0 < c → 0 < δ → Regular.Background ε T U d u G →
        a ∈ Regular.parameters ε → Pulse.Bounds ε T δ true H →
        Perturbation ε T U B c δ true (G a) H F →
        (ε^2 ≤ T/2 → ∀ t ∈ Ico (T/2) T, l ≤ F t 0 0) →
        AxisUnbounded 2 T F ∧ AxisUnbounded 3 T F ∧ SecondDerivativeRate T F := by
  obtain ⟨k,hk,hgap⟩ := gapAt_uniform hS
  obtain ⟨ε₀,hε₀,hsmall⟩ := curvature_cutoff hT hk hl
  refine ⟨ε₀,hε₀,fun ε hε => ?_⟩
  obtain ⟨ht,hr⟩ := hsmall ε hε
  filter_upwards [hgap hε.1 T,current_slice S hε.1 T true,regularity S hε.1 hT true]
    with N hN hsl hs
  dsimp only
  intro U B c δ a d G u F hU hU' hB hc hδ hg ha hH he hlo
  exact hN.unit_rate_of_floor hk hε.1 hT hU hU' hB hc hδ hg.toRegularFamily ha hH hsl he
    (hs hU hB hg ha he) hl (hlo ht) hr

/-- Under the velocity $L^1$ bound at the spatial origin, the
Gaussian perturbations give the unit coefficient of the original
curvature statement. Both tolerances are chosen before the regular
family, its parameter, the pulse tolerance and the solution. -/
theorem unit_rate_series (hS : Slow S) (hT : 0 < T) :
    ∃ η > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo 0 ε₀, ∀ᶠ N in atTop,
      let H := series ε T S (exponent true) N
      ∀ {U B c δ a d : ℝ} {G : ℝ → Gas} {u : Field} {F : Gas},
        T ≤ U → U ≤ T+1 → 0 < B → 0 < c → 0 < δ → Regular.Background ε T U d u G →
        a ∈ Regular.parameters ε → Pulse.Bounds ε T δ true H →
        Perturbation ε T U B c δ true (G a) H F →
        (∀ t ∈ Ico 0 T, (∫ v, |F t 0 v - M v|) ≤ η) →
        AxisUnbounded 2 T F ∧ AxisUnbounded 3 T F ∧ SecondDerivativeRate T F := by
  obtain ⟨l,hl,η,hη,hfloor⟩ := positive_floor
  obtain ⟨ε₀,hε₀,hr⟩ := unit_rate_series_of_floor hS hT hl
  refine ⟨η,hη,ε₀,hε₀,fun ε hε => ?_⟩
  filter_upwards [hr ε hε] with N hn
  dsimp only
  intro U B c δ a d G u F hU hU' hB hc hδ hg ha hH he hclose
  refine hn hU hU' hB hc hδ hg ha hH he fun ht => ?_
  exact hfloor hε.1 ht hU hB.le he.toSolution
    (fun t h v => (he.positive t ⟨h.1,h.2.le.trans hU⟩ 0 v).le) hclose

end BoltzmannBlowup.Fluid.GaussianPulse
