module

public import BoltzmannBlowup.Fluid.GaussianPulse.Curvature.Loss
public import BoltzmannBlowup.Fluid.GaussianPulse.Curvature.Slice
public import BoltzmannBlowup.Fluid.GaussianPulse.Data.Main
public import BoltzmannBlowup.Fluid.Conclusion.Density
public import BoltzmannBlowup.Fluid.GaussianPulse.Preparation.Main
public import BoltzmannBlowup.Fluid.Classical.Main
public import BoltzmannBlowup.Fluid.Mild.Attenuation
public import BoltzmannBlowup.Fluid.Moments.Results
public import BoltzmannBlowup.Fluid.Perturb.Main

/-!
# Curvature of the perturbed Gaussian series

The bound in Remark 3 holds at one of the two endpoints of every
sufficiently late dyadic window in `eq:diff`. It uses the spatial
bounds on the regular background, the leading part and the
integrated remainder. The factor in the lower bound can be chosen
uniformly over all sufficiently late starting indices of the pulse.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

open Mild Perturb

variable {S : Packets} {ε T U B c δ a k l : ℝ} {G : ℝ → Gas} {H F : Gas}

/-- Transfer the gap from the free series to the total density,
including the regular background and the residual. -/
theorem GapAt.perturbed (h : GapAt T H k) (hk : 0 < k)
    (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U)
    (hg : Regular.RegularFamily ε U G) (ha : a ∈ Regular.parameters ε)
    (hh : ∀ t ∈ Ico 0 T, Current.Slice H t)
    (hs : Classical.Regularity ε T F) (ho : Perturb.Output ε T (G a) H F)
    (hi : Moments.Integrated T (G a) (Mild.remainder ε T (G a) H F)) :
    GapAt T F (k/2) :=
  h.transfer_of_gradient hk hT (fun t ht => (hh t ht).rho_smooth)
    (fun _ ht => (Current.classical_slice hs ht).rho_smooth)
    (density_error hε hT hU hg ha hh hs ho hi)

/-- A total density gap and a lower bound at the phase origin
give the curvature bound. The upper bound for the density and the
spatial increment bound follow from the perturbation estimates. -/
theorem GapAt.breakdown_of_floor (h : GapAt T F k) (hk : 0 < k)
    (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U) (hU' : U ≤ T+1)
    (hB : 0 < B) (hδ : 0 ≤ δ) (hl : 0 < l) (hlo : ∀ t ∈ Ico (T/2) T, l ≤ F t 0 0)
    (hg : Regular.RegularFamily ε U G) (ha : a ∈ Regular.parameters ε)
    (hH : Pulse.Bounds ε T δ true H) (he : Perturbation ε T U B c δ true (G a) H F)
    (hs : Classical.Regularity ε T F) :
    AxisUnbounded 2 T F ∧ AxisUnbounded 3 T F ∧
      SecondDerivativeRateAt T F (k*l/(8*ε^2)) := by
  obtain ⟨_,L,hL⟩ := BoltzmannBlowup.Fluid.density_continuous hg hB.le hδ ha he
  obtain ⟨K,hK⟩ := Perturb.kernel hε hT.le hU'
  obtain ⟨A,hA⟩ := Perturb.solution_bound hg ha hT.le hU hδ hB hH he hK
  have hb (t) (ht : t ∈ Ico 0 T) := hL t ⟨ht.1,ht.2.le.trans hU⟩
  exact h.breakdown_floor hk hε hT hU hl hlo he hb hA hs.phase

/-- Compensated Gaussian perturbations inherit classical regularity
from the finite segments. The index is uniform over all choices of
regular background and parameter. -/
theorem regularity (S : Packets) (hε : 0 < ε) (hT : 0 < T) (b : Bool) :
    ∀ᶠ N in atTop, ∀ {U B c δ a d : ℝ} {G : ℝ → Gas} {u : Field} {F : Gas},
      T ≤ U → 0 < B → Regular.Background ε T U d u G → a ∈ Regular.parameters ε →
      Perturbation ε T U B c δ b (G a) (series ε T S (exponent b) N) F →
      Classical.Regularity ε T F := by
  have hd : exponent b ∈ Icc (-(1:ℝ)/256) (1/128) := ⟨exponent_lower b,exponent_upper b⟩
  filter_upwards [prepared_of_rapid S hε hT hd] with N hn U B c δ a d G u F hU hB hg ha he
  have h₀ : (0:ℝ) ∈ Icc 0 U := ⟨le_rfl,hT.le.trans hU⟩
  have hr : Classical.Rapid (Function.uncurry (G a 0)) := by
    refine ⟨hg.phase a ha 0 h₀,?_⟩
    intro m j
    obtain ⟨C,hC,hc⟩ := hg.velocity m j
    exact ⟨C,hC,hc a ha 0 h₀⟩
  obtain ⟨R,hR,hx⟩ := hg.support
  exact Classical.propagation hε hT hU hB.le he.toSolution
    (hn hr ⟨R,hR,hx a ha⟩ _ (Real.exp_pos _) he.initial)

/-- For any mild perturbation with the pre-focusing classical bounds,
the integrated and derivative estimates transfer the density gap. -/
theorem GapAt.of_mild (h : GapAt T H k) (hk : 0 < k)
    (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U) (hU' : U ≤ T+1)
    (hB : 0 < B) (hc : 0 < c) (hδ : 0 < δ)
    (hg : Regular.RegularFamily ε U G) (ha : a ∈ Regular.parameters ε)
    (hH : Pulse.Bounds ε T δ true H) (hh : ∀ t ∈ Ico 0 T, Current.Slice H t)
    (he : Perturbation ε T U B c δ true (G a) H F)
    (hs : Classical.Regularity ε T F) : GapAt T F (k/2) := by
  obtain ⟨_,_,hi⟩ := Moments.perturbation hε hT.le hU hU' le_rfl hg ha hB hc hδ hH he
  have hl := Mild.attenuation hε hT hU hU' hB hδ.le hg ha he
  have ho := Perturb.output hε hT hU hU' hB hδ.le hg ha hH he hs hl
  exact h.perturbed hk hε hT hU hg ha hh hs ho (hi ho.spatial)

/-- The exact Gaussian series produces the density gap and curvature
of the perturbed solution at the printed powers. Only estimates from
the regular, mild, classical, attenuation and integrated error steps
are used, independently of the current matching argument. -/
theorem perturbation_rate (hS : Slow S) (hε : 0 < ε) (hT : 0 < T) (hδ : 0 < δ) :
    ∃ k > (0:ℝ), ∀ᶠ N in atTop,
      let H := series ε T S (exponent true) N
      ∀ {U B c a d : ℝ} {G : ℝ → Gas} {u : Field} {F : Gas},
        T ≤ U → U ≤ T+1 → 0 < B → 0 < c → Regular.Background ε T U d u G →
        a ∈ Regular.parameters ε → Perturbation ε T U B c δ true (G a) H F →
        GapAt T F (k/2) ∧ AxisUnbounded 2 T F ∧ AxisUnbounded 3 T F ∧
          SecondDerivativeRateAt T F (k*c*M 0/(16*ε^2)) := by
  obtain ⟨k,hk,hgap⟩ := gapAt_series hS hε T
  refine ⟨k,hk,?_⟩
  filter_upwards [hgap,current_slice S hε T true,eventually_bounds hS hε hT true hδ,
    regularity S hε hT true] with N hN hsl hb hr
  dsimp only
  intro U B c a d G u F hU hU' hB hc hG ha he
  have hs := hr hU hB hG ha he
  have hg := hG.toRegularFamily
  have hd := hN.of_mild hk hε hT hU hU' hB hc hδ hg ha hb.1 hsl he hs
  have hlo (t) (ht : t ∈ Ico (T/2) T) : c * M 0 ≤ F t 0 0 := by
    have hu : t ∈ Icc 0 U := ⟨(half_pos hT).le.trans ht.1,ht.2.le.trans hU⟩
    simpa only [thermalTail_zero] using he.lower t hu 0 0
  obtain ⟨h₂,h₃,hrate⟩ := hd.breakdown_of_floor (half_pos hk) hε hT hU hU' hB hδ.le
    (mul_pos hc (M_pos 0)) hlo hg ha hb.1 he hs
  rw [show k/2*(c*M 0)/(8*ε^2) = k*c*M 0/(16*ε^2) by ring] at hrate
  exact ⟨hd,h₂,h₃,hrate⟩

/-- The explicit coefficient is positive and hence gives the
existential statement of the rate in Remark 3. -/
theorem CurvatureRate.of_coefficient (hε : 0 < ε) (hc : 0 < c) (hk : 0 < k)
    (h : SecondDerivativeRateAt T F (k*c*M 0/(16*ε^2))) :
    CurvatureRate T F := by
  have hm := M_pos 0
  exact ⟨_,by positivity,h⟩

end BoltzmannBlowup.Fluid.GaussianPulse
