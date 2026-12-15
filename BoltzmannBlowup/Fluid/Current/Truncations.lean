module

public import BoltzmannBlowup.Fluid.Current.Family
public import BoltzmannBlowup.Fluid.UniformPerturb.Compact
public import BoltzmannBlowup.Fluid.Mild.Truncations
public import BoltzmannBlowup.Fluid.PhasePulse.Main

/-!
# Uniform comparison on all finite sums and their limit

Sections 5 and 6 fix the constants before the initial temperature and
the cutoff indices of `eq:pulse`. For the actual sequence of packets,
`truncations` realizes `eq:control`, `eq:integrated`, `eq:error` and
`eq:rho` with this order of quantifiers.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid.Current

open Pulse

/-- The exact classical perturbations of all partial sums and of the full
pulse at one temperature parameter and one starting shell. -/
structure Truncations (ε T U B c K L C δ : ℝ) (b : Bool) (G : Gas) (S : Packets)
    (N : ℕ) (F : Gas) (P : ℕ → Gas) : Prop where
  /-- The exact solution with the full datum (5.1). -/
  gas : Mild.Perturbation ε T U B c δ b G (pulse ε T S (densityPower b) N) F
  /-- Estimates on the infinite series. -/
  full : Controlled ε T U K L C δ G (pulse ε T S (densityPower b) N) F
  /-- Mild solutions for the first J terms, with the same Gaussian lower bound. -/
  finite : ∀ J, Mild.Perturbation ε T U B c δ b G (cut ε T S (densityPower b) N J) (P J)
  /-- Estimates with the very same constants, for every J. -/
  bounds : ∀ J, Controlled ε T U K L C δ G (cut ε T S (densityPower b) N J) (P J)
  /-- Convergence to the full solution in the transported weight. -/
  limit : Mild.Converges atTop U (envelope ε T) P F

variable {ε T U d : ℝ} {G : ℝ → Gas} {u : Field}

/-- The temperature parameter and the upper cutoff are chosen last. The
common bounds apply on both density branches for every tracking family
and every sufficiently late lower cutoff. -/
theorem truncations (hε : 0 < ε) (hT : 0 < T) (hTU : T ≤ U) (hU : U ≤ T + 1)
    (hg : Regular.Background ε T U d u G) :
    ∃ B c K L C D : ℝ, 0 < B ∧ 0 < c ∧ 0 < K ∧ 0 < L ∧ 0 < C ∧ 0 < D ∧
      ∀ δ ∈ Ioc 0 D, ∀ {w : Field} {S : Packets}, Profile T w → Tracks T w S →
        ∀ᶠ N in atTop, ∀ b : Bool,
          Pulse.Output ε T w b δ (pulse ε T S (densityPower b) N) ∧
          ∀ a ∈ Regular.parameters ε, ∃ F P, Truncations ε T U B c K L C δ b (G a) S N F P := by
  obtain ⟨B,c,D,hB,hc,hD,hp⟩ := Mild.perturb hε hT hTU hU hg.toRegularFamily
  obtain ⟨K,L,C,hK,hL,hC,hu⟩ := uniform
    ⟨hε,hT,hTU,hU,hB,hD.le,hg.toRegularFamily⟩
  refine ⟨B,c,K,L,C,D,hB,hc,hK,hL,hC,hD,?_⟩
  intro δ hδ w S hw hS
  rw [eventually_all]
  intro b
  filter_upwards [S.ready_from,S.cut_bounds hε T b hδ.1,hS.output hε hT hw b hδ.1]
    with N hN hj hh
  refine ⟨hh,fun a ha => ?_⟩
  obtain ⟨F,hf⟩ := hp hδ.1.le hδ.2 hh.toBounds a ha
  have hr := Classical.perturbationRegularity hε hT hTU (hT.le.trans hTU) hB.le hg ha hh hf
  choose P hP using fun j => hp hδ.1.le hδ.2 (hj j) a ha
  refine ⟨F,P,hf,hu ha hc hδ.1.le hδ.2 hh.toBounds (.of_output hh) hf hr,hP,fun j => ?_,?_⟩
  · have hr' := UniformPerturb.compact_classical hε hT hTU hB.le hg ha (hj j)
      (cut_compact hε T S _ N j 0) (hP j)
    exact hu ha hc hδ.1.le hδ.2 (hj j) (.of_cut hε hN T _ j) (hP j) hr'
  · exact Mild.truncations_converge hε hT hU hB hf hP
      (fun j x v => hN.cut_le hε T (densityPower_upper b) j 0 x v)
      (fun _ hη => (hN.cut_converges hε T (densityPower_lower b)
        (densityPower_upper b) hη).mono fun _ h => h 0)

end BoltzmannBlowup.Fluid.Current
