module

public import BoltzmannBlowup.Fluid.GaussianPulse.Uniform.Free
public import BoltzmannBlowup.Fluid.GaussianPulse.Truncations.Main
public import BoltzmannBlowup.Fluid.Current.Family

/-!
# Uniform current comparison on all Gaussian cuts

Sections 5 and 6, `eq:control`, `eq:integrated`, `eq:error` and `eq:rho`.
The pointwise, moment and current constants are chosen before the pulse
tolerance, the temperature parameter and the two cutoff indices. They apply
to the actual nonlinear solutions whose phase derivatives converge in §5.2.
-/

@[expose] public section
noncomputable section

open Set Filter

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse
open BoltzmannBlowup.Fluid.Regular (parameters)

variable {ε T U d B D : ℝ} {u : Field} {G : ℝ → Gas}

namespace Uniform

/-- The estimates on the complete series and on its first `j` terms, together
with convergence of the same solutions on the full slab and of all their
weighted phase derivatives before the focus. -/
structure Result (ε T U B c K L C δ : ℝ) (b : Bool) (A : Gas) (S : Packets)
    (N : ℕ) (F : Gas) (P : ℕ → Gas) : Prop extends TruncatedJets.Result ε T U F P where
  /-- Perturbation by the complete series. -/
  gas : Mild.Perturbation ε T U B c δ b A (series ε T S (exponent b) N) F
  /-- Comparison estimates for the full solution. -/
  full : Current.Controlled ε T U K L C δ A (series ε T S (exponent b) N) F
  /-- Perturbations by the actual Gaussian upper cuts, with the same background. -/
  finite_gas : ∀ j, Mild.Perturbation ε T U B c δ b A (segment ε T S (exponent b) N j) (P j)
  /-- The same three comparison constants work at every upper cutoff. -/
  bounds : ∀ j, Current.Controlled ε T U K L C δ A (segment ε T S (exponent b) N j) (P j)

/-- Choose three constants for any family of solutions satisfying the
given perturbation bounds. The first shell need only be sufficiently
late for the free estimates and the initial preparation. -/
theorem estimates (hε : 0 < ε) (hT : 0 < T) (hTU : T ≤ U) (hU : U ≤ T+1)
    (hg : Regular.Background ε T U d u G) (hB : 0 < B) (hD : 0 ≤ D) :
    ∃ K L C : ℝ, 0 < K ∧ 0 < L ∧ 0 < C ∧
      ∀ δ ∈ Ioc 0 D, ∀ {w : Field} {S : Packets}, Profile T w → Slow S → Tracks T w S →
        ∀ᶠ N in atTop, ∀ b : Bool,
          let H := series ε T S (exponent b) N
          let J := segment ε T S (exponent b) N
          Pulse.Bounds ε T δ b H ∧ (∀ j, Pulse.Bounds ε T δ b (J j)) ∧
          ∀ a ∈ parameters ε, ∀ {c : ℝ} {F : Gas} {P : ℕ → Gas}, 0 < c →
            Mild.Perturbation ε T U B c δ b (G a) H F →
            (∀ j, Mild.Perturbation ε T U B c δ b (G a) (J j) (P j)) →
            Result ε T U B c K L C δ b (G a) S N F P := by
  obtain ⟨K,L,C,hK,hL,hC,hu⟩ := Current.uniform
    ⟨hε,hT,hTU,hU,hB,hD,hg.toRegularFamily⟩
  refine ⟨K,L,C,hK,hL,hC,?_⟩
  intro δ hδ w S hw hS hp
  rw [eventually_all]
  intro b
  have hd : exponent b ∈ Icc (-(1:ℝ)/256) (1/128) := ⟨exponent_lower b,exponent_upper b⟩
  filter_upwards [Data.eventually_valid S,eventually_bounds hS hε hT b hδ.1,
    free hε hT hw hS hp b,Truncations.result S hε hT hd] with N hv hn hh hr
  refine ⟨hn.1,hn.2,?_⟩
  intro a ha c F P hc hf hP
  have hj := hr hTU hU hB hg ha hf.initial hf.toSolution
    (fun j => (hP j).initial) (fun j => (hP j).toSolution)
  refine ⟨hj,hf,hu ha hc hδ.1.le hδ.2 hn.1 hh.1 hf hj.regularity,hP,fun j => ?_⟩
  have hi := Truncations.segment_data hε hT hd.2 hv (hT.le.trans hTU) hg ha j (hP j).initial T
  have hs := Classical.propagation hε hT hTU hB.le (hP j).toSolution hi
  exact hu ha hc hδ.1.le hδ.2 (hn.2 j) (hh.2 j) (hP j) hs

end Uniform

/-- For either prescribed density behaviour, choose exact solutions for the
full Gaussian pulse and every upper cut with common comparison constants.
The constants precede both the choice of tracking packets and the scalar
temperature, and the lower cutoff works for both branches. -/
theorem uniform_truncations (hε : 0 < ε) (hT : 0 < T) (hTU : T ≤ U) (hU : U ≤ T+1)
    (hg : Regular.Background ε T U d u G) :
    ∃ B c K L C D : ℝ, 0 < B ∧ 0 < c ∧ 0 < K ∧ 0 < L ∧ 0 < C ∧ 0 < D ∧
      ∀ δ ∈ Ioc 0 D, ∀ {w : Field} {S : Packets}, Profile T w → Slow S → Tracks T w S →
        ∀ᶠ N in atTop, ∀ b : Bool,
          let H := series ε T S (exponent b) N
          let J := segment ε T S (exponent b) N
          Pulse.Bounds ε T δ b H ∧ (∀ j, Pulse.Bounds ε T δ b (J j)) ∧
          ∀ a ∈ parameters ε, ∃ F P, Uniform.Result ε T U B c K L C δ b (G a) S N F P := by
  obtain ⟨B,c,D,hB,hc,hD,hp⟩ := Mild.perturb hε hT hTU hU hg.toRegularFamily
  obtain ⟨K,L,C,hK,hL,hC,hu⟩ := Uniform.estimates hε hT hTU hU hg hB hD.le
  refine ⟨B,c,K,L,C,D,hB,hc,hK,hL,hC,hD,?_⟩
  intro δ hδ w S hw hS ht
  filter_upwards [hu δ hδ hw hS ht] with N hn b
  obtain ⟨hh,hj,hr⟩ := hn b
  refine ⟨hh,hj,fun a ha => ?_⟩
  obtain ⟨F,hf⟩ := hp hδ.1.le hδ.2 hh a ha
  choose P hP using fun j => hp hδ.1.le hδ.2 (hj j) a ha
  exact ⟨F,P,hr a ha hc hf hP⟩

end BoltzmannBlowup.Fluid.GaussianPulse
