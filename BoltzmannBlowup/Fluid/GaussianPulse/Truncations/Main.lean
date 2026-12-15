module

public import BoltzmannBlowup.Fluid.GaussianPulse.Truncations.Result
public import BoltzmannBlowup.Fluid.GaussianPulse.Data.Main

/-!
# Exact upper truncations of the original Gaussian pulse

For §5.2 (`eq:control`), construct actual nonlinear solutions from the
finite sums of (3.4), with a common envelope and all the conclusions of
`TruncatedJets.Result`. Each fixed upper cut is smooth through the focus.
The full solution is recovered in the transported norm and, on shorter
intervals, in the position-weighted norms of all phase derivatives.
-/

@[expose] public section
noncomputable section

open Set Filter

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse
open BoltzmannBlowup.Fluid.Regular (parameters)

variable {ε T U d : ℝ} {S : Packets} {u : Field} {G : ℝ → Gas}

/-- Existence, individual full-slab regularity and convergence in every
pre-focus derivative norm for the genuine Gaussian upper truncations.
The perturbation constants are chosen before both shell cutoffs and
before the background parameter. -/
theorem truncations (hS : Slow S) (hε : 0 < ε) (hT : 0 < T) (hTU : T ≤ U)
    (hU : U ≤ T+1) (hg : Regular.Background ε T U d u G) :
    ∃ B c δ₀ : ℝ, 0 < B ∧ 0 < c ∧ 0 < δ₀ ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
      ∀ b : Bool, ∀ᶠ N in atTop,
        let H := series ε T S (exponent b) N
        let J := segment ε T S (exponent b) N
        Pulse.Bounds ε T δ b H ∧ (∀ j, Pulse.Bounds ε T δ b (J j)) ∧
        ∀ a ∈ parameters ε, ∃ (F : Gas) (P : ℕ → Gas),
          Mild.Perturbation ε T U B c δ b (G a) H F ∧
          (∀ j, Mild.Perturbation ε T U B c δ b (G a) (J j) (P j)) ∧
          TruncatedJets.Result ε T U F P := by
  obtain ⟨B,c,δ₀,hB,hc,hδ₀,hp⟩ := Mild.perturb hε hT hTU hU hg.toRegularFamily
  refine ⟨B,c,δ₀,hB,hc,hδ₀,fun {δ} hδ hs b => ?_⟩
  have hd : exponent b ∈ Icc (-(1:ℝ)/256) (1/128) := ⟨exponent_lower b,exponent_upper b⟩
  filter_upwards [eventually_bounds hS hε hT b hδ,Truncations.result S hε hT hd]
    with N hn hr
  refine ⟨hn.1,hn.2,fun a ha => ?_⟩
  obtain ⟨F,hf⟩ := hp hδ.le hs hn.1 a ha
  choose P hP using (fun j => hp hδ.le hs (hn.2 j) a ha)
  exact ⟨F,P,hf,hP,hr hTU hU hB hg ha hf.initial hf.toSolution
    (fun j => (hP j).initial) (fun j => (hP j).toSolution)⟩

end BoltzmannBlowup.Fluid.GaussianPulse
