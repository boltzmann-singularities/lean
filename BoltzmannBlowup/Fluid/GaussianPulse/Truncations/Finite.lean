module

public import BoltzmannBlowup.Fluid.GaussianPulse.Truncations.Datum

/-!
# The actual solution with one Gaussian upper cutoff

The finite solution in §5.2 (`eq:control`) is smooth on the full slab.
An auxiliary focusing time gives polynomial growth bounds. Comparing
with the regular gas and removing the spatial cap gives rapid phase
decay of the values. Interpolation then gives every weighted derivative.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Truncations

open Pulse
open BoltzmannBlowup.Fluid.Regular (parameters)

variable {ε T U B c δ d a : ℝ} {S : Packets} {N : ℕ} {u : Field}
  {G : ℝ → Gas} {F : Gas} {b : Bool}

/-- All polynomial phase weights for the initial difference, uniformly
in the spatial cap at fixed upper cutoff. -/
theorem initial_weight {A : Gas} (hε : 0 < ε) (hT : 0 < T) (hd : d ≤ 1/128)
    (hv : Data.Valid S N) (j : ℕ) (hi : Mild.Initial ε T A (segment ε T S d N j) F)
    (k : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ R : ℝ, ∀ x v,
      |(F - A) 0 x v| ≤ L * TruncatedJets.weight k R 0 x v := by
  obtain ⟨D,hD,h⟩ := segment_weight hε hT hd hv j k
  have hc := Real.exp_pos (T / ε^2)
  refine ⟨Real.exp (T / ε^2) * D,by positivity,fun R x v => ?_⟩
  rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,hi x v,add_sub_cancel_left,abs_mul,
    abs_of_pos hc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h R x v) hc.le

/-- Smoothness through the terminal time, including arbitrary polynomially
weighted derivatives of the difference from equilibrium. -/
theorem finite (hε : 0 < ε) (hT : 0 < T) (hTU : T ≤ U) (hU : U ≤ T+1)
    (hd : d ≤ 1/128) (hv : Data.Valid S N) (hg : Regular.Background ε T U δ u G)
    (ha : a ∈ parameters ε) (hB : 0 < B) (j : ℕ)
    (hi : Mild.Initial ε T (G a) (segment ε T S d N j) F) (hf : Mild.Solution ε T U B F) :
    TruncatedJets.Bounds U F := by
  have hu := hT.trans_le hTU
  have hD := segment_data hε hT hd hv hu.le hg ha j hi (U+1)
  have hp := velocity_power hε hT hU hB hf (hD.rapid 0)
  obtain ⟨D,hpD,hvD⟩ := hp 6
  have hτ := lt_add_one U
  have h := TruncatedJets.growth hε hu.le hτ hpD
    (TruncatedJets.change_reference hε hu.le hτ hf hpD.le hvD) hD
  refine TruncatedJets.bounds_of_growth hu hg ha hf.continuous h ?_
    (TruncatedJets.characteristic_of_power hε hu.le hf hpD.le hvD)
  refine h.sub_decay (TruncatedJets.regular_slab hg.toRegularFamily ha) (fun k => ?_)
  exact TruncatedJets.finite_value_of_weight hε hT hTU hU hg.toRegularFamily ha hf k
    (initial_weight hε hT hd hv j hi k) (hp (k+4))

end BoltzmannBlowup.Fluid.GaussianPulse.Truncations
