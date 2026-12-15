module

public import BoltzmannBlowup.Fluid.GaussianPulse.Initial.Main

/-!
# Removing the upper cutoff of the Gaussian pulse

For (3.4) and (5.1), `eq:pulse` and `eq:datum`, the discarded part
is a late tail of the same series. Its ordinary derivatives converge
to zero in the position-weighted norm used for the smooth preparation.
The identity `series_sub_segment` gives an exact remainder, so that
`segment_error` and `segment_approx` need no positivity assumption.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse InitialEstimates

variable {ε T d : ℝ}

/-- No summability assumption is needed to split off the initial segment.
The summands eventually vanish at each fixed velocity. -/
theorem series_sub_segment (hε : 0 < ε) (T : ℝ) (S : Packets) (d : ℝ) (N J : ℕ) :
    series ε T S d N - segment ε T S d N J = series ε T S d (N+J) := by
  funext t x v
  obtain ⟨L,hL,hL'⟩ := (((tendsto_add_atTop_nat J).eventually
    (Data.eventually_segment hε T S d N ‖v‖)).and
      (Data.eventually_segment hε T S d (N+J) ‖v‖)).exists
  change series ε T S d N t x v - segment ε T S d N J t x v = _
  rw [← hL t x v le_rfl,← hL' t x v le_rfl,Nat.add_comm L J]
  simp only [Data.segment_apply,Finset.sum_range_add,← Nat.add_assoc,add_sub_cancel_left]

/-- The same velocity and position weights control the truncation error
of each ordinary derivative. The lower limit of the sum is arbitrary. -/
theorem segment_error (S : Packets) (hε : 0 < ε) (hT : 0 < T) (N m : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ J in atTop, ∀ d ∈ Icc (-(1:ℝ)/256) (1/128), ∀ x v,
      ‖iteratedFDeriv ℝ m
        (Function.uncurry ((series ε T S d N - segment ε T S d N J) 0)) (x,v)‖ ≤
          η * bracket x ^ m * narrow ε T decayP 0 x v := by
  obtain ⟨C,hC,hc⟩ := ordinary_shell S hε hT m
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((eventually_ready S hε).and (tail_small C hη))
  filter_upwards [eventually_ge_atTop K] with J hJ d hd x v
  obtain ⟨hn,hs⟩ := hK (N+J) (hJ.trans (Nat.le_add_left J N))
  rw [series_sub_segment hε,mul_assoc η]
  have hw := mul_nonneg (pow_nonneg (bracket_pos x).le m)
    (narrow_pos ε T decayP 0 x v).le
  exact (sum_unweighted hε hn.valid m (x,v) hC.le hw
    (fun k => hc d hd _ (hn.valid k) (hn.width k) x v)).1.trans
      (mul_le_mul_of_nonneg_right hs hw)

/-- The finite approximations converge in the narrow weight at time zero. -/
theorem segment_approx (S : Packets) (hε : 0 < ε) (hT : 0 < T) (N : ℕ)
    (hd : d ∈ Icc (-(1:ℝ)/256) (1/128)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ J in atTop, ∀ x v,
      |segment ε T S d N J 0 x v - series ε T S d N 0 x v| ≤
        η * narrow ε T decayP 0 x v := by
  filter_upwards [segment_error S hε hT N 0 hη] with J hJ x v
  rw [abs_sub_comm]
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,mul_one,
    Function.uncurry_apply_pair,Pi.sub_apply] using hJ d hd x v

end BoltzmannBlowup.Fluid.GaussianPulse
