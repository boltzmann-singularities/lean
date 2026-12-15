module

public import BoltzmannBlowup.Fluid.GaussianPulse.Initial.Rapid
public import BoltzmannBlowup.Fluid.Current.Density

/-!
# Velocity moments and the density derivative residual

Before the focus the local Gaussian estimates give all jet bounds
required for the velocity integrals. The derivative control of the attenuated
pulse and the integrated estimate for the remainder then yield `eq:rho`
for the actual Gaussian series.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

variable {S : Packets} {N : ℕ} {ε T t d U a : ℝ} {G : ℝ → Gas} {F H : Gas}

private theorem slice_of_local (hs : ContDiff ℝ ∞ (Function.uncurry (H t)))
    (hb : ∀ m R, ∃ C : ℝ, ∀ x v, ‖x‖ ≤ R →
      bracket v ^ 6 * ‖Classical.jet m H t (x,v)‖ ≤ C) : Current.Slice H t := by
  refine ⟨hs,fun m R => ?_⟩
  obtain ⟨C,hC⟩ := hb m R
  refine ⟨fun v => C * bracket v ^ (-(4:ℝ)),
    (Gain.integrable_bracket (by norm_num : (3:ℝ) < 4)).const_mul C,fun x v hx => ?_⟩
  have hp := bracket_pos v
  dsimp only
  rw [Real.rpow_neg hp.le,Real.rpow_ofNat,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring)) (hC x v hx)

/-- Any admissible Gaussian tail and all its finite upper truncations
have smooth velocity integrals with up to two moments. -/
theorem Data.Valid.slices (hn : Data.Valid S N) (hε : 0 < ε) (hd : d ≤ 1/128)
    (ht : t ∈ Ico 0 T) :
    Current.Slice (series ε T S d N) t ∧ ∀ J, Current.Slice (segment ε T S d N J) t := by
  constructor
  · refine slice_of_local (hn.series_smooth hε T d t) (fun m R => ?_)
    obtain ⟨C,_,hC⟩ := InitialEstimates.local_rate S hε hd ht m 6 R
    exact ⟨C * tail N, fun x v hx => (hC N hn x v hx).1⟩
  · intro J
    refine slice_of_local (hn.segment_smooth ε T d J t) (fun m R => ?_)
    obtain ⟨C,_,hC⟩ := InitialEstimates.local_rate S hε hd ht m 6 R
    exact ⟨C * tail N, fun x v hx => (hC N hn x v hx).2 J⟩

/-- The Gaussian pulse satisfies the time-slice assumptions of the
current comparison, including all velocity moments of order at most two. -/
theorem current_slice (S : Packets) (hε : 0 < ε) (T : ℝ) (b : Bool) :
    ∀ᶠ N in atTop, ∀ t ∈ Ico 0 T, Current.Slice (series ε T S (exponent b) N) t := by
  filter_upwards [Data.eventually_valid S] with N hn t ht
  exact (hn.slices hε (exponent_upper b) ht).1

/-- The estimate (6.2) follows from the differentiated data for
the regular background, the attenuated pulse and the remainder.
There is no need to assume a current-matching assertion here. -/
theorem density_error (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U)
    (hg : Regular.RegularFamily ε U G) (ha : a ∈ Regular.parameters ε)
    (hh : ∀ t ∈ Ico 0 T, Current.Slice H t)
    (hs : Classical.Regularity ε T F) (ho : Perturb.Output ε T (G a) H F)
    (hi : Moments.Integrated T (G a) (Mild.remainder ε T (G a) H F)) :
    ∃ C > (0:ℝ), ∀ t ∈ Ico 0 T, ∀ x i,
      |fderiv ℝ (rho F t - Perturb.leading ε T t • rho H t) x (axis i)| ≤
        C * timeScale T t ^ (-(1:ℝ)/16) := by
  obtain ⟨C,hC,hc⟩ := Current.defect_control hg ha hU ho hi
  exact Current.density_estimate hε hT (fun t ht => Current.classical_slice hs ht) hh hC hc

end BoltzmannBlowup.Fluid.GaussianPulse
