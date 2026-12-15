module

public import BoltzmannBlowup.Fluid.GaussianPulse.Data.Rates

/-!
# Data bounds for the original Gaussian pulse

Section 3.4, `eq:data`. These estimates concern the actual series
of `eq:pulse` and all finite upper cutoffs. They use the original
speed and density exponents of the Gaussian construction and require
only the slow variation of the diagonal sequence of lifted packets.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift Gain

variable {ε T t d η δ B A C : ℝ} {n N : ℕ} {S : Packets} {x y v z : Vel}

/-- The value and gradient each have their own half of the total
tolerance. The derivative is the full Euclidean phase gradient. -/
theorem eventually_estimate (hS : Slow S) (hε : 0 < ε) (hT : 0 < T)
    (b : Bool) (hη : 0 < η) (hη' : η < 1/130) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, Data.Estimate ε T δ η b (series ε T S (exponent b) N) ∧
      ∀ J, Data.Estimate ε T δ η b (segment ε T S (exponent b) N J) :=
  Data.of_profiles hε hη hη' hδ (Data.value_profile hS hε hT (exponent_upper b))
    (Data.gradient_profile hS hε hT (exponent_upper b))

/-- All of (3.6) for the Gaussian pulse of (3.4), uniformly for t∈[0,T]
and for every upper truncation. The additional order 3+η is available
throughout the stated open interval in the bounded branch. -/
theorem eventually_data (hS : Slow S) (hε : 0 < ε) (hT : 0 < T)
    (b : Bool) (hη : 0 < η) (hη' : η < 1/130) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, PhasePulse.Data ε T δ η b (series ε T S (exponent b) N) ∧
      ∀ J, PhasePulse.Data ε T δ η b (segment ε T S (exponent b) N J) := by
  filter_upwards [eventually_estimate hS hε hT b hη hη' hδ] with N hn
  exact ⟨hn.1.toData,fun J => (hn.2 J).toData⟩

/-- The Gaussian packets meet the common free-transport hypotheses
used for perturbation of a regular background. -/
theorem eventually_bounds (hS : Slow S) (hε : 0 < ε) (hT : 0 < T)
    (b : Bool) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, Pulse.Bounds ε T δ b (series ε T S (exponent b) N) ∧
      ∀ J, Pulse.Bounds ε T δ b (segment ε T S (exponent b) N J) := by
  filter_upwards [eventually_estimate hS hε hT b (η := 1/512) (by norm_num)
    (by norm_num) hδ,eventually_nonnegative hS hε T (exponent_upper b)] with N hn hp
  exact ⟨hn.1.bounds hT.le le_rfl hδ (series_free ε T S (exponent b) N) hp.1,
    fun J => (hn.2 J).bounds hT.le le_rfl hδ (segment_free ε T S (exponent b) N J) (hp.2 J)⟩

end BoltzmannBlowup.Fluid.GaussianPulse
