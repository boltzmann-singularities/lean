module

public import BoltzmannBlowup.Fluid.GaussianPulse.Curvature.Basic

/-!
# One Gaussian gap coefficient at every Knudsen number

§6.2, `eq:diff`. The substitution in `eq:pulse` cancels the velocity Jacobian.
The normalised mass of each shell depends only on the time remaining
until focus. Thus the lower coefficient in `eq:diff` can be taken from
the series with unit Knudsen number and zero focusing time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse

/-- Before focus, the density is invariant under changes of the Knudsen
number and time translations preserving the time to focus. -/
theorem rho_clock {S : Packets} (hS : Slow S) {ε : ℝ} (hε : 0 < ε) (T : ℝ)
    {d : ℝ} (hd : d ≤ 1/128) :
    ∀ᶠ N in atTop, ∀ t < T,
      rho (series ε T S d N) t = rho (series 1 0 S d N) (t-T) := by
  filter_upwards [rho_series hS hε T hd,rho_series hS zero_lt_one 0 hd]
    with N hN h₁ t ht
  funext x
  have hm := h₁ (t-T) (sub_neg.mpr ht) x
  have he (n : ℕ) : clock 0 (t-T) n = clock T t n := by rw [clock,clock,zero_sub,neg_sub]
  simp_rw [he] at hm
  exact (hN t ht x).unique hm

/-- A positive density gap coefficient fixed before choosing the Knudsen
number, the focusing time, and the first retained shell. -/
theorem gapAt_uniform {S : Packets} (hS : Slow S) :
    ∃ k > (0:ℝ), ∀ {ε : ℝ}, 0 < ε → ∀ T : ℝ, ∀ᶠ N in atTop,
      GapAt T (series ε T S (exponent true) N) k := by
  obtain ⟨k,hk,h⟩ := gapAt_series hS zero_lt_one 0
  refine ⟨k,hk,fun {ε} hε T => ?_⟩
  filter_upwards [h,rho_clock hS hε T (exponent_upper true)] with N hn he
  unfold GapAt at hn ⊢
  filter_upwards [hn] with n hh t ht
  have ht' : t < T := sub_pos.mp ((half_pos
    (Real.rpow_pos_of_pos (radius_pos n) _)).trans_le ht.1)
  rw [he t ht']
  exact hh (t-T) (by rwa [zero_sub,neg_sub])

end BoltzmannBlowup.Fluid.GaussianPulse
