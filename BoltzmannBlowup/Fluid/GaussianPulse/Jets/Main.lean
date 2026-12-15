module

public import BoltzmannBlowup.Fluid.GaussianPulse.Jets.Physical

/-!
# The phase derivative estimate of §3.4

For (3.4) and (3.6), `eq:pulse` and `eq:data`, `shell_jet` gives the
printed weight at every ordinary derivative order in position and
velocity. The estimate is uniform up to and including the focus time.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift Jets

private theorem bracket_factor {a : ℝ} (ha : 1 ≤ a) {v : Vel} (hv : ‖v‖ ≤ 4*a) :
    (a^3)⁻¹ ≤ 125 * bracket v ^ (-(3:ℝ)) := by
  have hp := bracket_pos v
  have h := zero_lt_one.trans_le ha
  have hs : bracket v ≤ 5*a := by linarith only [bracket_le v,hv,ha]
  rw [Real.rpow_neg hp.le,Real.rpow_ofNat,← div_eq_mul_inv,le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  exact (pow_le_pow_left₀ hp.le hs 3).trans_eq (by ring)

/-- Every fixed ordinary phase derivative of the Gaussian shell
satisfies the bound after (3.6). The profile factor contains both
brackets with exponent minus twelve. -/
theorem shell_jet {S : Packets} (hS : Slow S) {ε T d : ℝ} (hε : 0 < ε) (_hT : 0 < T)
    (hd : d ≤ 1/128) (j : ℕ) : ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ∀ x v,
    ‖iteratedFDeriv ℝ j (Function.uncurry (shell ε T S d n t)) (x,v)‖ ≤
    C * sc n ((j:ℝ)-d) * bracket v ^ (-(3:ℝ)) * Real.exp (-‖Y ε T t x v‖^2/2) *
      profile12 n (Pulse.chart ε T n t x v).1 (Pulse.chart ε T n t x v).2 := by
  obtain ⟨C,hC,hc⟩ := profile_bound hS hd j
  have hp := pullSize_pos ε T
  let D := C * pullSize ε T^j * Real.exp ((j:ℝ)^2/2)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D * 125,by positivity,?_⟩
  filter_upwards [hc,admissible S,(velocity_top hε).eventually (eventually_ge_atTop 1)]
    with n hn ha hs
  intro t ht x v
  let p := chart ε T n t x v
  have hv := bracket_pos v
  have hr := sc_pos n ((j:ℝ)-d)
  by_cases h : iteratedFDeriv ℝ j (Function.uncurry (shell ε T S d n t)) (x,v) = 0
  · rw [h,norm_zero]
    unfold profile12
    positivity
  have hu := (shell_jet_support hε ha h).2
  have hi := bracket_factor hs hu
  have hl : D * sc n ((j:ℝ)-d) * (velocity ε n ^ 3)⁻¹ ≤
      D * 125 * sc n ((j:ℝ)-d) * bracket v ^ (-(3:ℝ)) :=
    (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ D * sc n ((j:ℝ)-d))).trans_eq (by ring)
  exact (physical_bound hε ht ha hC hn x v).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le) (shape_le n p)
    (by unfold shape; positivity) (by positivity))

end BoltzmannBlowup.Fluid.GaussianPulse
