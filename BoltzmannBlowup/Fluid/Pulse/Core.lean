module

public import BoltzmannBlowup.Fluid.Pulse.Packets
public import BoltzmannBlowup.Fluid.Pulse.Variation
public import BoltzmannBlowup.Fluid.Pulse.Output

/-!
# Signed lift and positive correction on each shell

The signed part of `eq:pulse` is multiplied by the cube of the normalising
velocity scale K. The common physical prefactor will include its inverse.
Thus the uncut positive part in these coordinates is the constant $r^d$.
This file proves positivity and pointwise estimates for both components.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {S : Packets} {n : ℕ} {d : ℝ}

/-- The signed part in coordinates with normalised velocity volume. -/
def signed (S : Packets) (n : ℕ) (p : Phase) : ℝ :=
  sc n (3*κ) * (S.P n).A (sc n κ) p

/-- Unscaled packet made positive and localised in phase space. -/
def core (S : Packets) (d : ℝ) (n : ℕ) (p : Phase) : ℝ :=
  gate n p * (sc n (-d) + signed S n p)

/-- The retained anisotropic decay factor is at most one. -/
theorem jetWeight_le_one (n : ℕ) (y z : Vel) : jetWeight n y z ≤ 1 := by
  have h (x : Vel) : bracket x ^ (-(4096:ℝ)) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le (one_le_bracket x)
      (by norm_num : -(4096:ℝ) ≤ 0)
  exact (mul_le_of_le_one_right (Real.rpow_nonneg (bracket_pos _).le _) (h _)).trans (h _)

/-- Smoothness of the uncut signed packet. -/
theorem Ready.signed_smooth (hn : Ready S n) : ContDiff ℝ ∞ (signed S n) :=
  (contDiff_const (c := sc n (3*κ))).mul ((S.P n).A_smooth _ hn.speed)

/-- Both components of the positive packet are smooth. -/
theorem Ready.core_smooth (hn : Ready S n) (d : ℝ) : ContDiff ℝ ∞ (core S d n) :=
  (gate_smooth n).mul ((contDiff_const (c := sc n (-d))).add hn.signed_smooth)

/-- Normalised velocity support of the signed component. -/
theorem Ready.signed_support (hn : Ready S n) {p : Phase} (h : signed S n p ≠ 0) :
    1 ≤ ‖normal n p.2‖ ∧ ‖normal n p.2‖ ≤ 3 := by
  obtain ⟨hl,hu⟩ := (S.P n).support _ hn.speed p.1 p.2 (right_ne_zero_of_mul h)
  exact normal_range hl hu

/-- Support in the closed band, inherited by all phase derivatives. -/
theorem core_support {p : Phase} (h : core S d n p ≠ 0) : p ∈ band n :=
  gate_support (left_ne_zero_of_mul h)

/-- Local vanishing outside the band. -/
theorem core_eventually_zero {p : Phase} (h : p ∉ band n) : core S d n =ᶠ[𝓝 p] 0 := by
  filter_upwards [gate_eventually_zero h] with q hq
  simp only [core, hq, Pi.zero_apply, zero_mul]

/-- Rescaled bound for the ordinary jets of the lift. -/
theorem Ready.signed_jet (hn : Ready S n) {j : ℕ} {C : ℝ}
    (hc : price (S.P n) j ≤ C * sc n γ) (p : Phase) :
    ‖iteratedFDeriv ℝ j (signed S n) p‖ ≤
      C * sc n (γ-κ) * jetWeight n p.1 p.2 := by
  unfold signed
  rw [jet_mul_const ((S.P n).A_smooth _ hn.speed) (sc_nonneg _ _)]
  refine (mul_le_mul_of_nonneg_left (ordinary_price hn.speed hc p.1 p.2)
    (sc_nonneg _ _)).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, mul_left_comm _ C, mul_assoc C, sc_mul, sc_mul]
  congr 3
  ring

/-- Bound on the value of the signed component at the diagonal scale. -/
theorem Ready.signed_value (hn : Ready S n) (p : Phase) :
    |signed S n p| ≤ sc n (γ-κ) * jetWeight n p.1 p.2 := by
  have h := hn.signed_jet (hn.zero.trans_eq (one_mul _).symm) p
  simpa only [norm_iteratedFDeriv_zero, one_mul, Real.norm_eq_abs] using h

/-- Bound on the full first derivative of the signed component. -/
theorem Ready.signed_derivative (hn : Ready S n) (p : Phase) :
    ‖fderiv ℝ (signed S n) p‖ ≤ sc n (γ-κ) * jetWeight n p.1 p.2 := by
  have h := hn.signed_jet (hn.one.trans_eq (one_mul _).symm) p
  simpa only [norm_iteratedFDeriv_one, one_mul] using h

/-- Dropping the spatial decay in the signed bound. -/
theorem Ready.signed_le (hn : Ready S n) (p : Phase) : |signed S n p| ≤ sc n (γ-κ) :=
  (hn.signed_value p).trans (mul_le_of_le_one_right (sc_nonneg _ _) (jetWeight_le_one _ _ _))

/-- Comparison of the signed and positive amplitudes for either density exponent. -/
theorem amplitude_le (hd : d ≤ 1/128) (n : ℕ) : sc n (γ-κ) ≤ sc n (-d) :=
  sc_le n (by unfold γ κ; linarith)

/-- Pointwise positivity at every admissible scale. -/
theorem Ready.core_nonneg (hn : Ready S n) (hd : d ≤ 1/128) (p : Phase) :
    0 ≤ core S d n p := by
  have hs := (hn.signed_le p).trans (amplitude_le hd n)
  exact mul_nonneg (gate_mem _ _).1 (by linarith only [(abs_le.mp hs).1])

/-- Pointwise upper bound at the prescribed scale. -/
theorem Ready.core_le (hn : Ready S n) (hd : d ≤ 1/128) (p : Phase) :
    core S d n p ≤ 2 * sc n (-d) := by
  have hs := (hn.signed_le p).trans (amplitude_le hd n)
  have hl := (abs_le.mp hs).1
  have hu := (abs_le.mp hs).2
  exact (mul_le_of_le_one_left (by linarith only [hl] : 0 ≤ sc n (-d) + signed S n p)
    (gate_mem n p).2).trans (by linarith only [hu])

/-- The positive component dominates by a factor of two on all large shells. -/
theorem eventually_core_lower (S : Packets) (hd : d ≤ 1/128) :
    ∀ᶠ n in atTop, ∀ p, gate n p * (sc n (-d)/2) ≤ core S d n p := by
  have h : γ-κ < -d := by unfold γ κ; linarith
  filter_upwards [S.eventually_ready, eventually_mul_sc_le h 2] with n hn hc p
  exact mul_le_mul_of_nonneg_left
    (by linarith only [hc, (abs_le.mp (hn.signed_le p)).1]) (gate_mem n p).1

end BoltzmannBlowup.Fluid.Pulse
