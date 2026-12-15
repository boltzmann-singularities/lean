module

public import BoltzmannBlowup.Fluid.Pulse.Observable
public import BoltzmannBlowup.Fluid.Pulse.CoreJet
public import BoltzmannBlowup.Fluid.Pulse.Time

/-!
# Transported integrands of the two velocity moments

In `eq:free` the positive contribution is paired with its reversed
velocity, while the signed lift is compared with the uncut packet.
These are the kernels in normalised velocity variables. The argument L
is the flight length $sK$ on the spatial scale of the packet.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {S : Packets} {n : ℕ}

/-- Scaled free-flight displacement for a unit normalised velocity. -/
def displacement (T t : ℝ) (n : ℕ) := clock T t n * sc n κ

/-- The displacement as a single geometric factor. -/
theorem displacement_eq (T t : ℝ) (n : ℕ) :
    displacement T t n = (T-t) * sc n (2+κ) := by
  rw [displacement, clock, mul_comm (sc n 2), mul_assoc, sc_mul]

/-- Evaluation point in packet coordinates. -/
def flight (n : ℕ) (L : ℝ) (y w : Vel) : Phase := (y + L • w, sc n κ • w)

/-- The free-flight map is smooth. -/
theorem flight_smooth (n : ℕ) (L : ℝ) : ContDiff ℝ ∞ (Function.uncurry (flight n L)) := by
  unfold Function.uncurry flight
  fun_prop

/-- Positive correction with its overall amplitude removed. -/
def mask (n : ℕ) (L : ℝ) (y w : Vel) := gate n (flight n L y w)

/-- The transverse factor is unaffected by the flight. -/
theorem mask_eq (n : ℕ) (L : ℝ) (y w : Vel) :
    mask n L y w = longitudinal n (y + L • w) * lateral n w y := by
  simp only [mask, gate, flight, normal_smul, lateral_add]

/-- Angular support of the correction. -/
theorem mask_cone {L : ℝ} {y w : Vel} (h : mask n L y w ≠ 0) : cone n y w := by
  rw [mask_eq] at h
  exact lateral_support (right_ne_zero_of_mul h)

/-- The correction is nonnegative and at most one. -/
theorem mask_mem (n : ℕ) (L : ℝ) (y w : Vel) : mask n L y w ∈ Icc (0:ℝ) 1 :=
  gate_mem n _

/-- Smoothness and localisation of the positive correction. -/
theorem mask_sample (n : ℕ) (L : ℝ) : Sample (mask n L) :=
  ⟨(gate_smooth n).comp (flight_smooth n L), fun _ _ h => (mask_cone h).2.1⟩

/-- The signed lift before the gate is imposed. -/
def raw (S : Packets) (n : ℕ) (L : ℝ) (y w : Vel) :=
  signed S n (flight n L y w)

/-- The signed part of the actual pulse. -/
def gated (S : Packets) (n : ℕ) (L : ℝ) (y w : Vel) :=
  mask n L y w * raw S n L y w

/-- Difference between the signed and the uncut lift. -/
def residual (S : Packets) (n : ℕ) (L : ℝ) (y w : Vel) :=
  gated S n L y w - raw S n L y w

/-- Combined integrand after scaling. -/
def combined (S : Packets) (d : ℝ) (n : ℕ) (L : ℝ) (y w : Vel) :=
  core S d n (flight n L y w)

/-- Splitting of the integrand into the positive and signed components. -/
theorem combined_eq (S : Packets) (d : ℝ) (n : ℕ) (L : ℝ) (y w : Vel) :
    combined S d n L y w = sc n (-d) * mask n L y w + gated S n L y w := by
  rw [combined, core, mul_add, mul_comm _ (sc n _)]
  rfl

/-- Angular support of the full kernel. -/
theorem combined_cone {d L : ℝ} {y w : Vel} (h : combined S d n L y w ≠ 0) : cone n y w :=
  mask_cone (left_ne_zero_of_mul h)

/-- The raw signed lift is concentrated in the inner annulus. -/
theorem Ready.raw_support (hn : Ready S n) {L : ℝ} {y w : Vel} (h : raw S n L y w ≠ 0) :
    1 ≤ ‖w‖ ∧ ‖w‖ ≤ 3 := by
  have hs := hn.signed_support (p := flight n L y w) h
  simpa only [flight, normal_smul] using hs

/-- Smoothness and velocity localisation before imposing the cutoff. -/
theorem Ready.raw_sample (hn : Ready S n) (L : ℝ) : Sample (raw S n L) :=
  ⟨hn.signed_smooth.comp (flight_smooth n L), fun _ _ h =>
    (hn.raw_support h).2.trans (by norm_num)⟩

/-- Smoothness and velocity localisation after imposing the cutoff. -/
theorem Ready.gated_sample (hn : Ready S n) (L : ℝ) : Sample (gated S n L) :=
  ⟨(mask_sample n L).smooth.mul (hn.raw_sample L).smooth,
    fun _ _ h => (mask_sample n L).bound _ _ (left_ne_zero_of_mul h)⟩

/-- The cutoff error inherits the velocity localisation of the lift. -/
theorem Ready.residual_sample (hn : Ready S n) (L : ℝ) : Sample (residual S n L) := by
  refine ⟨(hn.gated_sample L).smooth.sub (hn.raw_sample L).smooth, fun y w h => ?_⟩
  exact (hn.raw_sample L).bound y w (fun he => h (by rw [residual, gated, he, mul_zero, sub_zero]))

/-- The smooth combined kernel has bounded velocity support. -/
theorem Ready.combined_sample (hn : Ready S n) (d L : ℝ) : Sample (combined S d n L) :=
  ⟨(hn.core_smooth d).comp (flight_smooth n L), fun _ _ h => (combined_cone h).2.1⟩

/-- The full density splits into the positive correction and signed part. -/
theorem Ready.combined_density (hn : Ready S n) (d L : ℝ) (y : Vel) :
    average (combined S d n L) y =
      sc n (-d) * average (mask n L) y + average (gated S n L) y := by
  unfold average
  simp_rw [combined_eq]
  rw [integral_add (((mask_sample n L).integrable y).const_mul _)
    ((hn.gated_sample L).integrable y), integral_const_mul]

/-- A convenient form of the angular bound on a shell. -/
theorem average_angular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Vel → Vel → E} {C : ℝ} (y : Vel) (hf : ∀ w, ‖f y w‖ ≤ C)
    (hs : ∀ w, f y w ≠ 0 → cone n y w) :
    ‖average f y‖ ≤ C * (4096 * Real.pi * sc n γ^2 * bracket y^(-2:ℝ)) :=
  integral_angular (one_le_sc _ (by norm_num [γ])) y hf hs

end BoltzmannBlowup.Fluid.Pulse
