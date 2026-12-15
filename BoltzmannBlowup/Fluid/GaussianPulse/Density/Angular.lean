module

public import BoltzmannBlowup.Fluid.GaussianPulse.Density.Decay
public import BoltzmannBlowup.Fluid.GaussianPulse.Density.Moment
public import BoltzmannBlowup.Fluid.GaussianPulse.Angular
public import BoltzmannBlowup.Fluid.GaussianPulse.Transport

/-!
# Angular decay of all Gaussian density derivatives

The signed and positive pieces in `eq:pulse` satisfy common estimates
in packet coordinates. The transverse direction is unchanged along
each flight. Only on bounded spatial sets and for fixed $t<T$ do we
retain a separate Gaussian factor.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

namespace Density

variable {S : Packets} {d T t : ℝ} {n : ℕ}

/-- Gaussian and axial decay of the differentiated spatial profile used
under the velocity integral. Only the transverse part is needed globally. -/
def SpatialBounds (S : Packets) (d : ℝ) : Prop :=
  ∀ k : ℕ, ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ y z,
    ‖iteratedFDeriv ℝ k (fun a => profile S d n (a,z)) y‖ ≤
      C * sc n (-d) * (speed n ^ 3)⁻¹ * Real.exp (-‖radius n • y‖^2/2) * profile12 n y z

/-- The transverse distance is unchanged by translation along the velocity. -/
theorem transverse_norm (y z : Vel) (s : ℝ) (hz : 0 < ‖z‖) :
    ‖transverse z (y + s • z)‖ = ‖transverse z y‖ := by
  have h := congrArg (fun x => ‖x‖) (wedge_add_smul z y s)
  simp only [norm_wedge] at h
  exact mul_left_cancel₀ (pow_ne_zero 2 hz.ne') h

/-- All packet mass derivatives inherit two powers of angular decay.
A Gaussian bound on the whole velocity support is retained as a factor. -/
theorem SpatialBounds.mass (h : SpatialBounds S d) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ (s : ℝ) (y : Vel) (L : ℝ), 0 ≤ L →
      (∀ z : Vel, speed n / 2 ≤ ‖z‖ → Real.exp (-‖radius n • (y + s • z)‖^2/2) ≤ L) →
      ‖iteratedFDeriv ℝ k (massAt (profile S d n) s) y‖ ≤
        C * sc n (-d) * L * bracket y ^ (-2:ℝ) := by
  obtain ⟨B,hB,hb⟩ := h k
  obtain ⟨A,hA,ha⟩ := angular (Vel [×k]→L[ℝ] ℝ)
  refine ⟨A * B,mul_pos hA hB,?_⟩
  filter_upwards [admissible S,hb] with n hn hu s y L hL hl
  have hv := speed_pos n
  have hp := sc_pos n (-d)
  rw [mass_jet hn]
  refine (ha (A := B * sc n (-d) * (speed n ^ 3)⁻¹ * L) (y := y) (by positivity)
    hv (fun z hz => ?_)).trans_eq ?_
  · obtain ⟨hz₁,hz₂⟩ := profile_spatial_support hn hz
    refine ⟨hz₁,hz₂,(hu _ _).trans ?_⟩
    have hq := profile12_transverse n (y + s • z) z
    rw [transverse_norm y z s ((half_pos hv).trans_le hz₁)] at hq
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hl z hz₁) (by positivity)) hq
      (by unfold profile12; positivity) (by positivity)
  · field_simp

/-- Pointwise global derivative estimate in physical variables with the
printed exponent, uniform in time. -/
theorem SpatialBounds.term_rate (h : SpatialBounds S d) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ T t x,
      ‖iteratedFDeriv ℝ k (term S d T t n) x‖ ≤
        C * sc n ((k:ℝ)-d) * bracket (sc n 1 • x) ^ (-2:ℝ) := by
  obtain ⟨C,hC,hb⟩ := h.mass k
  refine ⟨C,hC,?_⟩
  filter_upwards [admissible S,hb] with n hn hu T t x
  have hk := hu (clock T t n) (sc n 1 • x) 1 zero_le_one
    (fun _ _ => Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
  rw [term_jet hn]
  refine (mul_le_mul_of_nonneg_left hk (pow_nonneg (sc_nonneg _ _) k)).trans_eq ?_
  rw [sc_pow,one_mul,sub_eq_add_neg,← sc_mul]
  ring

/-- Local derivative bounds absorb every fixed power before time T. -/
theorem SpatialBounds.term_decay (h : SpatialBounds S d)
    (ht : t < T) (k : ℕ) (R : ℝ) : ∀ᶠ n in atTop, ∀ x, ‖x‖ ≤ R →
      ‖iteratedFDeriv ℝ k (term S d T t n) x‖ ≤ radius n := by
  obtain ⟨C,hC,hb⟩ := h.mass k
  filter_upwards [admissible S,hb,eventual_decay C ((k:ℝ)-d),
    eventual_exponential ht R] with n hn hu hdec he x hx
  have hk := hu (clock T t n) (sc n 1 • x) (Real.exp (-(sc n 1))) (by positivity)
    (fun z => he x z hx)
  have hw : bracket (sc n 1 • x) ^ (-2:ℝ) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
      (one_le_bracket (sc n 1 • x)) (by norm_num : (-2:ℝ) ≤ 0)
  have hp := sc_pos n (-d)
  rw [term_jet hn]
  refine (mul_le_mul_of_nonneg_left (hk.trans
    (mul_le_of_le_one_right (by positivity) hw)) (pow_nonneg (sc_nonneg _ _) k)).trans ?_
  refine le_trans (le_of_eq ?_) hdec
  rw [sc_pow,one_mul,sub_eq_add_neg,← sc_mul]
  ring

end Density

end BoltzmannBlowup.Fluid.GaussianPulse
