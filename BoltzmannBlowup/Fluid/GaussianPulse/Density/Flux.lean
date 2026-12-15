module

public import BoltzmannBlowup.Fluid.GaussianPulse.Density.Angular
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Angular control of Gaussian packet currents

Normalising the integrals of `eq:free` gives the same transverse
decay as for the mass, with one extra power of the velocity.
The Gaussian remains available to absorb all differentiation costs
when considering local convergence of the current series.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

namespace Density

variable {S : Packets} {n : ℕ} {T t d ε : ℝ}

/-- In the current integral the velocity weight contributes one
additional factor of the speed under normalisation. -/
theorem flux_normalized (S : Packets) (d : ℝ) (n : ℕ) (s : ℝ) :
    flux (profile S d n) s = (speed n ^ 4) • average (Pulse.weighted (sample S d n s)) := by
  funext y
  rw [flux, integral_scale_back (speed_pos n),Pi.smul_apply,Pulse.average,← integral_smul,
    ← integral_smul]
  apply integral_congr_ae
  refine ae_of_all _ fun w => ?_
  simp only [Pulse.weighted,sample,smul_smul]
  congr 1
  ring

/-- Smoothness of the Gaussian current profile at a fixed packet time. -/
theorem flux_smooth (hn : (S.P n).K₀ ≤ speed n) (d s : ℝ) :
    ContDiff ℝ ∞ (flux (profile S d n) s) := by
  rw [flux_normalized]
  exact (sample_good hn d s).weighted_sample.average_smooth.const_smul (speed n ^ 4)

private theorem weighted_jet {f : Vel → ℝ} (h : ContDiff ℝ ∞ f) (w : Vel) (k : ℕ) (y : Vel) :
    ‖iteratedFDeriv ℝ k (fun x => f x • w) y‖ ≤ ‖w‖ * ‖iteratedFDeriv ℝ k f y‖ := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight w
  have hL : ‖L‖ = ‖w‖ := by
    rw [show L = (ContinuousLinearMap.id ℝ ℝ).smulRight w from rfl,
      ContinuousLinearMap.norm_smulRight_apply,ContinuousLinearMap.norm_id,one_mul]
  exact (L.norm_iteratedFDeriv_comp_left (n := k) (h.contDiffAt (x := y)) (by simp)).trans_eq
    (by rw [hL])

private theorem sample_weight_bound (hn : (S.P n).K₀ ≤ speed n) (k : ℕ)
    (s : ℝ) (y w : Vel) :
    ‖iteratedFDeriv ℝ k (fun x => Pulse.weighted (sample S d n s) x w) y‖ ≤
      ‖w‖ * ‖iteratedFDeriv ℝ k (fun a => profile S d n (a,speed n • w))
        (y + s • (speed n • w))‖ := by
  refine (weighted_jet ((sample_good hn d s).slice w) w k y).trans_eq ?_
  rw [← iteratedFDeriv_comp_add_right (f := fun a => profile S d n (a,speed n • w))]
  rfl

/-- The packet current obeys the common angular estimate with one
extra speed factor. The retained Gaussian factor yields local
convergence of all derivative orders before the focusing time. -/
theorem SpatialBounds.flux (h : SpatialBounds S d) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ (s : ℝ) (y : Vel) (L : ℝ), 0 ≤ L →
      (∀ z : Vel, speed n / 2 ≤ ‖z‖ → Real.exp (-‖radius n • (y + s • z)‖^2/2) ≤ L) →
      ‖iteratedFDeriv ℝ k (GaussianPulse.flux (profile S d n) s) y‖ ≤
        C * sc n (-d) * speed n * L * bracket y ^ (-2:ℝ) := by
  obtain ⟨B,hB,hb⟩ := h k
  obtain ⟨A,hA,ha⟩ := angular (Vel [×k]→L[ℝ] Vel)
  refine ⟨4*A*B,by positivity,?_⟩
  filter_upwards [admissible S,hb] with n hn hu s y L hL hl
  have hv := speed_pos n
  have hp := sc_pos n (-d)
  have hs := (sample_good hn d s).weighted_sample
  rw [flux_normalized,iteratedFDeriv_const_smul_apply
    (hs.average_smooth.of_le (by simp)).contDiffAt,average_jet hs,
    norm_smul_of_nonneg (pow_nonneg hv.le _)]
  refine (mul_le_mul_of_nonneg_left
    (ha (A := 4 * (B * sc n (-d) * (speed n ^ 3)⁻¹ * L)) (y := y) (by positivity)
      zero_lt_one (fun w hw => ?_)) (pow_nonneg hv.le 4)).trans_eq ?_
  · have hm := sample_weight_bound (d := d) hn k s y w
    have hz : iteratedFDeriv ℝ k (fun a => profile S d n (a,speed n • w))
        (y + s • (speed n • w)) ≠ 0 := by
      intro he
      rw [he,norm_zero,mul_zero] at hm
      exact (norm_pos_iff.mpr hw).not_ge hm
    obtain ⟨hz₁,hz₂⟩ := profile_spatial_support hn hz
    have hw₁ : 1/2 ≤ ‖w‖ := by
      rw [norm_smul_of_nonneg hv.le] at hz₁
      exact (mul_le_mul_iff_right₀ hv).mp (by simpa only [← mul_div_assoc,mul_one] using hz₁)
    have hw₂ : ‖w‖ ≤ 4 := by
      rw [norm_smul_of_nonneg hv.le,mul_comm 4] at hz₂
      exact (mul_le_mul_iff_right₀ hv).mp hz₂
    refine ⟨hw₁,by simpa only [mul_one] using hw₂,hm.trans ?_⟩
    have hq := profile12_transverse n (y + s • (speed n • w)) (speed n • w)
    rw [transverse_norm y _ s ((half_pos hv).trans_le hz₁),transverse_smul hv] at hq
    rw [mul_assoc 4]
    refine mul_le_mul hw₂ ((hu _ _).trans ?_) (norm_nonneg _) (by norm_num)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hl _ hz₁) (by positivity)) hq
      (by unfold profile12; positivity) (by positivity)
  · field_simp

end Density

end BoltzmannBlowup.Fluid.GaussianPulse
