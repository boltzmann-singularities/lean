module

public import BoltzmannBlowup.Fluid.GaussianPulse.Signed.Cutoff
public import BoltzmannBlowup.Fluid.GaussianPulse.Signed.Sobolev
public import BoltzmannBlowup.Fluid.Lift.Sum

/-!
# Signed Gaussian cutoff error

Section 3.3, `eq:pulse` and `eq:free`. Before physical rescaling,
the error from multiplying the signed lift by the Gaussian is bounded
in X by a constant times r² K^(5/2), with an arbitrarily small
subpower loss. The estimate is uniform over all scaled times.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

open Signed

variable {S : Packets} {n : ℕ}

/-- Integrability in velocity at every point of a signed packet flight. -/
theorem signed_flux_integrable (hk : (S.P n).K₀ ≤ speed n) (s : ℝ) (y : Vel) :
    Integrable (fun z : Vel => signedPart S n (y + s • z,z) • z) := by
  have hc : Continuous (signedPart S n) := by
    have h : Continuous (gaussian n) := by unfold gaussian; fun_prop
    exact (h.comp continuous_fst).mul ((S.P n).A_smooth _ hk).continuous
  refine observable_integrable hc (K := speed n) (fun x z hz => ?_) s y continuous_id
  exact (S.P n).support _ hk x z (fun he => hz (by simp [signedPart,he]))

/-- Subtract the exact current and change variables to normalized velocity.
The resulting average contains both the Jacobian and the velocity factor. -/
theorem signed_flux_sub (hk : (S.P n).K₀ ≤ speed n) (s : ℝ) :
    flux (signedPart S n) s - (S.P n).U s =
      Pulse.average (weighted (remainder (S.P n) n (speed n) s)) := by
  funext y
  rw [Pi.sub_apply,flux,← (S.P n).J_eq _ hk s y,
    ← integral_sub (signed_flux_integrable hk s y) ((S.P n).current_integrable hk s y),
    integral_scale_back (show 0 < speed n from sc_pos _ _),Pulse.average,← integral_smul]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [signedPart,weighted,remainder,difference,increment,scaledLift,smul_smul,← sub_smul]
  congr 1
  ring

private theorem error_exponent (n : ℕ) (η C : ℝ) :
    C * (16 * radius n ^ 2 * speed n ^ 2 * sc n η) * Real.sqrt (speed n) =
      C * 16 * sc n (-2+5*speedPower/2+η) := by
  rw [radius,speed,Real.sqrt_eq_rpow,sc_rpow,sc_pow,sc_pow]
  simp only [mul_assoc,sc_mul]
  congr 3
  ring

/-- The signed cutoff error of §3.3 with the printed speed exponent 1/64,
before physical rescaling. This applies to either sign of the density exponent. -/
theorem signed_error {η : ℝ} (hS : Slow S) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      MemX (flux (signedPart S n) s) ∧
      xNorm (flux (signedPart S n) s - (S.P n).U s) ≤
        C * sc n (-2+5*speedPower/2+η) := by
  obtain ⟨C,hC,hX⟩ := average_xNorm
  refine ⟨C * 16,by positivity,?_⟩
  filter_upwards [eventually_allowance hS hη] with n hn
  intro s
  have hf := remainder_sample hn.threshold n s
  have hb := hn.moment_bounds n s
  have hd := hn.nonneg
  obtain ⟨hm,h⟩ := hX _ (speed n) (16 * radius n ^ 2 * speed n ^ 2 * sc n η) s
    hf.weighted_sample (sc_pos _ _) (by positivity)
    (fun y w => (hb y w).1) (fun y w => (hb y w).2)
  rw [← signed_flux_sub hn.threshold s] at hm h
  refine ⟨?_,h.trans_eq (error_exponent n η C)⟩
  simpa only [sub_add_cancel] using hm.add ((S.P n).U_mem s)

/-- The intermediate mixed-norm estimate displayed in §3.3. The cost here
includes the factor r⁻¹ᐟ² for physical spatial scaling. -/
theorem signed_gradient_cost {η : ℝ} (hS : Slow S) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop,
      (∀ z, MemLp (fun y => dy (cutoff (S.P n) n) y z) 2 volume) ∧
      Integrable (mixed (dy (cutoff (S.P n) n))) ∧
      radius n ^ (-(1:ℝ)/2) * (∫ z, mixed (dy (cutoff (S.P n) n)) z) ≤
        C * sc n (-(3:ℝ)/2+5*speedPower/2+η) := by
  let D := windowMass * Real.sqrt weightMass
  have hd : 0 ≤ D := mul_nonneg windowMass_nonneg (Real.sqrt_nonneg _)
  refine ⟨D * 16 + 1,by positivity,?_⟩
  filter_upwards [eventually_allowance hS hη] with n hn
  obtain ⟨hm,hi,hb⟩ := hn.cutoff_bound
  refine ⟨hm,hi,?_⟩
  have hu : (∫ z, mixed (dy (cutoff (S.P n) n)) z) ≤
      D * 16 * sc n (-2+5*speedPower/2+η) := by
    refine hb.trans_eq (Eq.trans ?_ (error_exponent n η D))
    unfold D
    ring
  have he : radius n ^ (-(1:ℝ)/2) * sc n (-2+5*speedPower/2+η) =
      sc n (-(3:ℝ)/2+5*speedPower/2+η) := by
    rw [radius,sc_rpow,sc_mul]
    congr 1
    ring
  refine (mul_le_mul_of_nonneg_left hu
    (Real.rpow_nonneg (show 0 ≤ radius n from sc_nonneg _ _) _)).trans ?_
  rw [mul_left_comm,he]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sc_nonneg _ _)

end BoltzmannBlowup.Fluid.GaussianPulse
