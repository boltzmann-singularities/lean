module

public import BoltzmannBlowup.Fluid.GaussianPulse.Signed.Gaussian
public import BoltzmannBlowup.Fluid.Pulse.Slope

/-!
# First jet of the normalized signed packet

In `eq:liftdecay` the K⁻⁴ cancels the volume factor K³ and the single
power K from the velocity observable. This leaves the subpower
allowance D and the anisotropic weight with six powers.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Signed

open Pulse Lift

/-- The two ordinary packet constants needed for the Gaussian error. -/
structure Allowance (P : Packet) (K D : ℝ) : Prop where
  /-- K is large enough for the packet. -/
  threshold : P.K₀ ≤ K
  /-- Order-zero bound in the packet coordinates. -/
  value : (P.bound 0 6).choose ≤ D
  /-- Order-one bound in the packet coordinates. -/
  slope : (P.bound 1 6).choose ≤ D

/-- Scalar amplitude incorporating volume and the first velocity moment. -/
def scaledLift (P : Packet) (K : ℝ) (y z : Vel) := K^4 * P.A K (y,z)

variable {P : Packet} {K D : ℝ}

/-- Every admissible K is at least one. -/
theorem Allowance.one_le (h : Allowance P K D) : 1 ≤ K := P.one_le.trans h.threshold

/-- The allowance is nonnegative. -/
theorem Allowance.nonneg (h : Allowance P K D) : 0 ≤ D :=
  (P.bound 0 6).choose_spec.1.le.trans h.value

/-- Smoothness of the normalized amplitude on the full phase space. -/
theorem scaledLift_smooth (hK : P.K₀ ≤ K) :
    ContDiff ℝ ∞ (Function.uncurry (scaledLift P K)) :=
  contDiff_const.mul (P.A_smooth _ hK)

private theorem compensated {j : ℕ} (hk : P.K₀ ≤ K) (h : (P.bound j 6).choose ≤ D)
    (y z : Vel) :
    K^4 * ‖iteratedFDeriv ℝ j (P.A K) (y,z)‖ ≤ D * weightSix K z y := by
  have hK := zero_lt_one.trans_le (P.one_le.trans hk)
  have h₁ := bracket_pos (transverse z y)
  have h₂ := bracket_pos (K⁻¹ • y)
  have hb := (P.bound j 6).choose_spec.2 K hk y z
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ K^4)).trans ?_
  rw [Real.rpow_neg hK.le,Real.rpow_ofNat]
  simp only [Nat.cast_ofNat]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (show 0 ≤ weightSix K z y from
    mul_nonneg (Real.rpow_nonneg h₁.le _) (Real.rpow_nonneg h₂.le _)))
  unfold weightSix
  apply le_of_eq
  field_simp

private theorem slice_derivative (hK : P.K₀ ≤ K) (y z : Vel) :
    ‖dy (scaledLift P K) y z‖ ≤ K^4 * ‖fderiv ℝ (P.A K) (y,z)‖ := by
  have hk := zero_lt_one.trans_le (P.one_le.trans hK)
  have hg := (hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const z y)
  have hs := ((P.A_smooth _ hK).differentiable (by simp) (y,z)).hasFDerivAt
  have hd := hs.comp y hg
  change ‖fderiv ℝ (fun x => K^4 * (P.A K ∘ fun u : Vel => (id u,z)) x) y‖ ≤ _
  rw [fderiv_const_mul hd.differentiableAt,norm_smul,Real.norm_of_nonneg (by positivity),hd.fderiv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right
    (norm_nonneg _) ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  change ‖(x,(0:Vel))‖ ≤ _
  simp only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg x),one_mul,le_refl]

/-- Spatial value and derivative bounds with no positive power of K. -/
theorem Allowance.scaled_bounds (h : Allowance P K D) (y z : Vel) :
    |scaledLift P K y z| ≤ D * weightSix K z y ∧
      ‖dy (scaledLift P K) y z‖ ≤ D * weightSix K z y := by
  have hk := zero_lt_one.trans_le h.one_le
  have h₀ := compensated h.threshold h.value y z
  have h₁ := compensated h.threshold h.slope y z
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h₀
  rw [norm_iteratedFDeriv_one] at h₁
  rw [scaledLift,abs_mul,abs_of_nonneg (by positivity : 0 ≤ K^4)]
  exact ⟨h₀,(slice_derivative h.threshold y z).trans h₁⟩

/-- Every subpower family eventually satisfies both tests at the required dyadic speed. -/
theorem eventually_allowance {S : Packets} {η : ℝ} (hS : Slow S) (hη : 0 < η) :
    ∀ᶠ n in atTop, Allowance (S.P n) (speed n) (sc n η) := by
  filter_upwards [hS 0 0 speedPower (by norm_num [speedPower]),hS 0 6 η hη,hS 1 6 η hη]
    with n hk h₀ h₁
  exact ⟨(le_max_left _ _).trans hk,
    (le_max_left _ _).trans ((le_max_right _ _).trans h₀),
    (le_max_left _ _).trans ((le_max_right _ _).trans h₁)⟩

end BoltzmannBlowup.Fluid.GaussianPulse.Signed
