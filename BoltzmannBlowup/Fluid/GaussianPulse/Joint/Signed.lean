module

public import BoltzmannBlowup.Fluid.GaussianPulse.Joint.Scalar
public import BoltzmannBlowup.Fluid.GaussianPulse.Jets.Signed

/-!
# The signed lift under moving-frame differentiation

The packet estimate (`eq:liftdecay`) already includes all simultaneous
linear changes. Use its full spatial decay and the spare inverse power
of speed for a bound uniform in the shell index. The chain rule then
restricts the estimate to the moving frame of §5.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Joint

open Pulse Lift
open BoltzmannBlowup.Fluid.Classical (Motion)

variable {S : Packets} {d M : ℝ} {n m : ℕ}

private def jointLift (S : Packets) (n : ℕ) (p : Phase) (u : Param) : ℝ :=
  (S.P n).A (speed n) (p.1 + u.1 p.1,p.2 + u.1 p.2 + u.2)

private theorem lift_smooth (hn : (S.P n).K₀ ≤ speed n) (p : Phase) :
    ContDiff ℝ ∞ (jointLift S n p) :=
  ((S.P n).A_smooth _ hn).comp
    (show ContDiff ℝ ∞ (fun u : Param => (p.1 + u.1 p.1,p.2 + u.1 p.2 + u.2)) by fun_prop)

private theorem price_le {A : ℝ} (hA : 0 ≤ A) (hd : d ≤ 1/128)
    (hn : (S.P n).K₀ ≤ speed n) (p : Phase) {i : ℕ}
    (h : price (S.P n) i ≤ A * sc n γ) :
    ‖iteratedFDeriv ℝ i (jointLift S n p) 0‖ ≤ A * Jets.envelope d n p := by
  let y := transverse p.2 p.1
  let z := (speed n)⁻¹ • p.1
  have hy := bracket_pos y
  have hz := bracket_pos z
  have hK := speed_pos n
  have he := ((S.P n).joint_bound i 4096).choose_spec.2 (speed n) hn p.1 p.2
  have hp : ((S.P n).joint_bound i 4096).choose ≤ A * sc n γ :=
    (le_max_right _ _).trans h
  have h₁ : A * sc n γ * speed n ^ (-(4:ℝ)) ≤ A * (sc n (-d) * (speed n ^ 3)⁻¹) := by
    rw [mul_assoc, speed, sc_rpow, sc_pow, sc_inv, sc_mul, sc_mul]
    refine mul_le_mul_of_nonneg_left (sc_le n ?_) hA
    norm_num [γ, speedPower]
    linarith
  have h₂ : bracket y ^ (-(4096:ℝ)) * bracket z ^ (-(4096:ℝ)) ≤ shape n p.1 p.2 := by
    refine le_trans ?_ (lift_shape _ _ _)
    exact mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le (one_le_bracket y) (by norm_num))
      (Real.rpow_le_rpow_of_exponent_le (one_le_bracket z) (by norm_num))
      (by positivity) (by positivity)
  refine he.trans ?_
  simp only [Nat.cast_ofNat]
  rw [Jets.envelope, mul_assoc (_ * _), ← mul_assoc A]
  exact mul_le_mul ((mul_le_mul_of_nonneg_right hp (by positivity)).trans h₁)
    h₂ (by positivity) (by have := sc_pos n (-d); positivity)

/-- Joint derivatives of the signed lift before inserting the Gaussian.
The threshold is independent of the differentiation order. -/
theorem lift_bound (S : Packets) (hd : d ≤ 1/128) (ε : ℝ) (m : ℕ) (hM : 1 ≤ M) :
    ∃ C > (0:ℝ), ∀ {a : Motion}, a.Tame m M → ∀ n, (S.P n).K₀ ≤ speed n →
      ∀ p, Jets.Bound m ((S.P n).A (speed n) ∘ move ε n p a)
        (C * Jets.envelope d n p) := by
  obtain ⟨A,hA,ha⟩ := S.uniform m
  obtain ⟨B,hB,hb⟩ := compose_bound ε m hM
  refine ⟨B*A, by positivity, fun {a} ht n hn p => ?_⟩
  let L := smallSecond (Vel →L[ℝ] Vel) n
  let g := jointLift S n p ∘ L
  have hg : ContDiff ℝ ∞ g := (lift_smooth hn p).comp L.contDiff
  have he : (S.P n).A (speed n) ∘ move ε n p a = g ∘ parameter ε 1 a := by
    funext q
    have hq : parameter ε 1 a q =
        (a.A q - ContinuousLinearMap.id ℝ Vel, ε⁻¹ • a.b q) := by
      rw [parameter, one_smul]
      rfl
    simp only [g,L,Function.comp_apply,move,jointLift,hq,smallSecond_apply,
      sub_apply,ContinuousLinearMap.id_apply,add_sub_cancel,radius]
  have h (i : ℕ) (hi : i ≤ m) :
      ‖iteratedFDeriv ℝ i g 0‖ ≤ A * Jets.envelope d n p :=
    (jet_restrict (lift_smooth hn p) L (smallSecond_le _ _) i).trans
      (price_le hA.le hd hn p (ha n i hi))
  rw [he]
  exact (hb ht (le_refl 1) hg h).mono (le_of_eq (by rw [one_pow, mul_one, mul_assoc]))

/-- After Gaussian multiplication only the cost of differentiating the
Gaussian remains in the bound. -/
theorem signed_bound (S : Packets) (hd : d ≤ 1/128) (ε : ℝ) (m : ℕ) (hM : 1 ≤ M) :
    ∃ C > (0:ℝ), ∀ {a : Motion}, a.Tame m M → ∀ n, (S.P n).K₀ ≤ speed n →
      ∀ p, Jets.Bound m (signedPart S n ∘ move ε n p a)
        (C * loss m n p * gaussian n p.1 * Jets.envelope d n p) := by
  obtain ⟨A,hA,ha⟩ := gaussian_bound ε m hM
  obtain ⟨B,hB,hb⟩ := lift_bound S hd ε m hM
  refine ⟨2^m*A*B, by positivity, fun {a} ht n hn p => ?_⟩
  exact ((ha ht n p).mul (hb ht n hn p)).mono (le_of_eq (by ring))

end BoltzmannBlowup.Fluid.GaussianPulse.Joint
