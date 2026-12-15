module

public import BoltzmannBlowup.Fluid.Regular.Shear

/-!
# Uniform control of the weighted perturbation source

For the spatial estimate of §2, `eq:background`, first subtract the
equilibrium product, which cancels between gain and loss. In each term
the faster input either carries the perturbation or supplies a Gaussian
factor to pay for the transport shear of the other input.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannBlowup.Fluid.Regular

variable {ε S t N A B D : ℝ} {k : ℕ} {F : Phase → ℝ}

private theorem ordered (hε : 0 < ε) (ht : t ∈ Icc 0 S) (hN : 0 ≤ N)
    (hA : 0 ≤ A) (ha : ∀ u, (1+‖u‖)^k * |sqrtM u| ≤ A)
    (hB : 0 ≤ B) (hb : ∀ z, |F z| ≤ B)
    (hd : ∀ z, cutWeight k N z * |F z - equilibrium z| ≤ D)
    {u v : Vel} (hu : ‖v‖ ≤ 2 * ‖u‖) (x w : Vel) :
    cutWeight k N (back ε t (x,v)) *
      |F (back ε t (x,u)) * F (back ε t (x,w)) - sqrtM u * sqrtM w| ≤
        (2 * shearBound ε S ^ 2)^k * (B+A) * D := by
  let K := (2 * shearBound ε S ^ 2)^k
  let W := cutWeight k N
  let z := back ε t (x,v)
  let y := back ε t (x,u)
  let r := back ε t (x,w)
  have hK : 0 ≤ K := by unfold K; positivity
  have hw : 0 ≤ W z := cutWeight_nonneg hN _ _
  have h₁ : W z * |(F y - sqrtM u) * F r| ≤ K * B * D := by
    rw [abs_mul]
    calc
      _ ≤ K * W y * (|F y - sqrtM u| * B) :=
        mul_le_mul (cutWeight_fast hε ht hN hu x k)
          (mul_le_mul_of_nonneg_left (hb r) (abs_nonneg _)) (by positivity)
          (mul_nonneg hK (cutWeight_nonneg hN _ _))
      _ = K * B * (W y * |F y - sqrtM u|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hd y) (by positivity)
  have h₂ : W z * |sqrtM u * (F r - sqrtM w)| ≤ K * A * D := by
    rw [abs_mul]
    calc
      _ ≤ K * (1+‖u‖)^k * W r * (|sqrtM u| * |F r - sqrtM w|) :=
        mul_le_mul_of_nonneg_right (cutWeight_other hε ht hN hu x w k) (by positivity)
      _ = K * ((1+‖u‖)^k * |sqrtM u|) * (W r * |F r - sqrtM w|) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (ha _) hK) (hd r)
        (mul_nonneg (cutWeight_nonneg hN _ _) (abs_nonneg _)) (by positivity)
  change W z * |F y * F r - sqrtM u * sqrtM w| ≤ K * (B + A) * D
  rw [show F y * F r - sqrtM u * sqrtM w =
    (F y - sqrtM u) * F r + sqrtM u * (F r - sqrtM w) by ring]
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) hw).trans ?_
  rw [mul_add]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

private theorem pair (hε : 0 < ε) (ht : t ∈ Icc 0 S) (hN : 0 ≤ N)
    (hA : 0 ≤ A) (ha : ∀ u, (1+‖u‖)^k * |sqrtM u| ≤ A)
    (hB : 0 ≤ B) (hb : ∀ z, |F z| ≤ B)
    (hd : ∀ z, cutWeight k N z * |F z - equilibrium z| ≤ D)
    {u w : Vel} (z : Phase) (hv : ‖z.2‖ ≤ ‖u‖ + ‖w‖) :
    cutWeight k N z *
      |fibre ε t F z u * fibre ε t F z w - sqrtM u * sqrtM w| ≤
        (2 * shearBound ε S ^ 2)^k * (B+A) * D := by
  let x := freeX ε t z.1 z.2
  have he : back ε t (x,z.2) = z := by
    simp only [x,back,freeX_undo]
  by_cases hu : ‖z.2‖ ≤ 2 * ‖u‖
  · have h := ordered hε ht hN hA ha hB hb hd hu x w
    rw [he] at h
    exact h
  · have h := ordered hε ht hN hA ha hB hb hd
      (show ‖z.2‖ ≤ 2 * ‖w‖ by linarith only [hu,hv]) x u
    rw [he,mul_comm (sqrtM w),mul_comm (F (back ε t (x,w)))] at h
    exact h

private theorem weighted_integrand (hε : 0 < ε) (ht : t ∈ Icc 0 S) (hN : 0 ≤ N)
    (hA : 0 ≤ A) (ha : ∀ u, (1+‖u‖)^k * |sqrtM u| ≤ A)
    (hB : 0 ≤ B) (hb : ∀ z, |F z| ≤ B)
    (hd : ∀ z, cutWeight k N z * |F z - equilibrium z| ≤ D)
    (z : Phase) (p : CollisionSpace) :
    cutWeight k N z * |gammaTerm (fibre ε t F z) (fibre ε t F z) z.2 p| ≤
      2 * (2 * shearBound ε S ^ 2)^k * (B+A) * D * sqrtM p.1 := by
  let u := postV z.2 p.1 p.2.val
  let w := postW z.2 p.1 p.2.val
  have hσ : ‖p.2.val‖ = 1 := by
    simpa only [Metric.mem_sphere,dist_zero_right] using p.2.property
  have he : ‖u‖^2 + ‖w‖^2 = ‖z.2‖^2 + ‖p.1‖^2 := collision_energy _ _ _ hσ
  have hv : ‖z.2‖ ≤ ‖u‖ + ‖w‖ := by
    nlinarith only [he,norm_nonneg u,norm_nonneg w,sq_nonneg ‖p.1‖,
      mul_nonneg (norm_nonneg u) (norm_nonneg w)]
  have h₁ := pair hε ht hN hA ha hB hb hd z hv
  have h₂ := pair hε ht hN hA ha hB hb hd z
    (show ‖z.2‖ ≤ ‖z.2‖ + ‖p.1‖ from le_add_of_nonneg_right (norm_nonneg _))
  let f := fibre ε t F z
  have hi : QplusTerm f f z.2 p - f z.2 * f p.1 =
      (f u * f w - sqrtM u * sqrtM w) - (f z.2 * f p.1 - sqrtM z.2 * sqrtM p.1) := by
    have hq : sqrtM u * sqrtM w = sqrtM z.2 * sqrtM p.1 := sqrtM_pair z.2 p
    rw [hq,sub_sub_sub_cancel_right]
    rfl
  rw [gammaTerm_self,hi,abs_mul,abs_of_pos (sqrtM_pos _),mul_comm (sqrtM _),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sqrtM_pos _).le
  refine (mul_le_mul_of_nonneg_left (abs_sub ..) (cutWeight_nonneg hN _ _)).trans ?_
  rw [mul_add]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- Uniform propagation constant for a phase weight of order k. It is
independent of the truncation level and of the upper bound on the weighted
perturbation itself. -/
theorem weighted_source (hε : 0 < ε) (hB : 0 ≤ B) (S : ℝ) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℝ, 0 ≤ N → ∀ t ∈ Icc 0 S,
      ∀ (F : Phase → ℝ) (D : ℝ), (∀ z, |F z| ≤ B) →
      (∀ z, cutWeight k N z * |F z - equilibrium z| ≤ D) →
      ∀ z, cutWeight k N z * |source ε t F z| ≤ K * D := by
  obtain ⟨A,hA,ha⟩ := sqrtM_decay k
  have := partnerMass_nonneg
  let C := 2 * (2 * shearBound ε S ^ 2)^k * (B+A)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨ε⁻¹ ^ 2 * C * partnerMass,by positivity,?_⟩
  intro N hN t ht F D hb hd z
  rw [source,abs_mul,abs_of_nonneg (sq_nonneg _),mul_left_comm,
    ← abs_of_nonneg (cutWeight_nonneg hN k z),← abs_mul,
    Γ,← integral_const_mul,← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le
    (partner_integrable.const_mul (C * D)) ?_) (sq_nonneg _)).trans_eq ?_
  · refine Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (cutWeight_nonneg hN k z)]
    exact weighted_integrand hε ht hN hA ha hB hb hd z p
  · rw [integral_const_mul,partnerMass]
    ring

end BoltzmannBlowup.Fluid.Regular
