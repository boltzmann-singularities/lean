module

public import BoltzmannBlowup.Fluid.Gain.Cone
public import BoltzmannBlowup.Collision.RadialChange

/-!
# The Carleman formula with the normalised angular measure

Section 4, `sec:gain`, integration on collision planes before
`eq:plane` (4.3). We first change the incoming partner at fixed
scattering direction. The remaining hemisphere is mapped to the
orthogonal plane by `hemisphere_integral`. Main results
`lintegral_carleman` and `carleman_fiber` hold for arbitrary measurable
nonnegative integrands, without a finiteness condition.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Submodule
open scoped ENNReal Real RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Gain

/-- Normal to the plane, pointing from the slower velocity to v. -/
def planeNormal (v z : Vel) := -(‖z - v‖⁻¹) • (z - v)

/-- For distinct velocities the prescribed normal has length one. -/
theorem planeNormal_unit {v z : Vel} (hz : z ≠ v) : ‖planeNormal v z‖ = 1 := by
  have ha := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  rw [planeNormal, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ ha.ne']

/-- Orthogonality of the transverse increment and the displacement z−v. -/
theorem planeNormal_orthogonal {v z : Vel} (hz : z ≠ v) (P : PlaneFrame (planeNormal v z))
    (b : Plane) : ⟪z - v, P.embed b⟫ = 0 := by
  have h : ⟪-(‖z - v‖⁻¹) • (z - v), P.embed b⟫ = 0 := P.orthogonal b
  rw [real_inner_smul_left] at h
  exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr
    (inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))))

/-- Fixed-direction density resulting from inversion of the second outgoing
velocity, with the recovered first outgoing velocity retained. -/
def carlemanContribution (v : Vel) (F : Vel → Vel → ℝ≥0∞)
    (σ : sphere (0 : Vel) 1) (z : Vel) : ℝ≥0∞ :=
  if ⟪σ.val, z - v⟫ < 0 then
    ENNReal.ofReal (4 * ‖z - v‖ ^ 2 / ⟪σ.val, z - v⟫ ^ 2) *
      F (z + (-(‖z - v‖ ^ 2) / ⟪σ.val, z - v⟫) • σ.val) z
  else 0

private theorem contribution_measurable (v : Vel) {F : Vel → Vel → ℝ≥0∞}
    (hm : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (carlemanContribution v F)) := by
  unfold Function.uncurry carlemanContribution
  refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
    (Measurable.mul (by fun_prop) ?_) measurable_const
  exact hm.comp (show Measurable (fun p : sphere (0 : Vel) 1 × Vel =>
    (p.2 + (-(‖p.2 - v‖ ^ 2) / ⟪p.1.val, p.2 - v⟫) • p.1.val, p.2)) by fun_prop)

private theorem fixed_direction (v : Vel) (F : Vel → Vel → ℝ≥0∞) (σ : sphere (0 : Vel) 1) :
    (∫⁻ w, F (postV v w σ.val) (postW v w σ.val)) = ∫⁻ z, carlemanContribution v F σ z := by
  have hσ : ‖σ.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using σ.property
  have hW (w : Vel) : postW v (v + w) σ.val =
      v + (1 / 2 : ℝ) • (w - ‖w‖ • σ.val) := by
    rw [postW, norm_sub_rev, add_sub_cancel_left]
    module
  have hV (w : Vel) : postV v (v + w) σ.val =
      postW v (v + w) σ.val + ‖w‖ • σ.val := by
    have h := collision_relative v (v + w) σ.val
    rw [norm_sub_rev, add_sub_cancel_left] at h
    rw [← h]
    abel
  rw [← lintegral_add_left_eq_self (fun w => F (postV v w σ.val) (postW v w σ.val)) v,
    ← lintegral_add_left_eq_self (carlemanContribution v F σ) v]
  simp_rw [hV, hW]
  refine (lintegral_postW_fixed σ.val hσ
    (fun y r => F (v + y + r • σ.val) (v + y))).trans ?_
  rw [← lintegral_indicator (measurableSet_lt (by fun_prop) measurable_const)]
  exact lintegral_congr fun y => by
    simp only [Set.indicator, mem_ofPred_eq, carlemanContribution, add_sub_cancel_left]

/-- Measurable angular representation of the fibre over the second outgoing velocity. -/
def carlemanFiber (v : Vel) (F : Vel → Vel → ℝ≥0∞) (z : Vel) :=
  ∫⁻ σ, carlemanContribution v F σ z ∂scattering

/-- Fubini and the change of variables at fixed direction. -/
theorem carleman_disintegration (v : Vel) {F : Vel → Vel → ℝ≥0∞}
    (hm : Measurable (Function.uncurry F)) :
    (∫⁻ p, F (postV v p.1 p.2.val) (postW v p.1 p.2.val) ∂collisionMeasure) =
      ∫⁻ z, carlemanFiber v F z := by
  let G := fun p : CollisionSpace => F (postV v p.1 p.2.val) (postW v p.1 p.2.val)
  have hG : Measurable G :=
    hm.comp (show Measurable (fun p : CollisionSpace =>
      (postV v p.1 p.2.val, postW v p.1 p.2.val)) by unfold postV postW; fun_prop)
  change (∫⁻ p, G p ∂volume.prod scattering) = _
  rw [lintegral_prod_symm' G hG]
  exact (lintegral_congr (fixed_direction v F)).trans
    (lintegral_lintegral_swap (contribution_measurable v hm).aemeasurable)

private theorem contribution_eq {v z : Vel} (hz : z ≠ v)
    (F : Vel → Vel → ℝ≥0∞) (σ : sphere (0 : Vel) 1) :
    carlemanContribution v F σ z = hemisphere (planeNormal v z) ‖z - v‖ (fun A => F (v + A) z) σ := by
  let e := planeNormal v z
  let a := ‖z - v‖
  let x := ⟪e, σ.val⟫
  have ha : 0 < a := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have he : a • e = -(z - v) := by
    unfold e planeNormal
    rw [smul_smul, mul_neg, mul_inv_cancel₀ ha.ne', neg_one_smul]
  have hc : ⟪σ.val, z - v⟫ = -(a * x) := by
    unfold x
    rw [← real_inner_smul_left, he, inner_neg_left, neg_neg, real_inner_comm]
  have hn : -(a * x) < 0 ↔ 0 < x := by rw [neg_lt_zero, mul_pos_iff_of_pos_left ha]
  unfold carlemanContribution hemisphere
  rw [hc]
  by_cases hx : 0 < x
  · rw [ite_eq_left (hn.mpr hx), ite_eq_left hx, he]
    have h₁ : 4 * a ^ 2 / (-(a * x)) ^ 2 = 4 / x ^ 2 := by field_simp
    have h₂ : -(a ^ 2) / -(a * x) = a / x := by field_simp
    rw [h₁, h₂]
    congr 2
    abel
  · rw [ite_eq_right (mt hn.mp hx), ite_eq_right hx]

/-- The Carleman measure on each plane is the area measure divided by
π times the relative displacement and the incoming relative speed. -/
theorem carleman_fiber {v z : Vel} (hz : z ≠ v)
    (P : PlaneFrame (planeNormal v z)) {F : Vel → Vel → ℝ≥0∞}
    (hm : Measurable (Function.uncurry F)) :
    carlemanFiber v F z =
      ENNReal.ofReal (1 / (π * ‖z - v‖)) *
        ∫⁻ b : Plane, ENNReal.ofReal (planeKernel ‖z - v‖ b) * F (v + P.embed b) z := by
  have hF : Measurable (fun A => F (v + A) z) :=
    hm.comp (show Measurable (fun A => (v + A, z)) by fun_prop)
  rw [carlemanFiber, lintegral_congr (contribution_eq hz F)]
  exact hemisphere_integral P (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) hF

/-- Full plane formula in Section 4 with any choice of transverse
orthonormal frames. The omitted diagonal has zero velocity measure. -/
theorem lintegral_carleman (v : Vel) {F : Vel → Vel → ℝ≥0∞}
    (hm : Measurable (Function.uncurry F))
    (P : ∀ z, z ≠ v → PlaneFrame (planeNormal v z)) :
    (∫⁻ p, F (postV v p.1 p.2.val) (postW v p.1 p.2.val) ∂collisionMeasure) =
      ∫⁻ z, if hz : z ≠ v then
        ENNReal.ofReal (1 / (π * ‖z - v‖)) *
          ∫⁻ b : Plane, ENNReal.ofReal (planeKernel ‖z - v‖ b) * F (v + (P z hz).embed b) z
        else 0 := by
  rw [carleman_disintegration v hm]
  refine lintegral_congr_ae ?_
  filter_upwards [volume.ae_ne v] with z hz
  rw [dite_eq_left hz]
  exact carleman_fiber hz (P z hz) hm

end BoltzmannBlowup.Fluid.Gain
