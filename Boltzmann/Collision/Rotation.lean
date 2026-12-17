module

public import Boltzmann.Collision.Operator
public import Boltzmann.Collision.Frames

/-!
# Half-angle and pre-postcollisional transformations

In the proof of `eq:change` (2.1) in §2 the outgoing displacement and the
velocity jump are the two columns of `gainFrame`, at scales Rc and
Rcρ. The full-angle reflection `postFrame` exchanges the incoming
and outgoing relative directions, which is needed in §5. Both changes
preserve the law of orthonormal frames. No angular integral has yet
been taken here.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open MeasureTheory Set
open scoped RealInnerProductSpace

/-- Reflection mixing the two columns, with first row (a,b). -/
def mixFrame (a b : ℝ) (p : Vel × Vel) : Vel × Vel :=
  (a • p.1 + b • p.2, b • p.1 - a • p.2)

/-- The first column has the Euclidean norm of its coefficient vector. -/
theorem norm_frame_combination {p : Vel × Vel} (hp : p ∈ frames) (a b : ℝ) :
    ‖a • p.1 + b • p.2‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hp.2.2,
    norm_smul, norm_smul, hp.1, hp.2.1, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_one, mul_one, sq_abs, sq_abs]
  ring

/-- Orthogonal mixing preserves the frame constraints. -/
theorem mixFrame_mem {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    MapsTo (mixFrame a b) frames frames := by
  intro p hp
  refine ⟨?_, ?_, ?_⟩
  · change ‖a • p.1 + b • p.2‖ = 1
    exact (sq_eq_one_iff.mp ((norm_frame_combination hp a b).trans hab)).resolve_right
      (by have := norm_nonneg (a • p.1 + b • p.2); linarith)
  · change ‖b • p.1 - a • p.2‖ = 1
    rw [sub_eq_add_neg, ← neg_smul]
    have h := norm_frame_combination hp b (-a)
    rw [neg_sq, add_comm (b ^ 2), hab] at h
    exact (sq_eq_one_iff.mp h).resolve_right
      (by have := norm_nonneg (b • p.1 + (-a) • p.2); linarith)
  · change ⟪a • p.1 + b • p.2, b • p.1 - a • p.2⟫ = 0
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hp.1, hp.2.1, hp.2.2, (show ⟪p.2, p.1⟫ = 0 from (real_inner_comm _ _).trans hp.2.2)]
    ring

/-- Reflections in the plane of the two columns preserve the joint law. -/
theorem preserve_mixFrame {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    MeasurePreserving (mixFrame a b) frameLaw frameLaw := by
  apply frameLaw_equivariant (by unfold mixFrame; fun_prop) (mixFrame_mem hab)
  intro T p
  simp only [mixFrame, Prod.map, map_add, map_smul, map_sub]

/-- The velocity factor 1/c in `eq:change`. -/
def stretch (ρ : ℝ) : ℝ := Real.sqrt (1 + ρ ^ 2)

/-- The scaling factor is positive for every ρ. -/
theorem stretch_pos (ρ : ℝ) : 0 < stretch ρ := by
  unfold stretch
  positivity

/-- The square of the scaling factor. -/
theorem stretch_sq (ρ : ℝ) : stretch ρ ^ 2 = 1 + ρ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Reflection through the half-angle in the Carleman gain. -/
def gainFrame (ρ : ℝ) : Vel × Vel → Vel × Vel :=
  mixFrame (-(stretch ρ)⁻¹) (-ρ / stretch ρ)

/-- The directions after the change of variables have the same joint law. -/
theorem preserve_gainFrame (ρ : ℝ) : MeasurePreserving (gainFrame ρ) frameLaw frameLaw := by
  apply preserve_mixFrame
  rw [neg_sq, div_pow, neg_sq, inv_pow, stretch_sq]
  have : 0 < 1 + ρ ^ 2 := by positivity
  field_simp

/-- Reflection exchanging the old and new relative velocity. -/
def postFrame (ρ : ℝ) : Vel × Vel → Vel × Vel :=
  mixFrame ((1 - ρ ^ 2) / (1 + ρ ^ 2)) (2 * ρ / (1 + ρ ^ 2))

/-- Pythagorean identity for the full-angle coefficients. -/
theorem scatter_sq (ρ : ℝ) :
    ((1 - ρ ^ 2) / (1 + ρ ^ 2)) ^ 2 + (2 * ρ / (1 + ρ ^ 2)) ^ 2 = 1 := by
  have : 0 < 1 + ρ ^ 2 := by positivity
  field_simp
  ring

/-- The full-angle change is measure preserving. -/
theorem preserve_postFrame (ρ : ℝ) : MeasurePreserving (postFrame ρ) frameLaw frameLaw :=
  preserve_mixFrame (scatter_sq ρ)

/-- The outgoing scattering vector is a unit vector. -/
theorem norm_scatter {n ω : Vel} (hn : ‖n‖ = 1) (hω : ‖ω‖ = 1)
    (h : ⟪n, ω⟫ = 0) (ρ : ℝ) : ‖scatter n ρ ω‖ = 1 :=
  (mixFrame_mem (scatter_sq ρ) (show (n, ω) ∈ frames from ⟨hn, hω, h⟩)).1

/-- The angle is the one prescribed by the half-angle tangent. -/
theorem inner_scatter {n ω : Vel} (hn : ‖n‖ = 1) (h : ⟪n, ω⟫ = 0) (ρ : ℝ) :
    ⟪n, scatter n ρ ω⟫ = Real.cos (angle ρ) := by
  rw [scatter, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hn, h, angle, Real.cos_two_mul, Real.cos_arctan]
  have hp : 0 < Real.sqrt (1 + ρ ^ 2) := by positivity
  rw [one_div, inv_pow, Real.sq_sqrt (by positivity)]
  have : 0 < 1 + ρ ^ 2 := by positivity
  field_simp
  ring

/-- A second scattering in the reflected frame recovers the incoming direction. -/
theorem scatter_postFrame (ρ : ℝ) (p : Vel × Vel) :
    scatter (postFrame ρ p).1 ρ (postFrame ρ p).2 = p.1 := by
  let a := (1 - ρ ^ 2) / (1 + ρ ^ 2)
  let b := 2 * ρ / (1 + ρ ^ 2)
  have h : a ^ 2 + b ^ 2 = 1 := scatter_sq ρ
  change a • (a • p.1 + b • p.2) + b • (b • p.1 - a • p.2) = p.1
  calc
    _ = (a ^ 2 + b ^ 2) • p.1 := by module
    _ = p.1 := by rw [h, one_smul]

private theorem scatter_diff (ρ : ℝ) (p : Vel × Vel) :
    scatter p.1 ρ p.2 - p.1 = (2 * ρ / stretch ρ) • (gainFrame ρ p).2 := by
  simp only [scatter, gainFrame, mixFrame, smul_sub, smul_smul]
  have h := stretch_pos ρ
  rw [show 2 * ρ / stretch ρ * (-ρ / stretch ρ) = -2 * ρ ^ 2 / (1 + ρ ^ 2) by
        rw [← stretch_sq]; field_simp]
  rw [show 2 * ρ / stretch ρ * -(stretch ρ)⁻¹ = -(2 * ρ / (1 + ρ ^ 2)) by
        rw [← stretch_sq]; field_simp]
  rw [show (1 - ρ ^ 2) / (1 + ρ ^ 2) = -2 * ρ ^ 2 / (1 + ρ ^ 2) + 1 by
        field_simp; ring]
  module

private theorem scatter_sum (ρ : ℝ) (p : Vel × Vel) :
    p.1 + scatter p.1 ρ p.2 = (-2 / stretch ρ) • (gainFrame ρ p).1 := by
  simp only [scatter, gainFrame, mixFrame, smul_add, smul_smul]
  have h := stretch_pos ρ
  rw [show -2 / stretch ρ * -(stretch ρ)⁻¹ = 2 / (1 + ρ ^ 2) by
        rw [← stretch_sq]; field_simp]
  rw [show -2 / stretch ρ * (-ρ / stretch ρ) = 2 * ρ / (1 + ρ ^ 2) by
        rw [← stretch_sq]; field_simp]
  rw [show (1 - ρ ^ 2) / (1 + ρ ^ 2) = 2 / (1 + ρ ^ 2) - 1 by
        field_simp; ring]
  module

/-- The outgoing velocities are z and v+q of `eq:change` after setting R = r/c. -/
theorem post_gainFrame (v : Vel) (ρ : ℝ) {r : ℝ} (hr : 0 < r)
    {p : Vel × Vel} (hp : p ∈ frames) :
    let w := v - (stretch ρ * r) • p.1
    let σ := scatter p.1 ρ p.2
    postV v w σ = v + (r * ρ) • (gainFrame ρ p).2 ∧
    postW v w σ = v + r • (gainFrame ρ p).1 := by
  have h := stretch_pos ρ
  have hR := mul_pos h hr
  let R := stretch ρ * r
  have hw : ‖v - (v - R • p.1)‖ = R := by
    rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg hR.le, hp.1, mul_one]
  dsimp only [postV, postW]
  rw [hw]
  constructor
  · calc
      _ = v + (R / 2) • (scatter p.1 ρ p.2 - p.1) := by unfold R; module
      _ = _ := by
        rw [scatter_diff, smul_smul, show R / 2 * (2 * ρ / stretch ρ) = r * ρ by
          unfold R; field_simp]
  · calc
      _ = v - (R / 2) • (p.1 + scatter p.1 ρ p.2) := by unfold R; module
      _ = _ := by
        rw [scatter_sum, smul_smul, show R / 2 * (-2 / stretch ρ) = -r by
          unfold R; field_simp, neg_smul, sub_neg_eq_add]

end Boltzmann
