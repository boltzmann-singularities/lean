module

public import Landau.Construction.Profile
public import Landau.Diffusion.Change
public import Landau.Linear.Smooth
public import Landau.Hydro.Main

/-!
# Equivalence with the physical equation

In (1.1) (`eq:Landau`) we take the kinetic derivative along each free
line. This gives the right derivative at zero and the classical
material derivative in the interior. `physical_hessian` identifies the
second velocity derivative at fixed x with Y², without differentiating
the time-dependent shear in space. `Controlled.landau` converts (2.1)
into (1.1), and `Controlled.hydrodynamics` connects the same solution
to the limits in (1.4) (`eq:hydro`).
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Landau

/-- Absolute convergence and the equation at every point along each characteristic. -/
def LandauEquation (f : Gas) : Prop :=
  (∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, FiniteCollision (f t x) v) ∧
  ∀ t ∈ Ico (0 : ℝ) 1, ∀ x v,
    HasDerivWithinAt (fun r => f r (x + r • v) v)
      (collision (f t (x + t • v)) v) (Ico 0 1) t

/-- Invariance under simultaneous linear isometries in moving coordinates. -/
def RotationInvariant (g : ℝ → Phase → ℝ) : Prop :=
  ∀ t ∈ Ico (0 : ℝ) 1, ∀ R : Vel ≃ₗᵢ[ℝ] Vel, ∀ y v : Vel, g t (R y, R v) = g t (y, v)

/-- Nonnegative competitors in the uniqueness clause of Theorem 1. Continuity
and two velocity derivatives suffice here because the transport derivative
is imposed directly in `LandauEquation`. -/
structure Competitor (ε : ℝ) (f : Gas) : Prop where
  /-- The prescribed initial datum. -/
  datum_eq : ∀ x v, f 0 x v = datum ε x v
  /-- Nonnegativity before focusing. -/
  nonneg : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, 0 ≤ f t x v
  /-- Joint continuity on every compact time slab. -/
  continuous : ∀ T ∈ Ico (0 : ℝ) 1, ContinuousOn
    (fun p : ℝ × Phase => f p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ)
  /-- Twice continuously differentiable velocity slices. -/
  velocity : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x, ContDiff ℝ 2 (f t x)
  /-- The equation and absolute convergence of its coefficients. -/
  equation : LandauEquation f
  /-- The comparison constant may depend on the time slab. -/
  bound : ∀ T ∈ Ico (0 : ℝ) 1, ∃ A : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x v,
    f t x v ≤ A * P (x + (1 - t) • v) v

/-- Pointwise uniqueness among competitors. -/
def UniqueBeforeFocus (ε : ℝ) (f : Gas) : Prop :=
  ∀ h : Gas, Competitor ε h → ∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, h t x v = f t x v

/-- Linear part of the map from physical velocity to a moving phase point. -/
def velocityLift (s : ℝ) : Vel →L[ℝ] Phase :=
  (s • ContinuousLinearMap.id ℝ Vel).prod (ContinuousLinearMap.id ℝ Vel)

/-- Evaluation of the velocity lift. -/
@[simp] theorem velocityLift_apply (s : ℝ) (w : Vel) : velocityLift s w = (s • w, w) := rfl

/-- Pulling back a phase function along a velocity slice preserves smoothness. -/
theorem velocity_slice_smooth {g : Phase → ℝ} (hg : ContDiff ℝ ∞ g) (x : Vel) (s : ℝ) :
    ContDiff ℝ ∞ (fun w : Vel => g (x + s • w, w)) :=
  hg.comp (show ContDiff ℝ ∞ (fun w : Vel => (x + s • w, w)) by fun_prop)

/-- Second velocity derivative through the affine shear, for arbitrary directions. -/
theorem velocity_slice_hessian {g : Phase → ℝ} (hg : ContDiff ℝ ∞ g)
    (x : Vel) (s : ℝ) (v a b : Vel) :
    fderiv ℝ (fderiv ℝ (fun w : Vel => g (x + s • w, w))) v a b =
      fderiv ℝ (fderiv ℝ g) (x + s • v, v) (velocityLift s a) (velocityLift s b) := by
  let G := fun p : Phase => g ((x, (0 : Vel)) + p)
  have hd : ContDiff ℝ ∞ G := hg.comp (contDiff_const.add contDiff_id)
  have he : (fun w : Vel => g (x + s • w, w)) = G ∘ velocityLift s := by
    ext w
    simp [G]
  rw [he]
  have hi : iteratedFDeriv ℝ 2 (G ∘ velocityLift s) v ![a, b] =
      fderiv ℝ (fderiv ℝ (G ∘ velocityLift s)) v a b := by simp [iteratedFDeriv_two_apply]
  rw [← hi]
  rw [
    (velocityLift s).iteratedFDeriv_comp_right hd v (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  unfold G
  rw [iteratedFDeriv_comp_add_left, iteratedFDeriv_two_apply]
  simp

/-- Velocity Hessian in (1.1) written using the Y directions of (2.1). -/
theorem physical_hessian {ε t : ℝ} {g : ℝ → Phase → ℝ} (hg : ContDiff ℝ ∞ (g t))
    (x v : Vel) (i j : Fin 3) :
    fderiv ℝ (fderiv ℝ (physical ε g t x)) v (basisVec i) (basisVec j) =
      ε * fderiv ℝ (fderiv ℝ (g t)) (x + (1 - t) • v, v) (yDir (1 - t) i) (yDir (1 - t) j) := by
  let F := fun w : Vel => g t (x + (1 - t) • w, w)
  have hd : ContDiffAt ℝ (↑(2 : ℕ)) F v :=
    ((velocity_slice_smooth hg x (1 - t)).of_le (by simp)).contDiffAt
  have he : physical ε g t x = ε • F := rfl
  have hi := congrArg (fun A => A ![basisVec i, basisVec j])
    (iteratedFDeriv_const_smul_apply (a := ε) hd)
  rw [he]
  change _ = ε * fderiv ℝ (fderiv ℝ (g t)) _ (velocityLift (1 - t) (basisVec i))
    (velocityLift (1 - t) (basisVec j))
  rw [← velocity_slice_hessian hg]
  simpa only [smul_apply, smul_eq_mul, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] using hi

/-- Both terms of the collision operator scale quadratically in the amplitude. -/
theorem collision_physical {ε t : ℝ} {g : ℝ → Phase → ℝ} (hg : ContDiff ℝ ∞ (g t))
    (x v : Vel) :
    collision (physical ε g t x) v = ε * movingRhs ε (1 - t) (g t) (x + (1 - t) • v, v) := by
  simp only [collision, physical_collisionMatrix, Matrix.smul_apply, smul_eq_mul, physical_hessian hg,
    movingRhs, diffuse, mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · unfold physical
    ring

namespace Controlled

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
include hg

/-- Equation (1.1) on every characteristic, including the initial endpoint. -/
theorem landau : LandauEquation (physical ε g) := by
  constructor
  · intro t ht x v
    exact physical_finiteCollision (hg.potential _ ht _) (hg.smooth _ ht).continuous.measurable
  intro t ht x v
  rw [collision_physical (hg.smooth _ ht), add_assoc, ← add_smul, add_sub_cancel, one_smul]
  simp only [physical_along]
  exact (hg.equation ht (x + v, v)).const_mul ε

/-- Measurable velocity slices for use in the moment theorems. -/
theorem measurable_velocity {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (x : Vel) :
    Measurable (physical ε g t x) :=
  (velocity_slice_smooth (hg.smooth _ ht) x (1 - t)).continuous.measurable.const_mul ε

/-- The constructed physical density belongs to the comparison class. -/
theorem competitor : Competitor ε (physical ε g) where
  datum_eq := hg.datum_eq
  nonneg := fun _ ht x v => (hg.positive ht x v).le
  continuous := by
    intro T hT
    have h := (hg.joint _ hT).continuousOn.comp
      (f := fun p : ℝ × Phase => (p.1, (p.2.1 + (1 - p.1) • p.2.2, p.2.2)))
      (by fun_prop : ContinuousOn _ (Icc 0 T ×ˢ (univ : Set Phase))) (fun _ hp => ⟨hp.1, trivial⟩)
    exact continuousOn_const.mul h
  velocity := fun t ht x =>
    (contDiff_const.mul (velocity_slice_smooth (hg.smooth t ht) x (1 - t))).of_le (by simp)
  equation := hg.landau
  bound := by
    intro T hT
    refine ⟨(1 + |3 * C 0| * ε) * ε, fun t ht x v => ?_⟩
    refine (le_abs_self _).trans ((hg.profile.abs_le_free hg.pos
      ⟨ht.1, ht.2.trans_lt hT.2⟩ x v).trans_eq ?_)
    exact (mul_assoc _ _ _).symm

/-- The full hydrodynamic conclusions (1.4) for the same density. -/
theorem hydrodynamics : HydroLimit ε (physical ε g) :=
  hydro_limit hg.pos hg.profile fun _ ht => hg.measurable_velocity ht

end Controlled
end Landau
