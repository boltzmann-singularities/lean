module

public import Landau.Focusing.Integration
public import Landau.Singularity.Curvature

/-!
# From curvature growth to the complete spatial Hessian

For §4.5 we integrate the mixed equation before restoring the amplitude.
At zero velocity the physical and moving space slices have identical
arguments. At the centre, simultaneous rotational symmetry determines
all entries from a single component. This yields the matrix version of
(1.5) (`eq:sing`).
-/

@[expose] public section
noncomputable section

open Set Real Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace Landau.Focusing
open Singularity

/-- The first diagonal entry of the spatial Hessian of g at zero velocity. -/
def diagonal (g : ℝ → Phase → ℝ) (t : ℝ) (x : Vel) : ℝ :=
  mixed (xx 0 0) 1 (g t) (x, 0)

/-- Its right-hand side from the differentiated moving equation. -/
def diagonalRhs (ε : ℝ) (g : ℝ → Phase → ℝ) (t : ℝ) (x : Vel) : ℝ :=
  mixed (xx 0 0) 1 (movingRhs ε (1 - t) (g t)) (x, 0)

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} {t : ℝ}

/-- Time differentiation at an interior time, with the spatial direction fixed. -/
theorem diagonal_deriv (hg : Controlled ε C g) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (x : Vel) :
    HasDerivAt (fun u => diagonal g u x) (diagonalRhs ε g r x) r :=
  (hg.dt (xx 0 0) 1 r ⟨hr.1.le, hr.2⟩ (x, 0)).hasDerivAt
    (mem_of_superset (isOpen_Ioo.mem_nhds hr) Ioo_subset_Ico_self)

/-- The initial term of the time integration is continuous in position. -/
theorem diagonal_continuous (hg : Controlled ε C g) (ht : t ∈ Ico (0 : ℝ) 1) :
    Continuous (diagonal g t) :=
  (Bernstein.mixed_smooth (xx 0 0) 1 (hg.smooth _ ht)).continuous.comp
    (continuous_id.prodMk continuous_const)

/-- Curvature asymptotic before time integration. -/
def CurvatureLimit (ε : ℝ) (g : ℝ → Phase → ℝ) : Prop :=
  NearFocus (fun t x => diagonalRhs ε g t x / Hstar 2 (1 - t)) (k₀ * c g * ε)

/-- Integrated version, valid on any shrinking region |x|D(M) → 0. -/
theorem diagonal_limit (hg : Controlled ε C g) (ha : CurvatureLimit ε g) :
    NearFocus (fun t x => diagonal g t x / √(log (M (1 - t)))) (4 * (k₀ * c g * ε)) :=
  NearFocus.integrate (A := diagonalRhs ε g) ha (diagonal_deriv hg) fun _ hr =>
    (diagonal_continuous hg ⟨hr.1.le, hr.2⟩).continuousAt

/-- The diagonal entry of the actual spatial slice at velocity zero. -/
theorem diagonal_eq (hg : Controlled ε C g) (ht : t ∈ Ico (0 : ℝ) 1) (x : Vel) :
    fderiv ℝ (fderiv ℝ (fun y : Vel => g t (y, 0))) x (basisVec 0) (basisVec 0) =
      diagonal g t x := by
  rw [diagonal, mixed_xx, space_hessian (hg.smooth _ ht)]

/-- The Hessian in physical variables as a bilinear form at the centre. -/
theorem hessian_eq (hg : Controlled ε C g) (hr : RotationInvariant g)
    (ht : t ∈ Ico (0 : ℝ) 1) (e d : Vel) :
    fderiv ℝ (fderiv ℝ (fun x => physical ε g t x 0)) 0 e d =
      ε * (diagonal g t 0 * ⟪e, d⟫) := by
  let F := fun y : Vel => g t (y, 0)
  have hs : ContDiff ℝ ∞ F := space_smooth (hg.smooth _ ht)
  have hF : (fun x => physical ε g t x 0) = ε • F := by ext x; simp [physical, F]
  have h : ContDiffAt ℝ (↑(2 : ℕ)) F 0 := (hs.of_le (by simp)).contDiffAt
  have h₁ := congrArg (fun A => A ![e, d]) (iteratedFDeriv_const_smul_apply (a := ε) h)
  simp only [smul_apply, smul_eq_mul, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h₁
  rw [hF, h₁, radial_hessian (space_radial hr ht) hs e d, diagonal_eq hg ht]

/-- Second equivalence in (1.5) as a bilinear identity for arbitrary e,d. -/
theorem space_law (hg : Controlled ε C g) (hr : RotationInvariant g)
    (ha : CurvatureLimit ε g) (e d : Vel) :
    Tendsto (fun t =>
      fderiv ℝ (fderiv ℝ (fun x => physical ε g t x 0)) 0 e d / √(log (M (1 - t))))
      (𝓝[<] 1) (𝓝 (4 * k₀ * c g * ε ^ 2 * ⟪e, d⟫)) := by
  have h := diagonal_limit hg ha (t := id) (x := fun _ => 0) tendsto_id
    (by simp [regionSize])
  have h' := (h.mul_const ⟪e, d⟫).const_mul ε
  rw [show ε * (4 * (k₀ * c g * ε) * ⟪e, d⟫) = 4 * k₀ * c g * ε ^ 2 * ⟪e, d⟫ by ring] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_preFocus] with t ht
  rw [hessian_eq hg hr ht]
  simp only [id_eq]
  ring

end Landau.Focusing
