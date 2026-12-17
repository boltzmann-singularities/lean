module

public import Landau.Conservation.Time
public import Landau.Data.PhaseRegularity
public import Landau.Construction.Classical
public import Landau.Joint.Smooth

/-!
# Uniform bounds for local moment differentiation

Section 4.1, local conservation laws for (1.1) (`eq:Landau`).
On a compact time slab before focusing and a bounded spatial set,
the exponential localisation absorbs thirteen powers of the velocity
bracket. The density, its spatial derivative and its collision operator
then have a single integrable velocity majorant even after multiplying
by the weights for the local laws.
-/

@[expose] public section
noncomputable section

open Set Real MeasureTheory
open scoped ContDiff

namespace Landau

namespace Conservation

/-- Spatial Fréchet differential, with velocity fixed. -/
def gradX (f : Gas) (t : ℝ) (x v : Vel) : Vel →L[ℝ] ℝ :=
  fderiv ℝ (fun z => f t z v) x

/-- The Eulerian time derivative supplied by the kinetic equation. -/
def timeSlope (f : Gas) (t : ℝ) (x v : Vel) : ℝ :=
  collision (f t x) v - gradX f t x v v

/-- Pointwise bounds at the weights needed for the local laws. -/
structure LocalControl (f : Gas) (t : ℝ) (x v : Vel) (B : ℝ) : Prop where
  /-- The density controls the flux of the energy moment. -/
  value : bracket v ^ 3 * |f t x v| ≤ B
  /-- One extra velocity power is available for the transport term. -/
  gradient : bracket v ^ 3 * ‖gradX f t x v‖ ≤ B
  /-- Quadratic moment control of the collision term. -/
  collision_le : bracket v ^ 2 * |collision (f t x) v| ≤ B

namespace LocalControl

variable {f : Gas} {t B : ℝ} {x v : Vel} (h : LocalControl f t x v B)

private theorem test_coord_le (p : Invariant) (v : Vel) (i : Fin 3) :
    |p.test v * v i| ≤ bracket v ^ 3 := by
  have hi : |v i| ≤ ‖v‖ := PiLp.norm_apply_le v i
  rw [abs_mul, pow_succ]
  exact mul_le_mul (p.abs_test_le v) (hi.trans (norm_le_bracket _)) (abs_nonneg _) (sq_nonneg _)

include h

/-- Bound for a local moment integrand. -/
theorem moment (p : Invariant) : ‖p.test v * f t x v‖ ≤ B := by
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_right
    ((p.abs_test_le v).trans (pow_le_pow_right₀ (one_le_bracket _) (by decide)))
    (abs_nonneg _)).trans h.value

/-- Bound for one component of the local flux. -/
theorem flux (p : Invariant) (i : Fin 3) : ‖p.test v * v i * f t x v‖ ≤ B := by
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_right (test_coord_le p v i) (abs_nonneg _)).trans h.value

/-- Bound for the full spatial differential of a local flux component. -/
theorem flux_deriv (p : Invariant) (i : Fin 3) :
    ‖(p.test v * v i) • gradX f t x v‖ ≤ B := by
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (test_coord_le p v i) (norm_nonneg _)).trans h.gradient

/-- Bound for the tested transport term. -/
theorem transport (p : Invariant) : ‖p.test v * gradX f t x v v‖ ≤ B := by
  have hd := (gradX f t x v).le_opNorm v
  rw [Real.norm_eq_abs] at hd
  rw [Real.norm_eq_abs, abs_mul]
  refine le_trans (mul_le_mul (p.abs_test_le v)
    (hd.trans (mul_le_mul_of_nonneg_left (norm_le_bracket v) (norm_nonneg _)))
    (abs_nonneg _) (sq_nonneg _)) ?_
  rw [← mul_assoc, mul_right_comm, ← pow_succ]
  exact h.gradient

/-- The same local bounds control the time derivative. -/
theorem slope (p : Invariant) : ‖p.test v * timeSlope f t x v‖ ≤ 2 * B := by
  rw [timeSlope, mul_sub, two_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (h.transport p))
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_right (p.abs_test_le v) (abs_nonneg _)).trans h.collision_le

end LocalControl

private theorem bracket_exp_bound {T R : ℝ} (hT : T < 1) (hR : 0 ≤ R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ x : Vel, ‖x‖ ≤ R → ∀ v : Vel,
      bracket v ^ 3 * exp (1 - bracket (x + (1 - t) • v)) ≤ A * Phi v := by
  let L := 1 + (1 + R) / (1 - T)
  have hδ := sub_pos.mpr hT
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨L ^ 13 * (exp 1 * (13 : ℕ).factorial), by positivity, fun t ht x hx v => ?_⟩
  let y := x + (1 - t) • v
  have hs := sub_pos.mpr (ht.2.trans_lt hT)
  have h : bracket v ≤ L * bracket y := by
    refine (bracket_le_shear hs x v).trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (bracket_pos _).le)
    exact (div_le_div_of_nonneg_right (add_le_add le_rfl hx) hs.le).trans
      (div_le_div_of_nonneg_left (by positivity) hδ (sub_le_sub_left ht.2 _))
  have hp : Phi v = 1 / bracket v ^ 10 := by rw [Phi, ← bracket_sq, ← pow_mul]
  rw [hp, ← mul_div_assoc, mul_one, le_div_iff₀ (pow_pos (bracket_pos _) _), mul_right_comm,
    ← pow_add]
  calc
    _ ≤ (L * bracket y) ^ 13 * exp (1 - bracket y) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (bracket_pos _).le h 13) (exp_pos _).le
    _ ≤ _ := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (bracket_pow_mul_exp_le 13 y) (by positivity)

private theorem PD_sq_le_exp (y v : Vel) :
    P y v * D (bracket v) ^ 2 ≤ exp (1 - bracket y) := by
  unfold P
  rw [mul_right_comm, mul_right_comm (B _)]
  exact mul_le_of_le_one_left (exp_pos _).le
    ((mul_le_of_le_one_right (mul_nonneg (B_pos (bracket_pos _)).le (sq_nonneg _))
      (Phi_le_one _)).trans (B_mul_D_sq_le_one (bracket_pos _)))

end Conservation

open Conservation

namespace Controlled

variable {ε T t : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
include hg

/-- Restricting the full phase differential to space variations. -/
theorem hasFDerivAt_space (ht : t ∈ Ico (0 : ℝ) 1) (x v : Vel) :
    HasFDerivAt (fun y => physical ε g t y v)
      ((fderiv ℝ (fun z : Phase => physical ε g t z.1 z.2) (x,v)).comp
        (ContinuousLinearMap.inl ℝ Vel Vel)) x := by
  have h : HasFDerivAt (fun z : Vel => (z,v)) (ContinuousLinearMap.inl ℝ Vel Vel) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const v x)
  exact (((hg.smooth_physical ht).differentiable (by simp) _).hasFDerivAt).comp x h

/-- The tested time derivative at fixed x and v, including the initial time. -/
theorem hasDerivWithinAt_space_fixed (ht : t ∈ Ico (0 : ℝ) 1) (x v : Vel) :
    HasDerivWithinAt (fun r => physical ε g r x v) (timeSlope (physical ε g) t x v)
      (Ico 0 1) t := by
  have hd := hg.physical_contDiffOn.differentiableOn (by simp) (t,x,v) ⟨ht,trivial⟩
  have hr := HasDerivAt.prodMk (hasDerivAt_id' t)
    (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_const t v))
  have h := hd.hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq t
    (hr.hasDerivWithinAt (s := Ico 0 1)) (fun _ h => ⟨h, trivial⟩) rfl
  rw [timeSlope, gradX, ← hg.landau.pointwise hg.physical_contDiffOn ht, add_sub_cancel_right]
  exact h.differentiableWithinAt.hasDerivWithinAt

/-- On compact time slabs and bounded spatial sets a single velocity
majorant applies simultaneously to the moment and all its derivatives. -/
theorem local_control (hT : T ∈ Ico (0 : ℝ) 1) {R : ℝ} (hR : 0 ≤ R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Vel, ‖x‖ ≤ R → ∀ v : Vel,
      LocalControl (physical ε g) t x v (A * Phi v) := by
  obtain ⟨A, hA, ha⟩ := hg.physical_derivative_bound hT 2
  obtain ⟨B, hB, hb⟩ := bracket_exp_bound hT.2 hR
  let D₀ := |ε * (C 0 * ε * Lambda (1 - T))|
  have hd : 0 ≤ D₀ := abs_nonneg _
  refine ⟨(A + D₀) * B, by positivity, fun t ht x hx v => ?_⟩
  let y := x + (1 - t) • v
  let E := exp (1 - bracket y)
  have he : 0 < E := exp_pos _
  have ht' : t ∈ Ico (0:ℝ) 1 := ⟨ht.1, ht.2.trans_lt hT.2⟩
  have h₀ : |physical ε g t x v| ≤ A * E := by
    have h := ha t ht 0 (by decide) (x,v)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (PD_sq_le_exp y v) hA)
  have h₁ : ‖gradX (physical ε g) t x v‖ ≤ A * E := by
    have h := ha t ht 1 (by decide) (x,v)
    rw [norm_iteratedFDeriv_one] at h
    rw [gradX, (hg.hasFDerivAt_space ht' x v).fderiv]
    have hi : ‖ContinuousLinearMap.inl ℝ Vel Vel‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro w
      simp [Prod.norm_def]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hi)).trans
      (h.trans (mul_le_mul_of_nonneg_left (PD_sq_le_exp y v) hA))
  have h₂ : |collision (physical ε g t x) v| ≤ D₀ * E := by
    rw [collision_physical (hg.smooth _ ht'), abs_mul, abs_of_pos hg.pos]
    have h := mul_le_mul_of_nonneg_left (hg.movingRhs_le hT.2 ht (y,v)) hg.pos.le
    rw [← mul_assoc] at h
    have hp := P_pos y v
    have hp' : P y v ≤ E := (le_mul_of_one_le_right hp.le
      (one_le_pow₀ (n := 2) (one_le_D (one_le_bracket v)))).trans (PD_sq_le_exp y v)
    exact h.trans (mul_le_mul (le_abs_self _) hp' hp.le hd)
  have hb' := hb t ht x hx v
  have hv := bracket_pos v
  have h' {K r : ℝ} (hk : K ≤ A + D₀) (hr : r ≤ K * E) :
      bracket v ^ 3 * r ≤ (A + D₀) * B * Phi v := by
    rw [mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_right hk he.le))
      (pow_nonneg hv.le _)) ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hb' (add_nonneg hA hd)
  refine ⟨h' (le_add_of_nonneg_right hd) h₀, h' (le_add_of_nonneg_right hd) h₁, ?_⟩
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_bracket _) (by decide))
    (abs_nonneg _)).trans (h' (le_add_of_nonneg_left hA) h₂)

end Controlled
end Landau
