module

public import BoltzmannBlowup.Collision.Geometry
public import BoltzmannBlowup.Data.Analytic
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Nikol'skii's compression

The unnumbered display after (1.1), `eq:boltzmann`, in §1.1 gives a
transported local Maxwellian. Its phase formula remains smooth at the
focus even though the Maxwellian centre and width involve division by
the time remaining. The chain rule gives the free transport identity
in the same gradient convention as (1.1).

Main declarations `compression`, `compression_local_maxwellian`,
`compression_smooth`, `compression_on_flight` and `compression_transport`.
-/

@[expose] public section
noncomputable section

open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup

/-- The compression solution M in §1.1, defined through time one. -/
def compression : Gas := fun t x v => Real.exp (-‖focusY t x v‖ ^ 2)

/-- The compression solution is strictly positive. -/
theorem compression_pos (t : ℝ) (x v : Vel) : 0 < compression t x v :=
  Real.exp_pos _

/-- For each fixed position this is a Maxwellian in velocity with centre
−x/(1−t) and inverse squared width (1−t)². -/
theorem compression_local_maxwellian {t : ℝ} (ht : t ≠ 1) (x v : Vel) :
    compression t x v =
      Real.exp (-((1 - t) ^ 2 * ‖v - (-(1 - t)⁻¹) • x‖ ^ 2)) := by
  have h : focusY t x v = (1 - t) • (v - (-(1 - t)⁻¹) • x) := by
    rw [neg_smul, sub_neg_eq_add, smul_add, smul_inv_smul₀ (sub_ne_zero.mpr ht.symm),
      add_comm, focusY]
  rw [compression, h, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Joint smoothness on all of spacetime, including the focusing time. -/
theorem compression_smooth :
    ContDiff ℝ ∞ (fun z : ℝ × Vel × Vel => compression z.1 z.2.1 z.2.2) := by
  have h : ContDiff ℝ ∞ (fun z : ℝ × Vel × Vel => focusY z.1 z.2.1 z.2.2) := by
    unfold focusY
    fun_prop
  exact (h.norm_sq ℝ).neg.exp

/-- The compression is constant on every free characteristic. -/
theorem compression_on_flight (t s : ℝ) (x v : Vel) :
    compression s (flight t s x v) v = compression t x v := by
  rw [compression, compression, focus_on_line]

/-- Value on the free line starting at y with velocity v. -/
theorem compression_on_line (t : ℝ) (y v : Vel) :
    compression t (y + t • v) v = compression 0 y v := by
  simpa only [flight, zero_sub, neg_smul, sub_neg_eq_add] using
    compression_on_flight 0 t y v

/-- Particles starting at −v and travelling with velocity v arrive at
the origin at time one. The transported value is one throughout the flight. -/
theorem compression_meeting (v : Vel) :
    flight 0 1 (-v) v = 0 ∧ ∀ t : ℝ, compression t (flight 0 t (-v) v) v = 1 := by
  refine ⟨by simp [flight], fun t => ?_⟩
  rw [compression_on_flight]
  simp [compression, focusY]

/-- The spatial maximum is one at every velocity. -/
theorem compression_spatial_max (t : ℝ) (v : Vel) :
    compression t (flight 1 t 0 v) v = 1 ∧
      IsGreatest (Set.range (fun x => compression t x v)) 1 := by
  have h : compression t (flight 1 t 0 v) v = 1 := by
    rw [compression_on_flight]
    simp [compression, focusY]
  refine ⟨h, ⟨flight 1 t 0 v, h⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

/-- At the focus the spatial Gaussian is independent of velocity. -/
theorem compression_at_one (x v : Vel) : compression 1 x v = Real.exp (-‖x‖ ^ 2) := by
  simp only [compression, focusY, sub_self, zero_smul, add_zero]

/-- The transport part of (1.1) vanishes identically, even at time one. -/
theorem compression_transport (t : ℝ) (x v : Vel) :
    deriv (fun s => compression s x v) t +
      ⟪v, gradient (fun y => compression t y v) x⟫ = 0 := by
  let F := fun y => compression t y v
  have hy : ContDiff ℝ ∞ (fun y : Vel => y + (1 - t) • v) := contDiff_id.add contDiff_const
  have hF : Differentiable ℝ F := (hy.norm_sq ℝ).neg.exp.differentiable (by simp)
  have hd : HasDerivAt (fun s => flight s t x v) (-v) t := by
    simpa only [flight, one_smul] using!
      (((hasDerivAt_id' t).sub_const t).smul_const v).const_sub x
  have h := (hF (flight t t x v)).hasFDerivAt.comp_hasDerivAt t hd
  have he : F ∘ (fun s => flight s t x v) = fun s => compression s x v :=
    funext fun s => compression_on_flight s t x v
  rw [he, show flight t t x v = x by simp [flight], map_neg] at h
  rw [real_inner_comm, inner_gradient_left, h.deriv, neg_add_cancel]

end BoltzmannBlowup
