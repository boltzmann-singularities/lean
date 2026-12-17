module

public import Landau.Conservation.Regular

/-!
# Divergences of the regularised kernel

Section 4.1, weak form of (1.1) (`eq:Landau`). The first divergence
is `drift`, because the derivative of the radial denominator is killed
by the numerator matrix. The second divergence is exactly `-source`.
These equalities are pointwise, including at coincident velocities
for every δ > 0.
-/

@[expose] public section
noncomputable section

namespace Landau.Conservation

/-- The derivative in coordinate i of entry (i,j), without the sum over i. -/
def dReg (δ : ℝ) (i j : Fin 3) (u : Vel) : ℝ :=
  ((if i = j then u i else 0) - u j) / radius δ u ^ 3 -
    (3 * u i / radius δ u ^ 2) * reg δ i j u

/-- The derivative in coordinate i of drift component i. -/
def dDrift (δ : ℝ) (i : Fin 3) (u : Vel) : ℝ :=
  -2 / radius δ u ^ 3 - (3 * u i / radius δ u ^ 2) * drift δ i u

/-- Derivative of the regularised radius. -/
theorem hasPartial_radius {δ : ℝ} (hδ : 0 < δ) (i : Fin 3) (u : Vel) :
    HasPartial i u (radius δ) (u i / radius δ u) := by
  refine (((HasPartial.const i u (δ ^ 2)).add (hasPartial_norm_sq i u)).sqrt
    (by positivity)).congr ?_
  rw [zero_add, radius, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Derivative formula common to the kernel entries and drift. -/
theorem HasPartial.div_radius_cube {δ : ℝ} (hδ : 0 < δ) {i : Fin 3} {u : Vel}
    {f : Vel → ℝ} {a : ℝ} (h : HasPartial i u f a) :
    HasPartial i u (fun v => f v / radius δ v ^ 3)
      (a / radius δ u ^ 3 - (3 * u i / radius δ u ^ 2) * (f u / radius δ u ^ 3)) := by
  have hr := radius_pos hδ u
  refine (h.div ((hasPartial_radius hδ i u).pow 3) (pow_ne_zero 3 hr.ne')).congr ?_
  norm_num
  field_simp

/-- The indicated coordinate derivative of the matrix. -/
theorem hasPartial_reg {δ : ℝ} (hδ : 0 < δ) (i j : Fin 3) (u : Vel) :
    HasPartial i u (reg δ i j) (dReg δ i j u) := by
  have hn := ((hasPartial_norm_sq i u).mul_const (if i = j then (1 : ℝ) else 0)).sub
    ((hasPartial_coord i i u).mul (hasPartial_coord i j u))
  have he := hn.congr (b := (if i = j then u i else 0) - u j) (by
    by_cases hij : i = j
    · subst j; simp; ring
    · simp [hij, Ne.symm hij])
  exact he.div_radius_cube hδ

/-- The indicated coordinate derivative of the drift. -/
theorem hasPartial_drift {δ : ℝ} (hδ : 0 < δ) (i : Fin 3) (u : Vel) :
    HasPartial i u (drift δ i) (dDrift δ i u) := by
  have he := ((hasPartial_coord i i u).const_mul (-2)).congr (b := -2) (by simp)
  exact he.div_radius_cube hδ

/-- First divergence of the kernel. The denominator contributes zero by
the radial identity. -/
theorem sum_dReg (δ : ℝ) (j : Fin 3) (u : Vel) : ∑ i, dReg δ i j u = drift δ j u := by
  have he : ∑ i, (3 * u i / radius δ u ^ 2) * reg δ i j u = 0 := by
    calc
      _ = (3 / radius δ u ^ 2) * ∑ i, reg δ i j u * u i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [reg_radial, mul_zero]
  simp only [dReg, Finset.sum_sub_distrib, he, sub_zero, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp [drift]
  ring

/-- The negative double divergence is a positive approximate point mass. -/
theorem sum_dDrift {δ : ℝ} (hδ : 0 < δ) (u : Vel) :
    ∑ i, dDrift δ i u = -source δ u := by
  have hr := radius_pos hδ u
  have he : ∑ i, (3 * u i / radius δ u ^ 2) * drift δ i u =
      (-6 / radius δ u ^ 5) * ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by unfold drift; ring
  simp only [dDrift, Finset.sum_sub_distrib, he, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, source]
  norm_num
  field_simp
  nlinarith only [radius_sq δ u]

end Landau.Conservation
