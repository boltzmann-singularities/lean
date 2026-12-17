module

public import Landau.Singularity.Curvature
public import Landau.Singularity.Fine

/-!
# Spatial interpolation on the zero velocity slice

Section 4.5. The one-dimensional estimate used below follows from
the mean value theorem applied to a function and its derivative.
It interpolates a word of order k+1 between spatial orders k and
k+2, uniformly in the spatial point. Iterating yields the exponents
needed for the two additional derivatives on Y²g.
-/

@[expose] public section
noncomputable section

open Real Set
open scoped ContDiff

namespace Landau.Singularity

open Bernstein

/-- Finite difference estimate along a line. The radius h can be chosen
to balance the function and second derivative bounds. -/
theorem line_interpolation {u v w : ℝ → ℝ} (hv : ∀ r, HasDerivAt u (v r) r)
    (hw : ∀ r, HasDerivAt v (w r) r) {A B : ℝ} (hu : ∀ r, |u r| ≤ A)
    (hw' : ∀ r, |w r| ≤ B) {h : ℝ} (hh : 0 < h) :
    |v 0| ≤ 2 * A / h + B * h := by
  have hc : ContinuousOn u (Icc 0 h) := fun r _ => (hv r).continuousAt.continuousWithinAt
  obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope u v hh hc (fun r _ => hv r)
  have h₁ : |v r| ≤ 2 * A / h := by
    rw [he, sub_zero, abs_div, abs_of_pos hh]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
      ((add_le_add (hu h) (hu 0)).trans_eq (two_mul A).symm)) hh.le
  have h₂ := compare_increment hr.1.le (f := v) (f' := w)
    (F := fun t => B * t) (F' := fun _ => B)
    (fun a _ => (hw a).hasDerivWithinAt) (fun a _ => by
      simpa only [mul_one] using ((hasDerivAt_id' a).const_mul B).hasDerivWithinAt)
    (fun a _ => hw' a)
  rw [mul_zero, sub_zero] at h₂
  have h₃ := (abs_le.mp h₂)
  have h₄ := mul_le_mul_of_nonneg_left hr.2.le ((abs_nonneg _).trans (hw' r))
  rw [abs_le] at h₁ ⊢
  constructor <;> linarith

/-- By commutation, any word containing a spatial derivative may be
written with one of its spatial directions first. -/
theorem extract_spatial {n : ℕ} (I : Word (n + 1)) (hI : 1 ≤ wCount I) :
    ∃ i : Fin 3, ∃ J : Word n, 1 + wCount J = wCount I ∧
      ∀ F : Phase → ℝ, ContDiff ℝ ∞ F → mixed I 1 F = mixed (prepend (true, i) J) 1 F := by
  induction n with
  | zero =>
    obtain ⟨⟨b, i⟩, J, rfl⟩ := exists_prepend I
    cases b
    · simp [cost] at hI
    · exact ⟨i, J, by simp [cost], fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨⟨b, i⟩, J, rfl⟩ := exists_prepend I
    cases b
    · have hJ : 1 ≤ wCount J := by simpa [cost] using hI
      obtain ⟨j, K, hk, he⟩ := ih J hJ
      refine ⟨j, prepend (false, i) K, by simpa [cost] using hk, fun F hF => ?_⟩
      rw [mixed_cons _ _ _ hF, he F hF, mixed_cons _ _ _ hF, mixed_cons (true, j) _ _ hF,
        mixed_cons (false, i) _ _ hF, directional_comm _ _ (mixed_smooth K 1 hF)]
    · exact ⟨i, J, by simp [cost], fun _ _ => rfl⟩

/-- Growth scale for the intermediate estimates, with exponent a. -/
def interpolationRate (s a : ℝ) : ℝ := Lambda s ^ 4 * s ^ (-a)

/-- Spatial order k is controlled at exponent a. The constants can depend
on the whole word, allowing arbitrarily many Z derivatives. -/
def SpatialEstimate (g : ℝ → Phase → ℝ) (k : ℕ) (a : ℝ) : Prop :=
  ∀ ⦃n : ℕ⦄ (I : Word n), wCount I = k →
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ico (0 : ℝ) 1, ∀ y : Vel,
      |mixed I 1 (g t) (y, 0)| ≤ A * interpolationRate (1 - t) a

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} {k : ℕ} {a b : ℝ}

/-- Increasing the exponent weakens an estimate in the pre-focusing region. -/
theorem SpatialEstimate.mono (h : SpatialEstimate g k a) (hab : a ≤ b) :
    SpatialEstimate g k b := by
  intro n I hI
  obtain ⟨A, hA, ha⟩ := h I hI
  refine ⟨A, hA, fun t ht y => (ha _ ht y).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge (sub_pos.mpr ht.2) (sub_le_self _ ht.1)
      (neg_le_neg hab)) (by positivity)) hA

/-- Exact balancing of the two powers of remaining time. -/
theorem interpolation_balance {s : ℝ} (hs : 0 < s) (A B a b : ℝ) :
    2 * (A * interpolationRate s a) / s ^ ((b - a) / 2) +
      B * interpolationRate s b * s ^ ((b - a) / 2) =
    (2 * A + B) * interpolationRate s ((a + b) / 2) := by
  have h₁ : s ^ (-a) / s ^ ((b - a) / 2) = s ^ (-((a + b) / 2)) := by
    rw [← rpow_sub hs]
    congr 1
    ring
  have h₂ : s ^ (-b) * s ^ ((b - a) / 2) = s ^ (-((a + b) / 2)) := by
    rw [← rpow_add hs]
    congr 1
    ring
  unfold interpolationRate
  calc
    _ = 2 * A * Lambda s ^ 4 * (s ^ (-a) / s ^ ((b - a) / 2)) +
        B * Lambda s ^ 4 * (s ^ (-b) * s ^ ((b - a) / 2)) := by ring
    _ = _ := by rw [h₁, h₂]; ring

/-- Differentiating a mixed word along a single spatial coordinate line. -/
theorem spatial_line_deriv {n : ℕ} (I : Word n) (i : Fin 3) {F : Phase → ℝ}
    (hf : ContDiff ℝ ∞ F) (y : Vel) (r : ℝ) :
    HasDerivAt (fun a : ℝ => mixed I 1 F (y + a • basisVec i, 0))
      (mixed (prepend (true, i) I) 1 F (y + r • basisVec i, 0)) r := by
  have h := line_hasDerivAt ((mixed_smooth I 1 hf).differentiable (by simp)) (y, 0)
    (dir 1 (true, i)) r
  rw [mixed_cons _ _ _ hf]
  simpa [directional, dir] using h

/-- Interpolation between the two adjacent spatial orders. -/
theorem SpatialEstimate.interpolate (h : SpatialEstimate g k a)
    (h' : SpatialEstimate g (k + 2) b) (hg : Controlled ε C g) :
    SpatialEstimate g (k + 1) ((a + b) / 2) := by
  intro n I hI
  cases n with
  | zero => simp at hI
  | succ n =>
    obtain ⟨i, J, hj, he⟩ := extract_spatial I (by omega)
    obtain ⟨A, hA, ha⟩ := h J (by omega)
    obtain ⟨B, hB, hb⟩ := h' (prepend (true, i) (prepend (true, i) J))
      (by simp only [wCount_prepend, cost, ↓reduceIte]; omega)
    refine ⟨2 * A + B, by positivity, fun t ht y => ?_⟩
    have hf := hg.smooth t ht
    have hs := sub_pos.mpr ht.2
    have h₁ := line_interpolation (spatial_line_deriv J i hf y)
      (spatial_line_deriv (prepend (true, i) J) i hf y)
      (fun r => ha t ht (y + r • basisVec i)) (fun r => hb t ht (y + r • basisVec i))
      (rpow_pos_of_pos hs ((b - a) / 2))
    rw [zero_smul, add_zero, interpolation_balance hs] at h₁
    rw [he _ hf]
    exact h₁

end Landau.Singularity
