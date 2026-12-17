module

public import Boltzmann.Construction.PhaseExpansion
public import Boltzmann.Geometry.Basic
public import Mathlib.Tactic.Module

/-!
# Resolving pure velocity directions in the transport fields

Section 4, after `eq:fields`. A pure velocity direction has a linear
representation in the commuting fields with coefficient sum O(1/L).
Combining boosts with rotations and the dilation gives the denominator
1 + |v|², so the coordinate formula has no singularity at v = 0.

Equation (4.2) (`eq:fields`). See `exists_velocity_representation` and
`exists_velocity_representation_near`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Geometry Set

variable {t : ℝ} {x v : Vel}

/-- Each coordinate in Euclidean space is bounded by the norm. -/
theorem abs_coord_le_norm (u : Vel) (i : Fin 3) : |u i| ≤ ‖u‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le _ _

private def Representation (t : ℝ) (x v : Vel) (u : Vel × Vel) (A : ℝ) : Prop :=
  ∃ c : TransportField → ℝ, (∑ Z, c Z • Z.dir t (x, v)) = u ∧ ∑ Z, |c Z| ≤ A

namespace Representation

variable {u z : Vel × Vel} {A B : ℝ}

private theorem unit (t : ℝ) (x v : Vel) (Z : TransportField) :
    Representation t x v (Z.dir t (x, v)) 1 := by
  refine ⟨Pi.single Z 1, ?_, ?_⟩ <;> simp [Pi.single_apply, ite_smul, apply_ite abs]

private theorem mono (h : Representation t x v u A) (hAB : A ≤ B) :
    Representation t x v u B := by
  obtain ⟨c, hc, h'⟩ := h
  exact ⟨c, hc, h'.trans hAB⟩

private theorem add (h : Representation t x v u A) (h' : Representation t x v z B) :
    Representation t x v (u + z) (A + B) := by
  obtain ⟨c, hc, h₁⟩ := h
  obtain ⟨d, hd, h₂⟩ := h'
  refine ⟨fun Z => c Z + d Z, ?_, ?_⟩
  · simp only [add_smul, Finset.sum_add_distrib, hc, hd]
  · refine (Finset.sum_le_sum fun _ _ => abs_add_le _ _).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add h₁ h₂

private theorem sub (h : Representation t x v u A) (h' : Representation t x v z B) :
    Representation t x v (u - z) (A + B) := by
  obtain ⟨c, hc, h₁⟩ := h
  obtain ⟨d, hd, h₂⟩ := h'
  refine ⟨fun Z => c Z - d Z, ?_, ?_⟩
  · simp only [sub_smul, Finset.sum_sub_distrib, hc, hd]
  · refine (Finset.sum_le_sum fun _ _ => abs_sub _ _).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add h₁ h₂

private theorem smul (h : Representation t x v u A) (a : ℝ) :
    Representation t x v (a • u) (|a| * A) := by
  obtain ⟨c, hc, h'⟩ := h
  refine ⟨fun Z => a * c Z, ?_, ?_⟩
  · simp only [mul_smul, ← Finset.smul_sum, hc]
  · simp only [abs_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h' (abs_nonneg _)

private theorem sum {f : Fin 3 → Vel × Vel} (h : ∀ i, Representation t x v (f i) A) :
    Representation t x v (∑ i, f i) (3 * A) := by
  choose c hc h' using h
  refine ⟨fun Z => ∑ i, c i Z, ?_, ?_⟩
  · simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [hc]
  · refine (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_comm]
    simpa using Finset.sum_le_card_nsmul Finset.univ
      (fun i => ∑ Z, |c i Z|) A (fun i _ => h' i)

private theorem weighted_sum {f : Fin 3 → Vel × Vel} (b : Vel) (hA : 0 ≤ A)
    (h : ∀ i, Representation t x v (f i) A) :
    Representation t x v (∑ i, b i • f i) (3 * (‖b‖ * A)) :=
  sum fun i => ((h i).smul _).mono (mul_le_mul_of_nonneg_right (abs_coord_le_norm _ _) hA)

private theorem spatial (t : ℝ) (x v b : Vel) :
    Representation t x v (b, 0) (3 * ‖b‖) := by
  have h := weighted_sum b zero_le_one (fun i => unit t x v (.space i))
  have he : (∑ i, b i • (TransportField.space i).dir t (x, v)) = (b, 0) := by
    apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum, TransportField.dir, sum_coord]
  rwa [he, mul_one] at h

private theorem basic (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) (i : Fin 3) :
    Representation t x v (0, coord i) 3 := by
  have h := (unit t x v (.boost i)).sub ((unit t x v (.space i)).smul t)
  have he : (TransportField.boost i).dir t (x, v) -
      t • (TransportField.space i).dir t (x, v) = (0, coord i) := by
    apply Prod.ext <;> simp [TransportField.dir]
  rw [he] at h
  exact h.mono (by rw [abs_of_nonneg ht.1]; linarith [ht.2])

private theorem radial (t : ℝ) (x v : Vel) :
    Representation t x v (0, v) (4 * bracket x) := by
  have h := (unit t x v .scale).sub (spatial t x v x)
  have he : TransportField.scale.dir t (x, v) - (x, (0 : Vel)) = (0, v) := by
    apply Prod.ext <;> simp [TransportField.dir]
  rw [he] at h
  exact h.mono (by linarith [one_le_bracket x, norm_le_bracket x])

private theorem rotation (t : ℝ) (x v : Vel) (i j : Fin 3) :
    Representation t x v (0, rotationDir i j v) (3 * bracket x) := by
  have h := (unit t x v (.rotate i j)).sub
    (((unit t x v (.space j)).smul (x i)).sub ((unit t x v (.space i)).smul (x j)))
  have he : (TransportField.rotate i j).dir t (x, v) -
      (x i • (TransportField.space j).dir t (x, v) -
        x j • (TransportField.space i).dir t (x, v)) = (0, rotationDir i j v) := by
    apply Prod.ext <;> simp [TransportField.dir, rotationDir]
  rw [he] at h
  exact h.mono (by
    linarith only [abs_coord_le_norm x i, abs_coord_le_norm x j,
      one_le_bracket x, norm_le_bracket x])

private theorem rotation_sum (v : Vel) (i : Fin 3) :
    ∑ j, v j • rotationDir j i v = ‖v‖ ^ 2 • coord i - v i • v := by
  have he (j : Fin 3) :
      v j • rotationDir j i v = v j ^ 2 • coord i - v i • (v j • coord j) := by
    unfold rotationDir
    module
  simp only [he, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.smul_sum, sum_coord,
    EuclideanSpace.real_norm_sq_eq]

private theorem scaled (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) (i : Fin 3) :
    Representation t x v (bracket v ^ 2 • ((0 : Vel), coord i)) (16 * bracket v * bracket x) := by
  have hx := bracket_pos x
  have h := ((basic ht x v i).add ((radial t x v).smul (v i))).add
    (weighted_sum v (by positivity : 0 ≤ 3 * bracket x) (fun j => rotation t x v j i))
  have he : ((0 : Vel), coord i) + v i • ((0 : Vel), v) +
      ∑ j, v j • ((0 : Vel), rotationDir j i v) = bracket v ^ 2 • ((0 : Vel), coord i) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, rotation_sum, bracket_sq, add_smul]
  rw [he] at h
  have hv := (abs_coord_le_norm v i).trans (norm_le_bracket v)
  exact h.mono (by nlinarith only [mul_le_mul_of_nonneg_right hv hx.le,
    mul_le_mul_of_nonneg_right (norm_le_bracket v) hx.le,
    one_le_mul_of_one_le_of_one_le (one_le_bracket v) (one_le_bracket x)])

private theorem coordinate (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) (i : Fin 3) :
    Representation t x v (0, coord i) (16 / L x v) := by
  rcases le_total (bracket v / bracket x) 1 with h | h
  · exact (basic ht x v i).mono (by rw [L, max_eq_left h]; norm_num)
  have hx := bracket_pos x
  have hv := bracket_pos v
  have hc := (scaled ht x v i).smul ((bracket v ^ 2)⁻¹)
  rw [inv_smul_smul₀ (by positivity), abs_of_pos (by positivity)] at hc
  exact hc.mono (by rw [L, max_eq_right h]; apply le_of_eq; field_simp)

end Representation

/-- Resolution of a velocity direction in the commuting transport frame.
The sum of absolute coefficients has the scale needed in `eq:cross`. -/
theorem exists_velocity_representation (ht : t ∈ Icc (0 : ℝ) 2) (x v b : Vel) :
    ∃ c : TransportField → ℝ, (∑ Z, c Z • Z.dir t (x, v)) = (0, b) ∧
      (∑ Z, |c Z|) ≤ 48 * ‖b‖ / L x v := by
  have hL := L_pos x v
  have h := Representation.weighted_sum b (by positivity : 0 ≤ 16 / L x v)
    (Representation.coordinate ht x v)
  have he : (∑ i, b i • ((0 : Vel), coord i)) = (0, b) := by
    apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum, sum_coord]
  rw [he] at h
  exact h.mono (by apply le_of_eq; ring)

/-- The same representation works near the centre of the small-jump
ball with a constant uniform over that ball. -/
theorem exists_velocity_representation_near (ht : t ∈ Icc (0 : ℝ) 2) (x v b : Vel)
    {w : Vel} (hw : ‖w - v‖ ≤ L x v / 16) :
    ∃ c : TransportField → ℝ, (∑ Z, c Z • Z.dir t (x, w)) = (0, b) ∧
      (∑ Z, |c Z|) ≤ 96 * ‖b‖ / L x v := by
  obtain ⟨c, hc, h'⟩ := exists_velocity_representation ht x w b
  refine ⟨c, hc, h'.trans ?_⟩
  have h₁ := (small_jump (show |1 - t| ≤ 1 by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]) hw).1
  rw [add_sub_cancel] at h₁
  have hL : L x v ≤ 2 * L x w := by
    apply max_le
    · linarith [one_le_L x w]
    · have hz := div_le_div_of_nonneg_right (show bracket v ≤ 2 * bracket w by
        linarith [bracket_pos v]) (bracket_pos x).le
      rw [mul_div_assoc] at hz
      exact hz.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  rw [div_le_div_iff₀ (L_pos _ _) (L_pos _ _)]
  linarith only [mul_le_mul_of_nonneg_right hL (norm_nonneg b)]

end Boltzmann
