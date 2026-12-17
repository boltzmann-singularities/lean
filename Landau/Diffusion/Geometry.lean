module

public import Landau.Operators
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Geometry of the Coulomb matrix

The pointwise identities for the kernel of (1.1) (`eq:Landau`) include
its trace, null direction, evenness and homogeneity. The quadratic form
`form_K` gives `K_posSemidef`. We use the discriminant of a polynomial
to prove `form_sq_le` even for singular matrices, as required by the
commutator estimate (`eq:CS`) of §2.2.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped RealInnerProductSpace

namespace Landau

/-- Coordinates of a basis vector. -/
@[simp] theorem basisVec_apply (i j : Fin 3) : basisVec i j = if j = i then 1 else 0 := by
  simp [basisVec, EuclideanSpace.single, PiLp.single_apply]

/-- Each coordinate vector has unit length. -/
@[simp] theorem norm_basisVec (i : Fin 3) : ‖basisVec i‖ = 1 := by
  simp [basisVec, EuclideanSpace.single, PiLp.norm_single]

/-- The real inner product as a sum in the chosen coordinates. -/
theorem inner_eq_sum (x y : Vel) : ⟪x, y⟫ = ∑ i, x i * y i := by
  simp only [PiLp.inner_apply, Real.inner_apply]

/-- Matrix pairing in terms of Mathlib's dot product. -/
theorem form_eq_dotProduct (A : Mat) (x y : Vel) :
    form A x y = star x.ofLp ⬝ᵥ A *ᵥ y.ofLp := by
  simp only [form, dotProduct, mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Matrix pairing is symmetric for a real Hermitian matrix. -/
theorem form_comm {A : Mat} (hA : A.IsHermitian) (x y : Vel) :
    form A x y = form A y x := by
  rw [form, form, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : A j i = A i j := by simpa using hA.apply i j
  rw [h]
  ring

/-- Positive semidefiniteness gives a nonnegative quadratic form. -/
theorem form_nonneg {A : Mat} (hA : A.PosSemidef) (x : Vel) : 0 ≤ form A x x := by
  rw [form_eq_dotProduct]
  exact hA.dotProduct_mulVec_nonneg _

/-- Conversely, it suffices to test on Euclidean three-vectors. -/
theorem posSemidef_of_form {A : Mat} (hA : A.IsHermitian)
    (h : ∀ x : Vel, 0 ≤ form A x x) : A.PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg hA fun x => ?_
  simpa only [form_eq_dotProduct, WithLp.ofLp_toLp] using h (WithLp.toLp 2 x)

/-- Strict version of the quadratic form test. -/
theorem posDef_of_form {A : Mat} (hA : A.IsHermitian)
    (h : ∀ x : Vel, x ≠ 0 → 0 < form A x x) : A.PosDef := by
  refine .of_dotProduct_mulVec_pos hA fun x hx => ?_
  have hn : (WithLp.toLp 2 x : Vel) ≠ 0 := fun he => hx (congrArg WithLp.ofLp he)
  simpa only [form_eq_dotProduct, WithLp.ofLp_toLp] using h _ hn

/-- Linearity in the matrix variable. -/
theorem form_smul (A : Mat) (c : ℝ) (x y : Vel) :
    form (c • A) x y = c * form A x y := by
  simp only [form, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Linearity in the left vector. -/
theorem form_smul_left (A : Mat) (c : ℝ) (x y : Vel) :
    form A (c • x) y = c * form A x y := by
  simp only [form, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Linearity in the right vector. -/
theorem form_smul_right (A : Mat) (c : ℝ) (x y : Vel) :
    form A x (c • y) = c * form A x y := by
  simp only [form, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Additivity in the left vector. -/
theorem form_add_left (A : Mat) (x y z : Vel) :
    form A (x + y) z = form A x z + form A y z := by
  simp only [form, PiLp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- Additivity in the right vector. -/
theorem form_add_right (A : Mat) (x y z : Vel) :
    form A x (y + z) = form A x y + form A x z := by
  simp only [form, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

/-- Selecting one column recovers the sum occurring in (2.6). -/
theorem form_basisVec (A : Mat) (x : Vel) (j : Fin 3) :
    form A x (basisVec j) = ∑ i, A i j * x i := by
  simp [form, mul_ite]

/-- Matrix entries are pairings of two basis vectors. -/
@[simp] theorem form_basisVec_basisVec (A : Mat) (i j : Fin 3) :
    form A (basisVec i) (basisVec j) = A i j := by
  simp [form_basisVec, mul_ite]

/-- Cauchy–Schwarz for semidefinite forms, with no ellipticity assumption. -/
theorem form_sq_le {A : Mat} (hA : A.PosSemidef) (x y : Vel) :
    form A x y ^ 2 ≤ form A x x * form A y y := by
  have h : ∀ t : ℝ, 0 ≤ form A x x * (t * t) + (2 * form A x y) * t + form A y y := by
    intro t
    have ht := form_nonneg hA (t • x + y)
    rw [form_add_left, form_add_right, form_add_right, form_smul_left, form_smul_left,
      form_smul_right, form_smul_right, form_comm hA.1 y x] at ht
    linarith only [ht]
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

/-- The square-root form of Cauchy–Schwarz. -/
theorem abs_form_le {A : Mat} (hA : A.PosSemidef) (x y : Vel) :
    |form A x y| ≤ Real.sqrt (form A x x) * Real.sqrt (form A y y) := by
  rw [← Real.sqrt_mul (form_nonneg hA x), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (form_sq_le hA x y)

/-- The kernel vanishes at zero by the convention for reciprocal in ℝ. -/
@[simp] theorem K_zero : K 0 = 0 := by
  ext i j
  simp [K]

/-- The kernel is even in the relative velocity. -/
@[simp] theorem K_neg (u : Vel) : K (-u) = K u := by
  ext i j
  simp [K]

/-- The kernel is homogeneous of degree minus one on positive rays. -/
theorem K_smul {c : ℝ} (hc : 0 < c) (u : Vel) : K (c • u) = c⁻¹ • K u := by
  ext i j
  simp only [K, of_apply, norm_smul, Real.norm_of_nonneg hc.le, PiLp.smul_apply,
    Matrix.smul_apply, smul_eq_mul, mul_pow, mul_inv, mul_assoc]
  have he : c * u i * (c * u j) / (c ^ 2 * ‖u‖ ^ 2) = u i * u j / ‖u‖ ^ 2 := by
    rw [show c * u i * (c * u j) = c ^ 2 * (u i * u j) by ring]
    exact mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne')
  simp only [mul_assoc] at he
  rw [he]

/-- The projectors in the Coulomb kernel are symmetric. -/
theorem K_isHermitian (u : Vel) : (K u).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  simp only [K, of_apply, star_trivial, eq_comm (a := j) (b := i), mul_comm (u j) (u i)]

/-- Bilinear form of the orthogonal projection onto the plane transverse to u,
including the Coulomb prefactor. -/
theorem form_K (u x y : Vel) :
    form (K u) x y = ‖u‖⁻¹ * (⟪x, y⟫ - ⟪u, x⟫ * ⟪u, y⟫ / ‖u‖ ^ 2) := by
  rw [inner_eq_sum, inner_eq_sum, inner_eq_sum, Finset.sum_mul, Finset.sum_div,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show x i * y i = ∑ j, (if i = j then (1 : ℝ) else 0) * x i * y j by
        simp [ite_mul], Finset.mul_sum, Finset.sum_div,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [K, of_apply, div_eq_mul_inv]
  ring

/-- The Coulomb quadratic form is nonnegative. -/
theorem form_K_nonneg (u x : Vel) : 0 ≤ form (K u) x x := by
  by_cases hu : u = 0
  · simp [hu, form]
  rw [form_K, real_inner_self_eq_norm_sq, ← sq]
  apply mul_nonneg (by positivity)
  rw [sub_nonneg, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hu) 2)]
  simpa only [sq_abs, mul_pow, mul_comm (‖u‖ ^ 2)] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u x) 2

/-- Positive semidefiniteness of the Coulomb kernel, including at zero. -/
theorem K_posSemidef (u : Vel) : (K u).PosSemidef :=
  posSemidef_of_form (K_isHermitian u) (form_K_nonneg u)

/-- Upper bound for the quadratic form by the scalar Coulomb potential. -/
theorem form_K_le (u x : Vel) : form (K u) x x ≤ ‖u‖⁻¹ * ‖x‖ ^ 2 := by
  rw [form_K, real_inner_self_eq_norm_sq, ← sq]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

/-- The radial vector is in the null space of the projection. -/
theorem form_K_radial (u x : Vel) : form (K u) u x = 0 := by
  by_cases hu : u = 0
  · simp [hu, form]
  rw [form_K, real_inner_self_eq_norm_sq, mul_comm (‖u‖ ^ 2),
    mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)), sub_self, mul_zero]

/-- The two transverse directions give the factor two in the trace. -/
theorem trace_K (u : Vel) : (K u).trace = 2 * ‖u‖⁻¹ := by
  by_cases hu : u = 0
  · simp [hu]
  have he := (inner_eq_sum u u).symm.trans (real_inner_self_eq_norm_sq u)
  simp only [Matrix.trace, diag_apply, K, of_apply, ite_true, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_div, he, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))]
  ring

/-- Every entry is bounded by the scalar Coulomb kernel. -/
theorem abs_K_le_inv (u : Vel) (i j : Fin 3) : |K u i j| ≤ ‖u‖⁻¹ := by
  have hx (l : Fin 3) : form (K u) (basisVec l) (basisVec l) ≤ ‖u‖⁻¹ := by
    simpa only [norm_basisVec, one_pow, mul_one] using form_K_le u (basisVec l)
  rw [← form_basisVec_basisVec (K u) i j]
  refine (abs_form_le (K_posSemidef u) _ _).trans ?_
  have hh := mul_le_mul (Real.sqrt_le_sqrt (hx i)) (Real.sqrt_le_sqrt (hx j))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rwa [Real.mul_self_sqrt (by positivity)] at hh

/-- A convenient common majorant for entries and the trace. -/
theorem abs_K_le (u : Vel) (i j : Fin 3) : |K u i j| ≤ 2 * ‖u‖⁻¹ :=
  (abs_K_le_inv u i j).trans (le_mul_of_one_le_left (by positivity) (by norm_num))

end Landau
