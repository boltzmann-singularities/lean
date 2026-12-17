module

public import Landau.Bernstein.Drift

/-!
# The commutator with one derivative on the coefficient

When just one derivative lands on the matrix, estimating the other factor
in (3.4) pointwise would require one more derivative than we have. Instead,
split the inner Y derivative into Z and W. A Y derivative remains on a
normalised component or on its weight. The former enters the dissipation
through (2.6), while the latter is of lower order.
-/

@[expose] public section
noncomputable section

open scoped ContDiff
namespace Landau.Bernstein

variable {k r : ℕ} {s a C : ℝ} {g h χ : Phase → ℝ} {A : Phase → Mat}

/-- Contract a single column against the gradient. -/
def column (s : ℝ) (B : Mat) (j : Fin 3) (f : Phase → ℝ) (q : Phase) : ℝ :=
  ∑ i, B i j * yGrad s f q i

/-- The column contraction satisfies the product rule for scalar functions. -/
theorem column_mul (s : ℝ) (B : Mat) (j : Fin 3) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (q : Phase) :
    column s B j (fun p => g p * h p) q =
      g q * column s B j h q + h q * column s B j g q := by
  simp only [column, yGrad_mul _ _ (hg.differentiable (by simp) q)
    (hh.differentiable (by simp) q), Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Write the Hessian as two first-derivative terms for each column. -/
theorem diffuse_columns (I : Word r) (s : ℝ) (B : Mat) (hg : ContDiff ℝ ∞ g) (q : Phase) :
    diffuse s B (mixed I s g) q = ∑ j,
      (column s B j (mixed (prepend (false, j) I) s g) q +
       column s B j (mixed (prepend (true, j) I) s g) q) := by
  unfold diffuse column
  rw [Finset.sum_comm]
  simp only [hessian_mixed I s hg, mul_add, Finset.sum_add_distrib]

namespace Slice

variable (H : Slice k s C a g h χ A)
include H

/-- A first derivative of an entry has at most the factor λ raised to
the cost of the direction, in addition to the undifferentiated estimate. -/
theorem entry_one_le (hk : 1 ≤ k) (d : Direction) (q : Phase) (i j : Fin 3) :
    |matrixWord ![d] s A q i j| * lam s q.1 q.2 ^ 2 ≤
      C * lam s q.1 q.2 ^ cost d * Lambda s := by
  have he := H.coeff hk ![d] q i j
  rw [growth_low (by decide : 1 ≤ 2), mul_one, wCount_single] at he
  have hc := H.pos
  have hl := H.lam_pos q
  exact he.trans (mul_le_mul_of_nonneg_left (rate_le_lambda H.time _) (by positivity))

/-- When the last derivative lands on the additional weight,
its two possible powers of λ cancel against the coefficient. -/
theorem column_weight_le (hr : r + 1 ≤ k) (d b : Direction) (I : Word r)
    (q : Phase) (j : Fin 3) :
    |column s (matrixWord ![d] s A q) j (pWeight (wCount (prepend b I)) s) q| ≤
      3 * C ^ 2 * pWeight (cost d + wCount I) s q * Lambda s := by
  have hc := H.pos
  have hl := H.lam_pos q
  have he := (wCount_le (prepend b I)).trans hr
  rw [add_comm (cost d), pWeight_add,
    show 3 * C ^ 2 * (pWeight (wCount I) s q * lam s q.1 q.2 ^ cost d) * Lambda s =
      3 * (C * lam s q.1 q.2 ^ cost d * Lambda s * (C * pWeight (wCount I) s q)) by ring]
  refine abs_sum_three fun i => ?_
  have hw := (H.weights _ he q i j).1.trans
    (mul_le_mul_of_nonneg_left (pWeight_prepend_le b I H.time.1.le q) (by positivity))
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans ?_
  have hp := pWeight_pos (wCount I) H.time.1.le q
  convert mul_le_mul_of_nonneg_right (H.entry_one_le (by omega) d q i j)
    (mul_nonneg hc.le hp.le) using 1
  ring

/-- When the last derivative lands on the normalised component, use (2.6)
on the whole column and then the corresponding summand of the dissipation. -/
theorem column_component_le (hr : r + 1 ≤ k) (d b : Direction) (I : Word r)
    (q : Phase) (j : Fin 3) :
    |pWeight (wCount (prepend b I)) s q *
      column s (matrixWord ![d] s A q) j (component (prepend b I) s (g - initial)) q| ≤
      C ^ 2 * pWeight (cost d + wCount I) s q * localEnvelope k s a A g q := by
  let f := component (prepend b I) s (g - initial)
  let B := matrixWord ![d] s A q
  let G := dissipation k s (A q) (g - initial) q
  have hc := H.pos
  have hl := H.lam_pos q
  have hp := pWeight_pos (wCount I) H.time.1.le q
  have hm : |column s B j f q| * lam s q.1 q.2 ≤
      C * Real.sqrt G * Real.sqrt (Lambda s) * lam s q.1 q.2 ^ cost d := by
    refine (H.cs q d j (yGrad s f q)).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      (by positivity)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (form_component_le_dissipation hr (prepend b I) (H.psd q) s (g - initial) q)) hc.le
  rw [abs_mul, abs_of_pos (pWeight_pos _ H.time.1.le _)]
  calc
    _ ≤ pWeight (wCount I) s q * lam s q.1 q.2 * |column s B j f q| :=
      mul_le_mul_of_nonneg_right (pWeight_prepend_le b I H.time.1.le q) (abs_nonneg _)
    _ = pWeight (wCount I) s q * (|column s B j f q| * lam s q.1 q.2) := by ring
    _ ≤ pWeight (wCount I) s q *
        (C * Real.sqrt G * Real.sqrt (Lambda s) * lam s q.1 q.2 ^ cost d) :=
      mul_le_mul_of_nonneg_left hm hp.le
    _ = C * pWeight (cost d + wCount I) s q * (Real.sqrt (Lambda s) * Real.sqrt G) := by
      rw [add_comm (cost d), pWeight_add]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_self_pow₀ H.one (by decide : 2 ≠ 0))
      (pWeight_pos _ H.time.1.le q).le) (H.gradient_le q) (by positivity)
      (mul_nonneg (sq_nonneg _) (pWeight_pos _ H.time.1.le q).le)

/-- Both terms from differentiating the weighted component. -/
theorem column_mixed_le (hr : r + 1 ≤ k) (d b : Direction) (I : Word r)
    (q : Phase) (j : Fin 3) (hq : energy k s (g - initial) q ≤ a ^ 2) :
    |column s (matrixWord ![d] s A q) j (mixed (prepend b I) s (g - initial)) q| ≤
      4 * C ^ 2 * pWeight (cost d + wCount I) s q * localEnvelope k s a A g q := by
  rw [mixed_eq_weight_mul _ H.time.1.le (g - initial),
    column_mul s _ j (pWeight_smooth _ s) (component_smooth _ H.time.1.le H.perturb_smooth)]
  refine (abs_add_le _ _).trans ?_
  have hf := abs_component_le hr (prepend b I) H.height hq
  have hw := H.column_weight_le hr d b I q j
  have hh := mul_le_mul hf hw (abs_nonneg _) H.height
  have hp := pWeight_pos (cost d + wCount I) H.time.1.le q
  have hv := mul_le_mul_of_nonneg_left (H.height_le q)
    (by positivity : 0 ≤ 3 * C ^ 2 * pWeight (cost d + wCount I) s q)
  have hd := H.column_component_le hr d b I q j
  conv_lhs => rhs; rw [abs_mul]
  linarith only [hd, hh, hv]

/-- The one-derivative commutator on the perturbation, after summing over
the three columns and the two choices for the inner derivative. -/
theorem one_perturbation_le (hr : r + 1 ≤ k) (d : Direction) (I : Word r)
    (q : Phase) (hq : energy k s (g - initial) q ≤ a ^ 2) :
    |diffuse s (matrixWord ![d] s A q) (mixed I s (g - initial)) q| ≤
      24 * C ^ 2 * pWeight (cost d + wCount I) s q * localEnvelope k s a A g q := by
  rw [diffuse_columns I s _ H.perturb_smooth]
  have hsum (j : Fin 3) :=
    (abs_add_le _ _).trans (add_le_add (H.column_mixed_le hr d (false, j) I q j hq)
      (H.column_mixed_le hr d (true, j) I q j hq))
  exact (abs_sum_three hsum).trans_eq (by ring)

/-- Add the incoming term, which is controlled by two extra derivatives of P. -/
theorem one_le_of_energy (hr : 1 + r ≤ k) (J : Word 1) (I : Word r)
    (q : Phase) (hq : energy k s (g - initial) q ≤ a ^ 2) :
    |diffuse s (matrixWord J s A q) (mixed I s g) q| ≤
      60 * C ^ 2 * pWeight (wCount J + wCount I) s q * localEnvelope k s a A g q := by
  have hp := pWeight_pos (wCount J + wCount I) H.time.1.le q
  have hi := (H.incoming J I (by decide) hr q).trans (mul_le_mul_of_nonneg_left
    (H.rate_le q) (by positivity))
  have hJ : J = ![J 0] := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  have hd : |diffuse s (matrixWord J s A q) (mixed I s (g - initial)) q| ≤
      24 * C ^ 2 * pWeight (wCount J + wCount I) s q * localEnvelope k s a A g q := by
    rw [hJ, wCount_single]
    exact H.one_perturbation_le (by omega) (J 0) I q hq
  rw [diffuse_mixed_split I s _ H.current]
  exact ((abs_add_le _ _).trans (add_le_add hi hd)).trans_eq (by ring)

end Slice
end Landau.Bernstein
