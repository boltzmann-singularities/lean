module

public import Landau.Kernel.Transport
public import Landau.Construction.Cutoff
public import Landau.Bernstein.Words

/-!
# Comparing local costs near zero relative velocity

In the near part of `eq:coeff` we keep the cutoff radius fixed at
one sixteenth the reciprocal of the base point cost. The partner cost
is at most 32 times the base point cost. The proof multiplies out the
brackets so no estimate on the inverse ratio of widths is needed.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Real ContDiff

namespace Landau.Coefficient

/-- Inverse radius b = 1/η in the kernel split of §2. -/
def radiusInv (s : ℝ) (q : Phase) : ℝ := 16 * lam s q.1 q.2

/-- The inverse radius is always at least sixteen. -/
theorem radiusInv_lower {s : ℝ} (hs : 0 ≤ s) (q : Phase) : 16 ≤ radiusInv s q :=
  le_mul_of_one_le_right (by norm_num) (one_le_lam hs _ _)

/-- A partner near the singularity has comparable derivative cost. -/
theorem near_lam {s : ℝ} (hs : 0 ≤ s) {q : Phase} {u : Vel}
    (hu : radiusInv s q * ‖u‖ ≤ 2) :
    lam s (q.1 - s • u) (q.2 - u) ≤ 32 * lam s q.1 q.2 := by
  let y := q.1
  let v := q.2
  let r := bracket v
  let t := bracket (v - u)
  let a := bracket (D r • y)
  let b := bracket (D t • (y - s • u))
  have h₁ : 16 ≤ radiusInv s q := radiusInv_lower hs q
  have h₂ : ‖u‖ ≤ 1 := by nlinarith [norm_nonneg u]
  have hr : 0 < r := bracket_pos v
  have ht : 0 < t := bracket_pos _
  have ha : 0 < a := bracket_pos _
  have hb : 1 ≤ b := one_le_bracket _
  have hD := D_pos hr
  have hD' := D_pos ht
  have htr : t ≤ 4 * r := by
    unfold t r
    linarith [bracket_le_one_add_norm (v - u), norm_sub_le v u, one_le_bracket v,
      norm_le_bracket v]
  have hcost : 8 * (s * (D r / a)) * ‖u‖ ≤ 1 := by
    change 16 * (1 + s * (D r / a)) * ‖u‖ ≤ 2 at hu
    linarith [norm_nonneg u]
  have hsmall : 8 * D r * (s * ‖u‖) ≤ a := by
    field_simp at hcost
    linarith
  have hy : ‖y‖ ≤ ‖y - s • u‖ + s * ‖u‖ := by
    have ht' := norm_add_le (y - s • u) (s • u)
    rwa [sub_add_cancel, norm_smul, Real.norm_of_nonneg hs] at ht'
  have ha' : a ≤ 1 + D r * ‖y‖ := by
    simpa only [norm_smul, Real.norm_of_nonneg hD.le] using
      bracket_le_one_add_norm (D r • y)
  have hb' : D t * ‖y - s • u‖ ≤ b := by
    simpa only [norm_smul, Real.norm_of_nonneg hD'.le] using
      norm_le_bracket (D t • (y - s • u))
  have hc : 7 * a ≤ 8 + 8 * D r * ‖y - s • u‖ := by
    linarith [mul_le_mul_of_nonneg_left hy hD.le]
  have hratio : D t / b ≤ 32 * (D r / a) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (zero_lt_one.trans_le hb) ha]
    linarith [mul_le_mul_of_nonneg_left hc hD'.le, mul_le_mul_of_nonneg_left hb' hD.le,
      Kernel.D_le_sixteen_mul ht hr htr, le_mul_of_one_le_right hD.le hb]
  change 1 + s * (D t / b) ≤ 32 * (1 + s * (D r / a))
  linarith [mul_le_mul_of_nonneg_left hratio hs]

/-- Near part of an entry, before integration. -/
def near (b : ℝ) (i j : Fin 3) (u : Vel) : ℝ :=
  unitBump (E := Vel) (b • u) * K u i j

/-- The near kernel times a differentiated input admits a pointwise majorant. -/
theorem near_pointwise {s N : ℝ} (hs : 0 ≤ s) (hN : 0 ≤ N)
    {h : Phase → ℝ} {k n : ℕ} (hnorm : NormBound k s N h) (hn : n ≤ k)
    (I : Word n) (q : Phase) (i j : Fin 3) (u : Vel) :
    |near (radiusInv s q) i j u * mixed I s h (shift s q u)| ≤
      N * (32 * lam s q.1 q.2) ^ wCount I * coulomb s q.1 q.2 u := by
  have hl := zero_lt_one.trans_le (one_le_lam hs q.1 q.2)
  have hb := radiusInv_lower hs q
  have hp : 0 < radiusInv s q := by linarith
  by_cases hu : radiusInv s q * ‖u‖ ≤ 2
  · have hcost := near_lam hs hu
    have hl' := zero_lt_one.trans_le (one_le_lam hs (q.1 - s • u) (q.2 - u))
    have hc : |near (radiusInv s q) i j u| ≤ ‖u‖⁻¹ := by
      rw [near, abs_mul, abs_of_nonneg (unitBump (E := Vel)).nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) (unitBump (E := Vel)).le_one).trans
        (abs_K_le_inv _ _ _)
    have hv := hnorm hn I (shift s q u)
    simp only [weight, shift] at hv
    have h' := hv.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hl'.le hcost (wCount I)) (P_pos _ _).le) hN)
    rw [abs_mul]
    exact (mul_le_mul hc h' (abs_nonneg _) (by positivity)).trans_eq (by rw [coulomb]; ring)
  · have hz := (unitBump (E := Vel)).zero_of_le_dist (x := radiusInv s q • u)
      (by rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hp.le]; exact (not_le.mp hu).le)
    rw [near, hz, zero_mul, zero_mul, abs_zero]
    exact mul_nonneg (by positivity) (coulomb_nonneg _ _ _ _)

/-- The near part is absolutely integrable with the prescribed weighted bound. -/
theorem near_bound {s N : ℝ} (hs : 0 < s) (hN : 0 ≤ N)
    {h : Phase → ℝ} (hh : ContDiff ℝ ∞ h) {k n : ℕ}
    (hnorm : NormBound k s N h) (hn : n ≤ k)
    (I : Word n) (q : Phase) (i j : Fin 3) :
    Integrable (fun u => near (radiusInv s q) i j u * mixed I s h (shift s q u)) ∧
    |∫ u, near (radiusInv s q) i j u * mixed I s h (shift s q u)| ≤
      N * (32 * lam s q.1 q.2) ^ wCount I * potential s q.1 q.2 := by
  have hm : Measurable (near (radiusInv s q) i j) := by
    have hc := (unitBump (E := Vel)).continuous.comp
      (show Continuous (fun u : Vel => radiusInv s q • u) by fun_prop)
    exact hc.measurable.mul (measurable_K i j)
  have hm' := (Bernstein.mixed_smooth I s hh).continuous.measurable.comp
    (continuous_shift s q).measurable
  have hi := (coulomb_integrable hs q.1 q.2).const_mul
    (N * (32 * lam s q.1 q.2) ^ wCount I)
  have ha := near_pointwise hs.le hN hnorm hn I q i j
  have hf : Integrable (fun u => near (radiusInv s q) i j u * mixed I s h (shift s q u)) :=
    hi.mono' (hm.mul hm').aestronglyMeasurable
      (.of_forall fun u => by rw [Real.norm_eq_abs]; exact ha u)
  refine ⟨hf, (abs_integral_le_integral_abs).trans ((integral_mono hf.abs hi ha).trans_eq ?_)⟩
  rw [integral_const_mul, potential]

end Landau.Coefficient
