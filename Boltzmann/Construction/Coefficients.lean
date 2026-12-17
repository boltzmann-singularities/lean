module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Uniform radial coefficient estimates

Section 4, (4.1) `eq:coeff`. The regularisation parameter can be any positive
real number here. We compute every logarithmic derivative by a polynomial
recursion on the compact interval [0,1]. The final mean value estimate uses the
dilation factor directly. This avoids a logarithmic substitution and also covers
the diagonal at zero relative velocity.

Main declarations
* `radialApprox`
* `radialWord`
* `radial_coefficients`
* `tendsto_radialWord`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Polynomial Filter

/-- The radial regularisation in §4, including soft potentials. -/
def radialApprox (γ n r : ℝ) : ℝ := r ^ γ * (1 + r / n) ^ (-max γ 0)

/-- The density of the dilation Jacobian is included in every derivative. -/
def radialWord (γ n : ℝ) (j : ℕ) (r : ℝ) : ℝ :=
  ((fun (g : ℝ → ℝ) (x : ℝ) => 3 * g x + x * deriv g x)^[j] (radialApprox γ n)) r

/-- The polynomial giving the ratio of a word to the zeroth radial coefficient. -/
def radialPolynomial (γ : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | j + 1 => (C (3 + γ) - C (max γ 0) * X) * radialPolynomial γ j +
      X * (1 - X) * derivative (radialPolynomial γ j)

variable {γ n r u : ℝ}

/-- Nonnegative radii have nonnegative regularised kernel. -/
theorem radialApprox_nonneg (γ : ℝ) (hn : 0 < n) (hr : 0 ≤ r) :
    0 ≤ radialApprox γ n r := by
  unfold radialApprox
  positivity

/-- The regularised kernel is positive at every positive relative speed. -/
theorem radialApprox_pos (γ : ℝ) (hn : 0 < n) (hr : 0 < r) :
    0 < radialApprox γ n r := by
  unfold radialApprox
  positivity

/-- The regularised kernel is bounded by the original one. -/
theorem radialApprox_le (γ : ℝ) (hn : 0 < n) (hr : 0 ≤ r) :
    radialApprox γ n r ≤ r ^ γ := by
  exact mul_le_of_le_one_right (Real.rpow_nonneg hr γ)
    (Real.rpow_le_one_of_one_le_of_nonpos (by simp [div_nonneg hr hn.le])
      (neg_nonpos.mpr (le_max_right γ 0)))

/-- For a fixed regularisation only a soft potential singularity remains. -/
theorem radialApprox_le_fixed (γ : ℝ) (hn : 0 < n) (hr : 0 ≤ r) :
    radialApprox γ n r ≤ n ^ max γ 0 * r ^ min γ 0 := by
  rcases le_total γ 0 with h | h
  · simpa [max_eq_right h, min_eq_left h] using radialApprox_le γ hn hr
  rw [max_eq_left h, min_eq_right h, Real.rpow_zero, mul_one]
  unfold radialApprox
  rw [max_eq_left h, Real.rpow_neg (by positivity), ← div_eq_mul_inv,
    ← Real.div_rpow hr (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ h
  rw [div_le_iff₀ (by positivity)]
  field_simp
  linarith

/-- Logarithmic differentiation of the regularised kernel. -/
theorem hasDerivAt_radialApprox (γ : ℝ) (hn : 0 < n) (hr : 0 < r) :
    HasDerivAt (radialApprox γ n)
      ((γ - max γ 0 * (r / (r + n))) * radialApprox γ n r / r) r := by
  have hp : 0 < 1 + r / n := by positivity
  have ha := (hasDerivAt_id' r).rpow_const (p := γ) (Or.inl hr.ne')
  have hb := (((hasDerivAt_id' r).div_const n).const_add 1).rpow_const
    (p := -max γ 0) (Or.inl hp.ne')
  convert! (ha.mul hb) using 1
  dsimp [radialApprox]
  rw [Real.rpow_sub_one hr.ne', Real.rpow_sub_one hp.ne']
  field_simp
  ring

/-- A single application of the logarithmic derivative including the Jacobian. -/
theorem radialWord_succ (γ n r : ℝ) (j : ℕ) :
    radialWord γ n (j + 1) r = 3 * radialWord γ n j r + r * deriv (radialWord γ n j) r := by
  unfold radialWord
  rw [Function.iterate_succ_apply']

private theorem radialWord_aux (γ : ℝ) (hn : 0 < n) (j : ℕ) :
    ∀ {r : ℝ}, 0 < r →
      radialWord γ n j r = radialApprox γ n r * (radialPolynomial γ j).eval (r / (r + n)) := by
  induction j with
  | zero =>
    intro r _
    simp [radialWord, radialPolynomial]
  | succ j ih =>
    intro r hr
    have hq := (hasDerivAt_id' r).div ((hasDerivAt_id' r).add_const n) (by dsimp; positivity)
    have hp := ((radialPolynomial γ j).hasDerivAt _).comp r hq
    have ha := hasDerivAt_radialApprox γ hn hr
    have h := (ha.mul hp).congr_of_eventuallyEq
      (f₁ := radialWord γ n j) ((eventually_gt_nhds hr).mono fun _ hx => ih hx)
    rw [radialWord_succ, h.deriv, ih hr]
    simp only [radialPolynomial, eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one,
      Function.comp_apply, Pi.div_apply]
    field_simp
    ring

/-- Polynomial formula for every repeated radial derivative, at positive radius. -/
theorem radialWord_eq_polynomial (γ : ℝ) (hn : 0 < n) (hr : 0 < r) (j : ℕ) :
    radialWord γ n j r = radialApprox γ n r * (radialPolynomial γ j).eval (r / (r + n)) :=
  radialWord_aux γ hn j hr

/-- Every radial coefficient is differentiable away from the origin. -/
theorem differentiableAt_radialWord (γ : ℝ) (hn : 0 < n) (hr : 0 < r) (j : ℕ) :
    DifferentiableAt ℝ (radialWord γ n j) r := by
  have hq := (hasDerivAt_id' r).div ((hasDerivAt_id' r).add_const n) (by dsimp; positivity)
  have hp := ((radialPolynomial γ j).hasDerivAt _).comp r hq
  exact ((hasDerivAt_radialApprox γ hn hr).mul hp).differentiableAt.congr_of_eventuallyEq
    ((eventually_gt_nhds hr).mono fun _ hx => radialWord_eq_polynomial γ hn hx j)

/-- On the diagonal the radial term of the Euler derivative vanishes. -/
theorem radialWord_zero (γ n : ℝ) (j : ℕ) :
    radialWord γ n j 0 = 3 ^ j * radialApprox γ n 0 := by
  induction j with
  | zero => simp [radialWord]
  | succ j ih => rw [radialWord_succ, ih, pow_succ]; ring

/-- Uniform control of the radial coefficients at every order. -/
theorem exists_radialWord_bound (γ : ℝ) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n r : ℝ, 0 < n → 0 ≤ r →
      |radialWord γ n j r| ≤ C * radialApprox γ n r := by
  have hp : Continuous (fun x : ℝ => (radialPolynomial γ j).eval x) :=
    continuous_iff_continuousAt.mpr fun x => ((radialPolynomial γ j).hasDerivAt x).continuousAt
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hp.continuousOn
  refine ⟨max C (3 ^ j), by positivity, fun n r hn hr => ?_⟩
  have ha := radialApprox_nonneg γ hn hr
  rcases hr.eq_or_lt with hr | hr
  · subst r
    rw [radialWord_zero, abs_mul, abs_of_nonneg ha, abs_of_pos (by positivity : (0 : ℝ) < 3 ^ j)]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) ha
  have ht : r / (r + n) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  rw [radialWord_eq_polynomial γ hn hr, abs_mul, abs_of_nonneg ha, mul_comm]
  have hc := hC _ ht
  rw [Real.norm_eq_abs] at hc
  exact mul_le_mul_of_nonneg_right (hc.trans (le_max_left _ _)) ha

/-- The first radial word has a good sign, including when the speed vanishes. -/
theorem radialWord_one_nonneg (hγ : -3 < γ) (hn : 0 < n) (hr : 0 ≤ r) :
    0 ≤ radialWord γ n 1 r := by
  rcases hr.eq_or_lt with hr | hr
  · subst r
    rw [radialWord_zero]
    exact mul_nonneg (by norm_num) (radialApprox_nonneg γ hn le_rfl)
  rw [radialWord_eq_polynomial γ hn hr]
  apply mul_nonneg (radialApprox_nonneg γ hn hr.le)
  have ht : r / (r + n) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  rcases le_total γ 0 with h | h
  · simp [radialPolynomial, max_eq_right h]; linarith
  simp [radialPolynomial, max_eq_left h]
  nlinarith

/-- Differentiating a dilation with its Jacobian gives exactly the next word,
including at relative speed zero. -/
theorem hasDerivAt_dilated_radialWord (γ : ℝ) (hn : 0 < n) (hr : 0 ≤ r) (hu : 0 < u)
    (j : ℕ) :
    HasDerivAt (fun x : ℝ => x ^ 3 * radialWord γ n j (x * r))
      (u ^ 2 * radialWord γ n (j + 1) (u * r)) u := by
  have hd := (hasDerivAt_id' u).pow 3
  rw [radialWord_succ]
  rcases hr.eq_or_lt with hr | hr
  · subst r
    simp only [mul_zero, zero_mul, add_zero]
    convert! hd.mul_const (radialWord γ n j 0) using 1
    norm_num
    ring
  have ha := (differentiableAt_radialWord γ hn (mul_pos hu hr) j).hasDerivAt
  convert! hd.mul (ha.comp u ((hasDerivAt_id' u).mul_const r)) using 1
  norm_num
  ring

/-- A mean value identity for the coefficient in the gain term. -/
theorem exists_dilated_radialWord_difference (γ : ℝ) (hn : 0 < n) (hr : 0 ≤ r)
    (hu : 1 ≤ u) (j : ℕ) :
    ∃ x ∈ Icc (1 : ℝ) u, u ^ 3 * radialWord γ n j (u * r) - radialWord γ n j r =
      x ^ 2 * radialWord γ n (j + 1) (x * r) * (u - 1) := by
  rcases hu.eq_or_lt with hu | hu
  · subst u
    exact ⟨1, ⟨le_rfl, le_rfl⟩, by simp⟩
  let f := fun x : ℝ => x ^ 3 * radialWord γ n j (x * r)
  let g := fun x : ℝ => x ^ 2 * radialWord γ n (j + 1) (x * r)
  have h : ∀ x ∈ Icc (1 : ℝ) u, HasDerivAt f (g x) x :=
    fun _ hx => hasDerivAt_dilated_radialWord γ hn hr (zero_lt_one.trans_le hx.1) j
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope f g hu
    (fun _ hx => (h _ hx).continuousAt.continuousWithinAt)
    (fun _ hx => h _ (Ioo_subset_Icc_self hx))
  refine ⟨x, Ioo_subset_Icc_self hx, ?_⟩
  simpa [f, g] using ((eq_div_iff (sub_pos.mpr hu).ne').mp he).symm

/-- The coefficient of the regularised gain dominates the loss coefficient. -/
theorem radialApprox_le_dilation (hγ : -3 < γ) (hn : 0 < n) (hr : 0 ≤ r) (hu : 1 ≤ u) :
    radialApprox γ n r ≤ u ^ 3 * radialApprox γ n (u * r) := by
  obtain ⟨x, hx, he⟩ := exists_dilated_radialWord_difference γ hn hr hu 0
  apply sub_nonneg.mp
  change 0 ≤ u ^ 3 * radialWord γ n 0 (u * r) - radialWord γ n 0 r
  rw [he]
  exact mul_nonneg (mul_nonneg (sq_nonneg _)
    (radialWord_one_nonneg hγ hn (mul_nonneg (zero_le_one.trans hx.1) hr))) (sub_nonneg.mpr hu)

/-- Control of the base coefficient under outward dilations. -/
theorem radialApprox_dilation_le (hγ : γ ≤ 1) (hn : 0 < n) (hr : 0 ≤ r) (hu : 1 ≤ u) :
    radialApprox γ n (u * r) ≤ u * radialApprox γ n r := by
  unfold radialApprox
  have hru : r ≤ u * r := le_mul_of_one_le_left hr hu
  rw [Real.mul_rpow (zero_le_one.trans hu) hr, ← mul_assoc]
  apply mul_le_mul (mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hu hγ)
    (Real.rpow_nonneg hr γ)) _ (by positivity) (by positivity)
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add_right (div_le_div_of_nonneg_right hru hn.le) _) (neg_nonpos.mpr (le_max_right γ 0))

/-- Uniform quadratic vanishing of the gain–loss coefficient difference in
`eq:coeff`. Here the reciprocal of the half-angle cosine is `√(1+ρ²)`. -/
theorem exists_radialWord_difference_bound (hγ : γ ≤ 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n r ρ : ℝ, 0 < n → 0 ≤ r → ρ ∈ Icc (0 : ℝ) 1 →
      let u := Real.sqrt (1 + ρ ^ 2)
      |u ^ 3 * radialWord γ n j (u * r) - radialWord γ n j r| ≤ C * radialApprox γ n r * ρ ^ 2 := by
  obtain ⟨A, hA, hbound⟩ := exists_radialWord_bound γ (j + 1)
  refine ⟨8 * A, by positivity, fun n r ρ hn hr hρ => ?_⟩
  let u := Real.sqrt (1 + ρ ^ 2)
  have hu : 1 ≤ u := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hu2 : u ^ 2 = 1 + ρ ^ 2 := Real.sq_sqrt (by positivity)
  have hu' : u ≤ 2 := by nlinarith [hρ.1, hρ.2]
  have hgap : u - 1 ≤ ρ ^ 2 := by nlinarith
  obtain ⟨x, hx, he⟩ := exists_dilated_radialWord_difference γ hn hr hu j
  have hx0 := zero_le_one.trans hx.1
  have hx2 := hx.2.trans hu'
  have ha := radialApprox_nonneg γ hn hr
  dsimp only
  rw [he, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sub_nonneg.mpr hu)]
  have hxb := (hbound n (x * r) hn (mul_nonneg hx0 hr)).trans
    (mul_le_mul_of_nonneg_left ((radialApprox_dilation_le hγ hn hr hx.1).trans
      (mul_le_mul_of_nonneg_right hx2 ha)) hA.le)
  calc
    _ ≤ 4 * (A * (2 * radialApprox γ n r)) * ρ ^ 2 :=
      mul_le_mul (mul_le_mul (by nlinarith : x ^ 2 ≤ 4) hxb (abs_nonneg _) (by norm_num))
        hgap (sub_nonneg.mpr hu) (by positivity)
    _ = _ := by ring

/-- The full estimate `eq:coeff`, written with division by ρ² and with a
single constant for the two summands. -/
theorem radial_coefficients (hl : -3 < γ) (hu : γ ≤ 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n r ρ : ℝ, 0 < n → 0 ≤ r → ρ ∈ Ioc (0 : ℝ) 1 →
      let u := Real.sqrt (1 + ρ ^ 2)
      radialApprox γ n r ≤ u ^ 3 * radialApprox γ n (u * r) ∧
      |radialWord γ n j r| +
        |u ^ 3 * radialWord γ n j (u * r) - radialWord γ n j r| / ρ ^ 2 ≤
        C * radialApprox γ n r := by
  obtain ⟨A, hA, ha⟩ := exists_radialWord_bound γ j
  obtain ⟨B, hB, hb⟩ := exists_radialWord_difference_bound hu j
  refine ⟨A + B, by positivity, fun n r ρ hn hr hρ => ?_⟩
  dsimp only
  refine ⟨radialApprox_le_dilation hl hn hr
    (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))), ?_⟩
  rw [add_mul]
  exact add_le_add (ha n r hn hr)
    ((div_le_iff₀ (pow_pos hρ.1 2)).mpr (hb n r ρ hn hr (Ioc_subset_Icc_self hρ)))

/-- The radial correction generated by scaling all collision variables
simultaneously in `eq:commute`. -/
theorem hasDerivAt_exponential_dilation (γ : ℝ) (hn : 0 < n) (hr : 0 ≤ r) (j : ℕ) :
    HasDerivAt (fun a : ℝ => Real.exp (3 * a) * radialWord γ n j (Real.exp a * r))
      (radialWord γ n (j + 1) r) 0 := by
  have hd := (hasDerivAt_dilated_radialWord γ hn hr (Real.exp_pos 0) j).comp 0
    (Real.hasDerivAt_exp 0)
  have he : ∀ a : ℝ, Real.exp (3 * a) = Real.exp a ^ 3 := by
    intro a
    simpa using Real.exp_nat_mul a 3
  simpa only [he, Function.comp_def, Real.exp_zero, one_pow, one_mul, mul_one] using hd

open scoped Topology

/-- Removal of the radial regularisation at fixed relative velocity. -/
theorem tendsto_radialApprox (γ r : ℝ) :
    Tendsto (fun n : ℕ => radialApprox γ n r) atTop (𝓝 (r ^ γ)) := by
  have h : Tendsto (fun n : ℕ => 1 + r / (n : ℝ)) atTop (𝓝 1) := by
    simpa using ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop r).const_add 1
  simpa [radialApprox] using (h.rpow_const (p := -max γ 0) (Or.inl one_ne_zero)).const_mul (r ^ γ)

/-- The polynomial at the lower endpoint gives the homogeneous scaling degree. -/
theorem radialPolynomial_eval_zero (γ : ℝ) (j : ℕ) :
    (radialPolynomial γ j).eval 0 = (3 + γ) ^ j := by
  induction j with
  | zero => simp [radialPolynomial]
  | succ j ih => simp [radialPolynomial, ih, pow_succ']

/-- Every radial word converges to its homogeneous counterpart. -/
theorem tendsto_radialWord (γ : ℝ) (hr : 0 ≤ r) (j : ℕ) :
    Tendsto (fun n : ℕ => radialWord γ n j r) atTop (𝓝 (r ^ γ * (3 + γ) ^ j)) := by
  rcases hr.eq_or_lt with hr | hr
  · subst r
    by_cases h : γ = 0
    · simp [h, radialWord_zero, radialApprox]
    simp [radialWord_zero, radialApprox, Real.zero_rpow h]
  have h : Tendsto (fun n : ℕ => r / (r + (n : ℝ))) atTop (𝓝 0) :=
    (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_left hr.le : ∀ n : ℕ, (n : ℝ) ≤ r + n)
      tendsto_natCast_atTop_atTop).const_div_atTop r
  have hp := ((radialPolynomial γ j).hasDerivAt 0).continuousAt.tendsto.comp h
  rw [radialPolynomial_eval_zero] at hp
  refine ((tendsto_radialApprox γ r).mul hp).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (radialWord_eq_polynomial γ (by exact_mod_cast hn : (0 : ℝ) < n) hr j).symm

end Boltzmann
