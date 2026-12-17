module

public import Landau.Data.Coordinates
public import Landau.Data.WeightAlgebra

/-!
# Profile and weight derivatives of all orders

Section 2, (2.2) (`eq:weight`). The differential of pⱼ is bounded after
contraction of the spatial directions by (1 + ζ)⁻¹. The coefficient is
(50 + 5j + 200n)ⁿ in order n. Undoing that contraction assigns
a factor of at most λ to every W or Y direction and one to Z. This gives
`normBound_P` and `weight_Y_bound`, as well as the higher-order mixed
estimate `weight_mixed_bound`.
-/

@[expose] public section
noncomputable section

namespace Landau

/-- Cost of a phase direction in the local spatial scale of §2. -/
def localCost (q h : Phase) : ℝ :=
  max ((1 + zeta q.1 q.2) * ‖h.1‖) ‖h.2‖

/-- Each direction cost is nonnegative. -/
theorem localCost_nonneg (q h : Phase) : 0 ≤ localCost q h :=
  (norm_nonneg _).trans (le_max_right _ _)

/-- Ordinary phase derivatives cost at most twice the reciprocal width. -/
theorem localCost_le (q h : Phase) : localCost q h ≤ 2 * D (bracket q.2) * ‖h‖ := by
  have hD := one_le_D (one_le_bracket q.2)
  have hz : zeta q.1 q.2 ≤ D (bracket q.2) :=
    div_le_self (D_pos (bracket_pos q.2)).le (one_le_bracket _)
  refine max_le ?_ ((norm_snd_le h).trans ?_)
  · exact mul_le_mul (by linarith only [hD, hz]) (norm_fst_le h) (norm_nonneg _)
      (by linarith only [hD])
  · exact le_mul_of_one_le_left (norm_nonneg h) (by linarith only [hD])

/-- The explicit anisotropic estimate, charging each direction separately. -/
theorem weight_deriv_le (j n : ℕ) {s : ℝ} (hs : 0 ≤ s) (q : Phase) (u : Fin n → Phase) :
    ‖iteratedFDeriv ℝ n (fun p : Phase => weight j s p.1 p.2) q u‖ ≤
      WeightAlgebra.bound j n * weight j s q.1 q.2 * ∏ i, localCost q (u i) := by
  let A := 1 + zeta q.1 q.2
  have hA : 1 ≤ A := le_add_of_nonneg_right (zeta_pos _ _).le
  have hA0 := zero_lt_one.trans_le hA
  have ha : A⁻¹ * zeta q.1 q.2 ≤ 1 := by
    rw [inv_mul_le_iff₀ hA0, mul_one]
    exact le_add_of_nonneg_left zero_le_one
  let v : Fin n → Phase := fun i => (A • (u i).1, (u i).2)
  have hv (i : Fin n) : ‖v i‖ = localCost q (u i) := by
    dsimp only [v]
    rw [Prod.norm_def, norm_smul, Real.norm_eq_abs, abs_of_pos hA0]
    rfl
  have he : (fun i => (A⁻¹ • (v i).1, (v i).2)) = u := by
    funext i
    change (A⁻¹ • A • (u i).1, (u i).2) = u i
    rw [inv_smul_smul₀ hA0.ne']
  have h := WeightAlgebra.weight_frozen_bound j v hs (inv_nonneg.mpr hA0.le)
    (inv_le_one_of_one_le₀ hA) q ha
  rw [Real.norm_eq_abs, mul_right_comm]
  simpa only [he, hv] using h

/-- All phase derivatives of pⱼ, with the local cost of each direction
retained separately. The constant is independent of s. -/
theorem weight_deriv_bound (j n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → ∀ (q : Phase) (u : Fin n → Phase),
      ‖iteratedFDeriv ℝ n (fun p : Phase => weight j s p.1 p.2) q u‖ ≤
        C * weight j s q.1 q.2 * ∏ i, localCost q (u i) :=
  ⟨_, WeightAlgebra.bound_nonneg j n, fun _ hs => weight_deriv_le j n hs⟩

/-- The anisotropic bound for the unweighted profile P. -/
theorem P_deriv_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : Phase) (u : Fin n → Phase),
      ‖iteratedFDeriv ℝ n (fun p : Phase => P p.1 p.2) q u‖ ≤
        C * P q.1 q.2 * ∏ i, localCost q (u i) := by
  obtain ⟨C, hC, h⟩ := weight_deriv_bound 0 n
  refine ⟨C, hC, ?_⟩
  simpa only [weight, pow_zero, mul_one] using h 0 le_rfl

/-- Explicit bound on each ordinary Fréchet derivative of P. -/
theorem P_deriv_norm_le (n : ℕ) (q : Phase) :
    ‖iteratedFDeriv ℝ n (fun p : Phase => P p.1 p.2) q‖ ≤
      WeightAlgebra.bound 0 n * 2 ^ n * P q.1 q.2 * D (bracket q.2) ^ n := by
  have hp := P_pos q.1 q.2
  have hd := D_pos (bracket_pos q.2)
  have hC := WeightAlgebra.bound_nonneg 0 n
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) (fun u => ?_)
  have h := weight_deriv_le 0 n (s := 0) le_rfl q u
  simp only [weight, pow_zero, mul_one] at h
  refine h.trans ((mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => localCost_nonneg _ _)
      (fun i _ => localCost_le q (u i))) (mul_nonneg hC hp.le)).trans_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
  ring

/-- Operator norm estimate in the ordinary phase directions. -/
theorem P_deriv_norm_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Phase,
      ‖iteratedFDeriv ℝ n (fun p : Phase => P p.1 p.2) q‖ ≤
        C * P q.1 q.2 * D (bracket q.2) ^ n :=
  ⟨_, mul_nonneg (WeightAlgebra.bound_nonneg 0 n) (by positivity), P_deriv_norm_le n⟩

/-- A Z direction costs one and a W direction costs at most λ. -/
theorem localCost_dir_le {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (q : Phase) (d : Direction) :
    localCost q (dir s d) ≤ lam s q.1 q.2 ^ Bernstein.cost d := by
  have hz := zeta_pos q.1 q.2
  have hl := one_le_lam hs q.1 q.2
  rcases d with ⟨b,i⟩
  cases b
  · simp [localCost, dir, Bernstein.cost]
  · simp only [localCost, dir, Bernstein.cost, ite_true, norm_smul, norm_basisVec,
      norm_zero, Real.norm_eq_abs, abs_of_nonneg hs, mul_one, pow_one]
    exact max_le (by unfold lam; linarith only [hs']) (zero_le_one.trans hl)

/-- The velocity derivative at fixed x also costs at most λ. -/
theorem localCost_yDir_le {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (q : Phase) (i : Fin 3) :
    localCost q (yDir s i) ≤ lam s q.1 q.2 := by
  simp only [localCost, yDir, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs,
    norm_basisVec, mul_one]
  exact max_le (by unfold lam; linarith only [hs']) (one_le_lam hs _ _)

/-- Product of the directional costs in a commuted word. -/
theorem prod_localCost_le {n : ℕ} (I : Word n) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (q : Phase) :
    (∏ i, localCost q ((dir s ∘ I) i)) ≤ lam s q.1 q.2 ^ wCount I := by
  rw [Bernstein.wCount_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => localCost_nonneg _ _)
    (fun i _ => localCost_dir_le hs hs' q (I i))

/-- Explicit mixed derivative estimate at the moving scale. -/
theorem weight_mixed_le (j : ℕ) {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (I : Word n) (q : Phase) :
    |mixed I s (fun z : Phase => weight j s z.1 z.2) q| ≤
      WeightAlgebra.bound j n * weight (j + wCount I) s q.1 q.2 := by
  rw [mixed, ← Real.norm_eq_abs]
  refine (weight_deriv_le j n hs q (dir s ∘ I)).trans
    ((mul_le_mul_of_nonneg_left (prod_localCost_le I hs hs' q)
      (mul_nonneg (WeightAlgebra.bound_nonneg j n) (weight_pos j hs _ _).le)).trans_eq ?_)
  rw [weight, weight, pow_add]
  ring

/-- All mixed Z and W derivatives of pⱼ, with one extra power of λ per W factor. -/
theorem weight_mixed_bound (j n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ (I : Word n) (q : Phase),
      |mixed I s (fun z : Phase => weight j s z.1 z.2) q| ≤
        C * weight (j + wCount I) s q.1 q.2 :=
  ⟨_, WeightAlgebra.bound_nonneg j n, fun _ hs hs' => weight_mixed_le j hs hs'⟩

/-- Any common upper bound on the numerical coefficients through order
k also bounds the normalised initial derivatives through that order. -/
theorem normBound_P_of_le {k : ℕ} {A s : ℝ}
    (hA : ∀ n : ℕ, n ≤ k → WeightAlgebra.bound 0 n ≤ A)
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    NormBound k s A (fun q => P q.1 q.2) := by
  intro n hn I q
  have h := weight_mixed_le 0 hs hs' I q
  simp only [weight, pow_zero, mul_one, zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hA n hn) (weight_pos _ hs _ _).le)

/-- All commuted derivatives in (2.2) through any fixed order k satisfy
one common constant on 0 ≤ s ≤ 1. -/
theorem normBound_P (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 → NormBound k s C (fun q => P q.1 q.2) := by
  refine ⟨∑ n ∈ Finset.range (k + 1), WeightAlgebra.bound 0 n,
    Finset.sum_nonneg (fun n _ => WeightAlgebra.bound_nonneg 0 n),
    fun _ => normBound_P_of_le fun n hn => ?_⟩
  exact Finset.single_le_sum (f := WeightAlgebra.bound 0)
    (fun i _ => WeightAlgebra.bound_nonneg 0 i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

/-- A common numerical bound for the two derivatives of pⱼ along Y. -/
theorem weight_Y_le {j : ℕ} {A s : ℝ}
    (h₁ : WeightAlgebra.bound j 1 ≤ A) (h₂ : WeightAlgebra.bound j 2 ≤ A)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (q : Phase) (i k : Fin 3) :
    let p := fun z : Phase => weight j s z.1 z.2
    |fderiv ℝ p q (yDir s i)| ≤ A * lam s q.1 q.2 * p q ∧
    |fderiv ℝ (fderiv ℝ p) q (yDir s i) (yDir s k)| ≤ A * lam s q.1 q.2 ^ 2 * p q := by
  intro p
  have hp : 0 < p q := weight_pos j hs _ _
  have hl := zero_lt_one.trans_le (one_le_lam hs q.1 q.2)
  have hA := (WeightAlgebra.bound_nonneg j 1).trans h₁
  constructor
  · have ha := weight_deriv_le j 1 hs q ![yDir s i]
    rw [iteratedFDeriv_one_apply, Real.norm_eq_abs, Fin.prod_univ_one] at ha
    refine ha.trans ?_
    rw [mul_right_comm A]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h₁ hp.le)
      (localCost_yDir_le hs hs' q i) (localCost_nonneg _ _) (mul_nonneg hA hp.le)
  · have ha := weight_deriv_le j 2 hs q ![yDir s i, yDir s k]
    rw [iteratedFDeriv_two_apply, Real.norm_eq_abs, Fin.prod_univ_two] at ha
    refine ha.trans ?_
    rw [mul_right_comm A, pow_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h₂ hp.le)
      (mul_le_mul (localCost_yDir_le hs hs' q i) (localCost_yDir_le hs hs' q k)
        (localCost_nonneg _ _) hl.le)
      (mul_nonneg (localCost_nonneg _ _) (localCost_nonneg _ _))
      (mul_nonneg hA hp.le)

/-- The first and second Y derivatives of pⱼ in (2.2). Each component
estimate uses the same constant, independently of the remaining time. -/
theorem weight_Y_bound (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ (q : Phase) (i k : Fin 3),
      let p := fun z : Phase => weight j s z.1 z.2
      |fderiv ℝ p q (yDir s i)| ≤ C * lam s q.1 q.2 * p q ∧
      |fderiv ℝ (fderiv ℝ p) q (yDir s i) (yDir s k)| ≤ C * lam s q.1 q.2 ^ 2 * p q :=
  ⟨max (WeightAlgebra.bound j 1) (WeightAlgebra.bound j 2),
    (WeightAlgebra.bound_nonneg j 1).trans (le_max_left _ _),
    fun _ => weight_Y_le (le_max_left _ _) (le_max_right _ _)⟩

end Landau
