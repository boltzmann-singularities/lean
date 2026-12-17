module

public import Landau.Linear.Euler
public import Landau.Linear.Stability

/-!
# Bounds uniform in the mesh size

The linear approximation in §3.1 (`eq:delay`) requires a bound at each
order independent of the approximation dimension or step size. The
discrete growth constant for a given lifted problem is `exp (7 C (b-a))`.
Combined with the exact derivative identity on the next tangent space,
this controls derivatives of arbitrarily high order on compact sets.
-/

@[expose] public section

noncomputable section
open Set Metric
open scoped ContDiff

namespace Landau.Linear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V : Fin 3 → ℝ → E → E} {F : ℝ → E → ℝ} {a b t r : ℝ}

/-- Average of three opposite pairs, each with a common absolute bound. -/
theorem average_le {f : Fin 3 → ℝ} {C : ℝ} (hf : ∀ i, |f i| ≤ C) :
    |1 / 6 * ∑ i, f i| ≤ C / 2 := by
  have h : |∑ i, f i| ≤ ∑ _i : Fin 3, C :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => hf i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at h
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
  linarith only [h]

private theorem update_le {u W : E → ℝ} {C A : ℝ} (x : E)
    (hA : 0 ≤ A) (hu : ∀ z, |u z| ≤ A * W z) (hf : |F t x| ≤ C * W x)
    (hv : ∀ i, W (x + r • V i t x) + W (x + (-r) • V i t x) ≤
      2 * (1 + C * r ^ 2) * W x) :
    |update V F t r u x| ≤ (A * (1 + C * r ^ 2) + C * dt r) * W x := by
  let f (i : Fin 3) := u (x + r • V i t x) + u (x + (-r) • V i t x)
  have h (i : Fin 3) : |f i| ≤ A * (2 * (1 + C * r ^ 2) * W x) := by
    refine (abs_add_le _ _).trans ((add_le_add (hu _) (hu _)).trans ?_)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hv i) hA
  have ht : 0 ≤ dt r := by unfold dt; positivity
  have hF : |dt r * F t x| ≤ dt r * (C * W x) := by
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left hf ht
  exact (abs_add_le _ _).trans ((add_le_add (average_le h) hF).trans_eq (by ring))

private theorem grow {C A : ℝ} (hC : 0 ≤ C) (hA : 1 ≤ A) (r : ℝ) :
    A * (1 + C * r ^ 2) + C * dt r ≤ A * Real.exp (7 * C * dt r) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
    (zero_le_one.trans hA))
  have h := mul_nonneg (sub_nonneg.mpr hA) (mul_nonneg hC (sq_nonneg r))
  unfold dt
  linarith only [h]

namespace Controlled

/-- Weighted growth over the whole slab. No coefficient needs to be
uniformly elliptic. -/
theorem euler_bound (c : Controlled a b V F) :
    ∃ B : ℝ, 0 < B ∧ ∀ r ∈ Ioc (0 : ℝ) 1, ∀ n : ℕ, node a r n ≤ b →
      ∀ x, |euler V F a r n x| ≤ B * c.majorant x := by
  obtain ⟨C, hC, hs⟩ := c.stability
  let A (t : ℝ) := Real.exp (7 * C * (t - a))
  have hA (t : ℝ) (ht : a ≤ t) : 1 ≤ A t :=
    Real.one_le_exp (mul_nonneg (by positivity) (sub_nonneg.mpr ht))
  refine ⟨A b, Real.exp_pos _, fun r hr n hn => ?_⟩
  have he (m : ℕ) (hm : node a r m ≤ b) (x : E) :
      |euler V F a r m x| ≤ A (node a r m) * c.majorant x := by
    induction m generalizing x with
    | zero =>
      rw [euler, abs_zero]
      exact mul_nonneg (Real.exp_pos _).le (c.majorant_pos _).le
    | succ m ih =>
      have hm' := (node_mono a r (Nat.le_succ m)).trans hm
      obtain ⟨hf, hv⟩ := hs _ (node_mem hm') x
      have h₁ := hA _ (node_mem hm').1
      rw [euler, node_succ]
      refine (update_le x (zero_le_one.trans h₁) (ih hm') hf
        (fun i => hv i r hr.1.le hr.2)).trans ?_
      refine mul_le_mul_of_nonneg_right ((grow hC h₁ r).trans_eq ?_) (c.majorant_pos _).le
      unfold A
      rw [← Real.exp_add]
      congr 1
      ring
  intro x
  exact (he n hn x).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hn a)
      (by positivity))) (c.majorant_pos _).le)

/-- Uniform local bound for the Euler approximation, including any
lifted approximation. -/
theorem compact_bound (c : Controlled a b V F) {S : Set E} (hS : IsCompact S) :
    ∃ B : ℝ, 0 < B ∧ ∀ r ∈ Ioc (0 : ℝ) 1, ∀ n : ℕ, node a r n ≤ b →
      ∀ x ∈ S, |euler V F a r n x| ≤ B := by
  obtain ⟨M, hM, hm⟩ := c.euler_bound
  obtain ⟨D, hd⟩ := hS.exists_bound_of_continuousOn c.continuous_majorant.continuousOn
  refine ⟨M * (1 + |D|), by positivity, fun r hr n hn x hx => ?_⟩
  have h := hd x hx
  rw [Real.norm_eq_abs, abs_of_pos (c.majorant_pos x)] at h
  exact (hm r hr n hn x).trans (mul_le_mul_of_nonneg_left
    ((h.trans (le_abs_self _)).trans (le_add_of_nonneg_left zero_le_one)) hM.le)

variable [FiniteDimensional ℝ E]

/-- Bound on the operator norm of the first spatial derivative, uniform
in the grid spacing. -/
theorem compact_fderiv (c : Controlled a b V F) {S : Set E} (hS : IsCompact S) :
    ∃ B : ℝ, 0 < B ∧ ∀ r ∈ Ioc (0 : ℝ) 1, ∀ n : ℕ, node a r n ≤ b →
      ∀ x ∈ S, ‖fderiv ℝ (euler V F a r n) x‖ ≤ B := by
  obtain ⟨B, hB, h⟩ := c.lift.compact_bound (hS.prod (isCompact_closedBall (0 : E) 1))
  refine ⟨B, hB, fun r hr n hn x hx => ContinuousLinearMap.opNorm_le_of_unit_norm hB.le ?_⟩
  intro v hv
  have hb := h r hr n hn (x, v) ⟨hx, by simpa [mem_closedBall] using hv.le⟩
  rw [← c.euler_lift r n hn] at hb
  exact (Real.norm_eq_abs _).trans_le hb

omit [FiniteDimensional ℝ E] in
/-- Bound on the second derivative at points and directions in compact sets. -/
theorem compact_second (c : Controlled a b V F) {S T : Set E}
    (hS : IsCompact S) (hT : IsCompact T) :
    ∃ B : ℝ, 0 < B ∧ ∀ r ∈ Ioc (0 : ℝ) 1, ∀ n : ℕ, node a r n ≤ b →
      ∀ x ∈ S, ∀ v ∈ T, |second (euler V F a r n) x v| ≤ B := by
  obtain ⟨B, hB, h⟩ := c.lift.lift.compact_bound
    ((hS.prod hT).prod (hT.prod (isCompact_singleton (x := (0 : E)))))
  refine ⟨B, hB, fun r hr n hn x hx v hv => ?_⟩
  have hb := h r hr n hn ((x, v), (v, 0)) ⟨⟨hx, hv⟩, hv, rfl⟩
  rw [← c.lift.euler_lift r n hn, ← c.euler_lift r n hn] at hb
  rw [← liftSource_twice (fun _ => euler V F a r n) 0 (c.euler_smooth r n hn)]
  exact hb

end Controlled
end Landau.Linear
