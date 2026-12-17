module

public import Landau.Linear.Growth

/-!
# Consistency and equicontinuity of the linear approximation

In the construction for §3.1 (`eq:delay`), the error per unit time is
controlled by variation of the directional Hessians and the source.
`Controlled.time_lipschitz` bounds the increments for arbitrary pairs of
grid nodes. The same estimates applied after lifting also hold for the
directional derivatives in the enlarged space.
-/

@[expose] public section

noncomputable section
open Set Metric
open scoped ContDiff

namespace Landau.Linear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V : Fin 3 → ℝ → E → E} {F : ℝ → E → ℝ} {a b t r : ℝ}

/-- The local error divided by the time step is at most seven times the
common error in the source and the individual second derivatives. -/
theorem update_error {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (x : E) (hr : 0 ≤ r)
    {C G : ℝ} {A : Fin 3 → ℝ} (hC : 0 ≤ C) (hF : |F t x - G| ≤ C)
    (hV : ∀ i, ∀ s : ℝ, |s| ≤ r →
      |second u (x + s • V i t x) (V i t x) - A i| ≤ C) :
    |update V F t r u x - u x - dt r * ((∑ i, A i) + G)| ≤ 7 * C * dt r := by
  let Q (i : Fin 3) :=
    u (x + r • V i t x) + u (x + (-r) • V i t x) - 2 * u x - r ^ 2 * A i
  have h (i : Fin 3) : |Q i| ≤ 2 * C * r ^ 2 :=
    central_error hu _ _ hr hC (hV i)
  have ht : 0 ≤ dt r := by unfold dt; positivity
  have he : |dt r * (F t x - G)| ≤ dt r * C :=
    (abs_mul _ _).trans_le (by rw [abs_of_nonneg ht]; exact mul_le_mul_of_nonneg_left hF ht)
  have hid : update V F t r u x - u x - dt r * ((∑ i, A i) + G) =
      1 / 6 * (∑ i, Q i) + dt r * (F t x - G) := by
    simp only [update, Q, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum, dt]
    ring
  rw [hid]
  exact (abs_add_le _ _).trans ((add_le_add (average_le h) he).trans_eq (by unfold dt; ring))

namespace Controlled

variable [FiniteDimensional ℝ E]

/-- Lipschitz control on unit balls, locally uniform in time and
independent of the grid spacing. -/
theorem space_lipschitz (c : Controlled a b V F) (x : E) :
    ∃ B : ℝ, 0 < B ∧ ∀ r ∈ Ioc (0 : ℝ) 1, ∀ n : ℕ, node a r n ≤ b →
      ∀ y, ‖y - x‖ ≤ 1 →
        |euler V F a r n y - euler V F a r n x| ≤ B * ‖y - x‖ := by
  obtain ⟨B, hB, h⟩ := c.compact_fderiv (isCompact_closedBall x 1)
  refine ⟨B, hB, fun r hr n hn y hy => ?_⟩
  have hd := (c.euler_smooth _ _ hn).differentiable (by simp)
  have hl := (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) (h r hr n hn) (mem_closedBall_self zero_le_one)
    (show y ∈ closedBall x 1 by rw [mem_closedBall, dist_eq_norm]; exact hy)
  exact (Real.norm_eq_abs _).symm.trans_le hl

/-- Time increments of the scheme at a fixed spatial point have a
bound proportional to one time step. -/
theorem increment (c : Controlled a b V F) (x : E) :
    ∃ B : ℝ, 0 < B ∧ ∀ r ∈ Ioc (0 : ℝ) 1, ∀ n : ℕ, node a r n ≤ b →
      |euler V F a r (n + 1) x - euler V F a r n x| ≤ B * dt r := by
  have hv (i : Fin 3) : ContinuousOn (fun t => V i t x) (Icc a b) :=
    (c.fields i).continuousOn.comp (f := fun t => (t, x)) (by fun_prop)
      (fun _ ht => ⟨ht, trivial⟩)
  obtain ⟨D, hD, hd⟩ := bound_columns isCompact_Icc hv
  obtain ⟨B, hB, hb⟩ := c.compact_second (isCompact_closedBall x D) (isCompact_closedBall 0 D)
  have hf : ContinuousOn (fun t => F t x) (Icc a b) :=
    c.source.continuousOn.comp (f := fun t => (t, x)) (by fun_prop)
      (fun _ ht => ⟨ht, trivial⟩)
  obtain ⟨A, ha⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let C := max B A
  have hC : 0 < C := hB.trans_le (le_max_left _ _)
  refine ⟨7 * C, by positivity, fun r hr n hn => ?_⟩
  have hF : |F (node a r n) x - 0| ≤ C := by
    rw [sub_zero, ← Real.norm_eq_abs]
    exact (ha _ (node_mem hn)).trans (le_max_right _ _)
  have hV (i : Fin 3) (s : ℝ) (hs : |s| ≤ r) :
      |second (euler V F a r n) (x + s • V i (node a r n) x) (V i (node a r n) x) - 0| ≤ C := by
    have h₁ := hd i _ (node_mem hn)
    rw [sub_zero]
    refine le_trans (hb r hr n hn _ ?_ _ ?_) (le_max_left _ _)
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hs.trans hr.2)).trans h₁
    · rwa [mem_closedBall, dist_zero_right]
  have he := update_error (V := V) (A := fun _ => 0) (c.euler_smooth _ _ hn) x hr.1.le hC.le hF hV
  simpa only [euler, Finset.sum_const_zero, add_zero, mul_zero, sub_zero] using he

/-- At each fixed point the approximations are Lipschitz in the node
time, uniformly in the time step. -/
theorem time_lipschitz (c : Controlled a b V F) (x : E) :
    ∃ B : ℝ, 0 < B ∧ ∀ r ∈ Ioc (0 : ℝ) 1, ∀ n m : ℕ, node a r n ≤ b → node a r m ≤ b →
      |euler V F a r n x - euler V F a r m x| ≤ B * |node a r n - node a r m| := by
  obtain ⟨B, hB, h⟩ := c.increment x
  refine ⟨B, hB, fun r hr n m hn hm => ?_⟩
  have he (k : ℕ) (hk : node a r k ∈ uIcc (node a r m) (node a r n)) :
      |euler V F a r (k + 1) x - euler V F a r k x - dt r * 0| ≤ B * dt r := by
    rw [mul_zero, sub_zero]
    exact h r hr k (uIcc_subset_Icc (node_mem hm) (node_mem hn) hk).2
  simpa only [mul_zero, sub_zero] using
    (grid_error (u := fun k => euler V F a r k x) a r n m he)

end Controlled
end Landau.Linear
