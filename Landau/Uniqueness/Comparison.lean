module

public import Landau.Uniqueness.Contact

/-!
# Uniqueness in the class bounded by the focusing profile

Section 4.1, uniqueness in Theorem 1. We iterate a contraction on the
whole compact time slab with the weight exp(Ct). The estimate for A[h]
uses only nonnegativity and the profile bound on h, which together
imply absolute convergence. Its velocity derivatives enter only in the
maximum principle. This gives the stated comparison class with a material
derivative along the characteristics of the free equation.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
namespace Landau

namespace Uniqueness.Slab

variable {ε T A N : ℝ} {h f : Gas} (S : Slab ε T A h f)

include S

/-- The unsigned error is dominated by the same envelope as the solutions. -/
theorem abs_sub_le (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x v : Vel) :
    |h t x v - f t x v| ≤ A * profile t x v := by
  have hh := S.left.nonneg _ (before S.time ht) x v
  have hf := S.right.nonneg _ (before S.time ht) x v
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hf).trans (S.left_le _ ht x v),
    (sub_le_self _ hh).trans (S.right_le _ ht x v)⟩

/-- Assuming an envelope twice the target height, either signed
difference is dominated by the target. -/
theorem signed_bound (hN : 0 < N)
    (hd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x v,
      |h t x v - f t x v| ≤ 2 * barrier A N t * profile t x v)
    (σ : ℝ) (hσ : |σ| = 1) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x v,
      σ * (h t x v - f t x v) ≤ barrier A N t * profile t x v := by
  have hi (q : Phase) : test h f σ A N 0 q ≤ 0 := by
    rw [test, S.left.datum_eq, S.right.datum_eq, sub_self, mul_zero, zero_sub]
    exact neg_nonpos.mpr (mul_pos (barrier_pos A hN 0) (P_pos _ _)).le
  have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (q : Phase) :
      test h f σ A N t q ≤ A * P q.1 q.2 := by
    refine (sub_le_self _ (mul_pos (barrier_pos A hN t) (P_pos _ _)).le).trans
      ((le_abs_self _).trans ?_)
    rw [abs_mul, hσ, one_mul]
    simpa only [profile_position] using S.abs_sub_le t ht (position t q) q.2
  have hu' : ∀ t ∈ Icc (0 : ℝ) T, ∀ q, test h f σ A N t q ≤ 0 := by
    refine compare_decay (S.continuous_test σ N) hi S.pos.le hu ?_
    intro t ht q hmax
    have ht' : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
    refine ⟨_, S.test_deriv_interior ht σ N q, sub_neg.mpr ?_⟩
    rw [← profile_position t q]
    refine S.collision_lt ht' (barrier_pos A hN _) hσ (hd _ ht' _) ?_
    intro w
    rw [← test_eq, ← test_eq, position, sub_add_cancel, Prod.mk.eta]
    exact hmax _
  intro t ht x v
  exact sub_nonpos.mp ((test_eq h f σ A N t x v) ▸ hu' _ ht (x + (1 - t) • v, v))

/-- Halve the initial multiplier without shortening the slab. -/
theorem halve (hN : 0 < N)
    (hd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x v,
      |h t x v - f t x v| ≤ barrier A N t * profile t x v) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x v,
      |h t x v - f t x v| ≤ barrier A (N / 2) t * profile t x v := by
  have hu := S.signed_bound (half_pos hN) (fun t ht x v =>
    (hd _ ht x v).trans_eq (by unfold barrier; ring))
  intro t ht x v
  apply abs_le.mpr
  constructor
  · linarith only [hu (-1) (by simp) t ht x v]
  · simpa using hu 1 (by simp) t ht x v

/-- Iteration gives equality throughout the slab. -/
theorem eq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x v : Vel) : h t x v = f t x v := by
  have bound (n : ℕ) : ∀ r ∈ Icc (0 : ℝ) T, ∀ z w,
      |h r z w - f r z w| ≤ barrier A (A * (1 / 2) ^ n) r * profile r z w := by
    induction n with
    | zero =>
      intro r hr z w
      rw [pow_zero, mul_one, barrier]
      exact (S.abs_sub_le _ hr z w).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right S.pos.le
          (Real.one_le_exp_iff.mpr (mul_nonneg (exponent_pos S.pos).le hr.1)))
          (profile_pos r z w).le)
    | succ n ih =>
      have ha := S.pos
      rw [show A * (1 / 2) ^ (n + 1) = A * (1 / 2) ^ n / 2 by ring]
      exact S.halve (by positivity) ih
  have hlim : Tendsto (fun n : ℕ => barrier A (A * (1 / 2) ^ n) t * profile t x v)
      atTop (𝓝 0) := by
    have he := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa only [barrier, mul_zero, zero_mul] using
      ((he.const_mul A).mul_const (Real.exp (exponent A * t))).mul_const (profile t x v)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto hlim
    (Eventually.of_forall fun n => bound n t ht x v)))

/-- After comparison, the material derivative of the test also holds
at the initial endpoint, where the two densities agree on the slab. -/
theorem test_deriv {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (σ N : ℝ) (q : Phase) :
    HasDerivWithinAt (fun r => test h f σ A N r q)
      (σ * (collision (h t (position t q)) q.2 - collision (f t (position t q)) q.2) -
        exponent A * barrier A N t * P q.1 q.2) (Icc 0 T) t := by
  have he (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) : h r = f r :=
    funext fun x => funext (S.eq r hr x)
  rw [he _ ht, sub_self, mul_zero, zero_sub]
  refine (((barrier_deriv A N t).mul_const (P q.1 q.2)).neg.hasDerivWithinAt).congr
    (fun r hr => ?_) ?_
  · simp [test, he r hr]
  · simp [test, he _ ht]

end Uniqueness.Slab

/-- Uniqueness holds with only continuity up to the initial datum.
The characteristic equation need only hold for strictly positive times. -/
theorem Controlled.unique_interior {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}
    (hg : Controlled ε C g) : UniqueInterior ε (physical ε g) := by
  intro h hh t ht x v
  obtain ⟨A, hA⟩ := Uniqueness.slab_exists_interior hg hh ht
  exact hA.eq t ⟨ht.1, le_rfl⟩ x v

/-- The physical solution of §3 is unique among nonnegative classical
solutions bounded by a slab-dependent multiple of the free profile. -/
theorem Controlled.unique {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g) :
    UniqueBeforeFocus ε (physical ε g) :=
  hg.unique_interior.beforeFocus

end Landau
