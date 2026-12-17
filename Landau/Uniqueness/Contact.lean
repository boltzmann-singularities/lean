module

public import Landau.Uniqueness.Collision

/-!
# Contact in moving coordinates

In §4.1 the comparison can be made before dividing by the profile.
A positive violation is attained on a compact set, because P tends
to zero in the moving variables. At contact the material derivative
is the ordinary time derivative with (y,v) fixed, while the spatial
test varies v at fixed physical position.
-/

@[expose] public section
noncomputable section

open Set Metric
namespace Landau.Uniqueness

variable {ε T A t σ N : ℝ} {h f : Gas}

/-- A nonpositive initial value, a uniform vanishing upper envelope, and
a strictly negative time derivative at all possible maxima suffice for
comparison on an unbounded slab. -/
theorem compare_decay {u : ℝ → Phase → ℝ}
    (hc : ContinuousOn (fun p : ℝ × Phase => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hi : ∀ q, u 0 q ≤ 0) (hA : 0 ≤ A)
    (hu : ∀ t ∈ Icc (0 : ℝ) T, ∀ q, u t q ≤ A * P q.1 q.2)
    (hd : ∀ t ∈ Ioc (0 : ℝ) T, ∀ q, (∀ p, u t p ≤ u t q) →
      ∃ d, HasDerivWithinAt (fun r => u r q) d (Icc 0 T) t ∧ d < 0) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ q, u t q ≤ 0 := by
  by_contra! hbad
  obtain ⟨t₀, ht₀, q₀, hpos⟩ := hbad
  let δ := u t₀ q₀
  have ho (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) (q : Phase) (hq : q ∉ closedBall 0 (A / δ)) :
      u r q - δ < 0 := by
    rw [mem_closedBall, dist_zero_right, not_le, div_lt_iff₀ hpos] at hq
    have h : ‖q‖ * u r q ≤ A := calc
      _ ≤ ‖q‖ * (A * P q.1 q.2) := mul_le_mul_of_nonneg_left (hu r hr q) (norm_nonneg _)
      _ = A * (‖q‖ * P q.1 q.2) := mul_left_comm _ _ _
      _ ≤ A := mul_le_of_le_one_right hA (norm_mul_P_le_one q)
    exact sub_neg.mpr (lt_of_mul_lt_mul_left (h.trans_lt hq) (norm_nonneg _))
  obtain ⟨t, ht, q, he, hpre⟩ := Bernstein.exists_first_contact
    (u := fun r p => u r p - δ) (isCompact_closedBall 0 (A / δ))
    (hc.sub continuousOn_const) (fun p => sub_neg.mpr ((hi p).trans_lt hpos)) ho
    ⟨t₀, ht₀, q₀, le_of_eq (sub_self δ).symm⟩
  have hmax (r : ℝ) (hr : r ∈ Icc (0 : ℝ) t) (p : Phase) : u r p ≤ u t q :=
    sub_le_sub_iff_right δ |>.mp ((hpre r hr p).trans_eq he.symm)
  obtain ⟨d, hdt, hneg⟩ := hd t ht q (hmax t ⟨ht.1.le, le_rfl⟩)
  exact hneg.not_ge (Bernstein.derivative_nonneg_at_contact ht (fun r hr => hmax r hr q) hdt)

/-- Exponentially weighted comparison amplitude. -/
def barrier (A N t : ℝ) : ℝ := N * Real.exp (exponent A * t)

/-- Its sign is the sign of the initial height. -/
theorem barrier_pos (A : ℝ) (hN : 0 < N) (t : ℝ) : 0 < barrier A N t :=
  mul_pos hN (Real.exp_pos _)

/-- Time derivative of the barrier amplitude. -/
theorem barrier_deriv (A N t : ℝ) :
    HasDerivAt (barrier A N) (exponent A * barrier A N t) t := by
  have hd := (((hasDerivAt_id' t).const_mul (exponent A)).exp).const_mul N
  rw [show exponent A * barrier A N t = N * (Real.exp (exponent A * t) * (exponent A * 1))
    by unfold barrier; ring]
  exact hd

/-- Physical position of the fixed moving point q at time t. -/
def position (t : ℝ) (q : Phase) : Vel := q.1 - (1 - t) • q.2

/-- The free line through the moving point. -/
theorem position_eq (t : ℝ) (q : Phase) :
    position t q = (q.1 - q.2) + t • q.2 := by
  rw [position, sub_smul, one_smul]
  abel

/-- Restriction to a characteristic, with exactly the regularity in the
uniqueness class. -/
theorem along (hf : LandauEquation f) (hT : T ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) T) (q : Phase) :
    HasDerivWithinAt (fun r => f r (position r q) q.2)
      (collision (f t (position t q)) q.2) (Icc 0 T) t := by
  simp only [position_eq]
  exact (hf.2 _ (before hT ht) (q.1 - q.2) q.2).mono (fun _ hr => before hT hr)

/-- Test both signs of the discrepancy against the same barrier. -/
def test (h f : Gas) (σ A N t : ℝ) (q : Phase) : ℝ :=
  σ * (h t (position t q) q.2 - f t (position t q) q.2) - barrier A N t * P q.1 q.2

/-- At fixed physical position the weight is precisely the profile used
in the collision test. -/
theorem test_eq (h f : Gas) (σ A N t : ℝ) (x v : Vel) :
    test h f σ A N t (x + (1 - t) • v, v) =
      σ * (h t x v - f t x v) - barrier A N t * profile t x v := by
  simp [test, position, profile]

/-- Multiplying back by the profile cancels the change of position. -/
theorem profile_position (t : ℝ) (q : Phase) : profile t (position t q) q.2 = P q.1 q.2 := by
  simp [position, profile]

namespace Slab

variable (S : Slab ε T A h f)
include S

/-- Joint continuity of the comparison function up to the endpoints. -/
theorem continuous_test (σ N : ℝ) : ContinuousOn
    (fun p : ℝ × Phase => test h f σ A N p.1 p.2) (Icc 0 T ×ˢ univ) := by
  have hc (F : Gas) (hf : CompetitorInterior ε F) :
      ContinuousOn (fun p : ℝ × Phase => F p.1 (position p.1 p.2) p.2.2)
        (Icc 0 T ×ˢ univ) :=
    (hf.continuous _ S.time).comp
      (f := fun p : ℝ × Phase => (p.1, (position p.1 p.2, p.2.2)))
      (by unfold position; fun_prop) (fun _ hp => ⟨hp.1, trivial⟩)
  exact (continuousOn_const.mul ((hc h S.left).sub (hc f S.right.toInterior))).sub
    ((show ContinuousOn (fun p : ℝ × Phase => barrier A N p.1) (Icc 0 T ×ˢ univ) by
      unfold barrier
      fun_prop).mul (continuous_P.comp continuous_snd).continuousOn)

/-- Only positive contact times require the material derivative of the test. -/
theorem test_deriv_interior (ht : t ∈ Ioc (0 : ℝ) T) (σ N : ℝ) (q : Phase) :
    HasDerivWithinAt (fun r => test h f σ A N r q)
      (σ * (collision (h t (position t q)) q.2 - collision (f t (position t q)) q.2) -
        exponent A * barrier A N t * P q.1 q.2) (Icc 0 T) t := by
  have hl := S.left.equation t ⟨ht.1, ht.2.trans_lt S.time.2⟩ (q.1 - q.2) q.2
  simp only [← position_eq] at hl
  have hr := along S.right.equation S.time (Ioc_subset_Icc_self ht) q
  exact ((hl.hasDerivWithinAt.sub hr).const_mul σ).sub
    ((barrier_deriv A N t).mul_const _).hasDerivWithinAt

end Slab
end Landau.Uniqueness
