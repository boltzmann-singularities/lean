module

public import BoltzmannBlowup.Fluid.GaussianPulse.Trace.Rates

/-!
# The outgoing side of the Gaussian focus

In Remark 3 of `sec:conclude` the solution continues through T.
At the spatial origin the positive kernel in `eq:pulse` is even
in the remaining time. The signed part is uniformly dominated on
both sides.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Trace

open Pulse Lift

variable {ε T U D d m : ℝ} {S : Packets} {n N : ℕ} {F H : Gas}

/-- Read a post-focus interval of length D in decreasing time. Thus
as s tends to D from the left, physical time tends to T from the right. -/
def backward (T D : ℝ) (F : Gas) : Gas := fun s => F (T+(D-s))

/-- The normalized positive kernel at the origin is even in the flight time. -/
theorem even_kernel (τ : ℝ) (n : ℕ) (w : Vel) :
    profileAt (-τ) n w = profileAt τ n w := by
  simp only [profileAt,center,ratio,neg_mul,neg_sq]

private theorem opposed_samples (hN : Tail.Controls S d N) (hε : 0 < ε)
    (hn : N ≤ n) (T D τ : ℝ) (v : Vel) :
    shell ε T S d n (T+τ) 0 v ≤ 4 * shell ε D S d n (D-τ) 0 v := by
  have hv := velocity_pos hε n
  let w := (velocity ε n)⁻¹ • v
  have hl := (sample_compare hN hε hn D 0 τ w).1
  have hu := (sample_compare hN hε hn T 0 (-τ) w).2
  have he : mainTerm ε d 0 (-τ) n w = mainTerm ε d 0 τ n w := by
    rw [mainTerm,mainTerm,even_kernel]
  rw [he] at hu
  have h : sample ε T S d 0 (-τ) n w ≤ 4 * sample ε D S d 0 τ n w := by
    linarith only [hl,hu]
  simp only [sample,weighted,w,smul_inv_smul₀ hv.ne',Real.rpow_zero,one_mul,
    sub_neg_eq_add] at h
  rw [mul_left_comm 4] at h
  exact (mul_le_mul_iff_right₀ (pow_pos hv 3)).mp h

private theorem opposed_series (hN : Tail.Controls S d N) (hε : 0 < ε)
    (T D τ : ℝ) (v : Vel) :
    series ε T S d N (T+τ) 0 v ≤ 4 * series ε D S d N (D-τ) 0 v := by
  have hs (T t : ℝ) : Summable (fun i => shell ε T S d (N+i) t 0 v) := by
    simpa only [weighted,Real.rpow_zero,one_mul] using point_summable hN hε T 0 t v
  have h := (hs T (T+τ)).tsum_le_tsum
    (fun i => opposed_samples hN hε (Nat.le_add_right N i) T D τ v)
    ((hs D (D-τ)).mul_left 4)
  simpa only [series,tsum_mul_left] using h

/-- At the centre, the post-focus tail and the incoming series with
remaining time D−s differ by at most a factor four in either direction. -/
theorem reflected (hN : Tail.Controls S d N) (hε : 0 < ε)
    (T D s : ℝ) (v : Vel) :
    backward T D (series ε T S d N) s 0 v ≤ 4 * series ε D S d N s 0 v ∧
    series ε D S d N s 0 v ≤ 4 * backward T D (series ε T S d N) s 0 v := by
  constructor
  · simpa only [backward,sub_sub_cancel] using opposed_series hN hε T D (D-s) v
  · simpa only [backward,sub_neg_eq_add,← sub_eq_add_neg D,sub_sub_cancel] using
      opposed_series hN hε D T (-(D-s)) v

private theorem free_joint (hN : Tail.Controls S d N) (hε : 0 < ε)
    (T D : ℝ) : Mild.Joint (Icc 0 D) (backward T D (series ε T S d N)) := by
  let X := fun q : ℝ × Phase => (freeX ε (-(T+(D-q.1))) q.2.1 q.2.2,q.2.2)
  have hx : Continuous X := by unfold X freeX;fun_prop
  have hs := (hN.valid.series_smooth hε T d 0).continuous
  refine (hs.comp hx).continuousOn.congr (fun q _ => ?_)
  exact series_free _ _ _ _ _ _ _ _

/-- All free moment laws also hold immediately after the focus, with
the same powers of the positive elapsed time. -/
theorem free_after (hN : Tail.Controls S d N) (hε : 0 < ε)
    (T : ℝ) (hD : 0 < D) (hm : 0 ≤ m) :
    OrderLaw D d m (backward T D (series ε T S d N)) := by
  have hh : Linked D m (series ε D S d N) (backward T D (series ε T S d N)) := by
    refine Linked.of_joint hD le_rfl (free_joint hN hε T D)
      (fun _ _ _ _ => hN.series_nonneg hε _ _ _ _)
      ⟨1/4,by norm_num,?_⟩ ⟨4,by norm_num,fun _ => 0,integrable_zero _ _ _,?_⟩
    · intro s _ v
      linarith only [(reflected hN hε T D s v).2]
    · intro s _ v
      rw [zero_add,weighted,weighted,mul_left_comm 4]
      exact mul_le_mul_of_nonneg_left (reflected hN hε T D s v).1
        (Real.rpow_nonneg (norm_nonneg _) _)
  exact hh.order hD (order_law hN hε D hm) (dominated hN hε D m)

end BoltzmannBlowup.Fluid.GaussianPulse.Trace
