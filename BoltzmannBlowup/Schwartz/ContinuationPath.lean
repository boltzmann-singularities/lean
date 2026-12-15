module

public import BoltzmannBlowup.Schwartz.ContinuationPeak

/-!
# Classical solutions valued in the Schwartz space

In the last paragraph of `rem:schwartz` the solutions remain Schwartz
on compact time intervals before the singularity in `eq:sing`. The
constructor `ClassicalBeforeFocus.of_schwartz` uses a continuous path
in Mathlib's Schwartz space. It derives the compact-time decay, joint
continuity and absolute convergence of the two integrals in (1.1).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup

/-- Each Schwartz phase slice gives two absolutely convergent collision
integrals for every admissible kernel and every incoming velocity. -/
theorem schwartz_collision_integrable (k : Kernel) {a : Vel → Vel → ℝ}
    {g : SchwartzMap (Vel × Vel) ℝ} (hg : ∀ z, g z = a z.1 z.2) (x v : Vel) :
    Integrable (gainTerm k (a x) (a x) v) collisionMeasure ∧
    Integrable (fun w => ‖v - w‖ ^ k.γ * a x w) := by
  obtain ⟨C,hC,h⟩ := Interpolation.polynomial_bound k g 0 4 (le_refl (0 : ℝ))
  have hb (w : Vel) : |a x w| * bracket w ^ 4 ≤ C * profile k w := by
    have hi := h (x,w) (x,w) (Metric.mem_closedBall_self le_rfl)
    rwa [norm_iteratedFDeriv_zero,hg,Real.norm_eq_abs] at hi
  have hb' (w : Vel) : |a x w| ≤ C * profile k w :=
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (Regular.bracket_one w))).trans (hb w)
  have hc : Continuous (a x) :=
    (g.continuous.comp (continuous_const.prodMk continuous_id)).congr (fun w => hg (x,w))
  have hm := hc.measurable
  constructor
  · have hm' : Measurable (gainTerm k (a x) (a x) v) := by
      unfold gainTerm postV postW
      fun_prop
    refine ((static_gain_all k v).1.const_mul (C*C)).mono' hm'.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    have hp := Real.rpow_nonneg (norm_nonneg (v - z.1)) k.γ
    unfold gainTerm
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp,abs_mul,mul_left_comm (C*C)]
    apply mul_le_mul_of_nonneg_left _ hp
    rw [mul_mul_mul_comm C C]
    exact mul_le_mul (hb' _) (hb' _) (abs_nonneg _) ((abs_nonneg _).trans (hb' _))
  · have hm' : Measurable (fun w => ‖v - w‖ ^ k.γ * a x w) := by fun_prop
    refine (fourth_tail_integrable.const_mul (C * (1 + ‖v‖))).mono'
      hm'.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    have hp := Real.rpow_nonneg (norm_nonneg (v - w)) k.γ
    have hs := (speed_profile_shift k v w).trans
      (mul_le_of_le_one_right (by positivity) (profile_le_one _ _))
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp,mul_one_div,
      le_div_iff₀ (pow_pos (bracket_pos _) _),mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hb w) hp).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hs hC.le

/-- A nonnegative solution of (1.1) continuous in the Schwartz topology
on [0,1) satisfies all hypotheses of the continuation argument. -/
theorem ClassicalBeforeFocus.of_schwartz {k : Kernel} {f : Gas}
    {g : ℝ → SchwartzMap (Vel × Vel) ℝ} (hc : ContinuousOn g (Ico (0 : ℝ) 1))
    (hg : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z : Vel × Vel, g t z = f t z.1 z.2)
    (hn : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x v, 0 ≤ f t x v)
    (he : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y v, HasDerivAt
      (fun s => f s (y + s • v) v) (collisionRhs k f t (y + t • v) v) t) :
    ClassicalBeforeFocus k f := by
  refine ⟨hn,?_,rapid_of_schwartz_path hc hg,
    fun t ht => schwartz_collision_integrable k (hg t ⟨ht.1.le,ht.2⟩),he⟩
  have hfst : MapsTo Prod.fst (Ico (0 : ℝ) 1 ×ˢ (univ : Set (Vel × Vel))) (Ico 0 1) :=
    fun _ h => h.1
  have h := (SchwartzMap.toBoundedContinuousFunctionCLM ℝ (Vel × Vel) ℝ).continuous
      |>.comp_continuousOn (hc.comp continuousOn_fst hfst)
  exact (h.eval continuousOn_snd).congr (fun q hq => (hg q.1 hq.1 q.2).symm)

end BoltzmannBlowup
