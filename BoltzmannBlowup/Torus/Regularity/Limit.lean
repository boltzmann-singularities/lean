module

public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Smooth limits of iterates (§3.3, abstract part)

The convergence argument of §3.3 (`sec:reg`) ends with factorial bounds for the
differences of the phase derivatives of consecutive iterates on compact
subsets of `[0,S] × ℝ⁶`, `S < 1`. This file turns such bounds into the
regularity of the limit:

* `contDiff_of_tendstoLocallyUniformly_iteratedFDeriv`: if all Fréchet
  derivatives of order `≤ N` of a sequence of `C^N` functions converge
  locally uniformly and the functions converge pointwise, then the limit is
  `C^N` and its derivatives are the limits of the derivatives.
* `tendstoUniformlyOn_of_factorial`: factorial bounds on consecutive
  differences give uniform convergence of a sequence starting at zero.
* `slab_limit_regular`: the combination on the pre-focus slab
  `[0,1) × E`, with joint continuity of the limit derivatives.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace BoltzmannBlowup.Torus

/-- A locally uniform limit of `C^N` functions whose derivatives up to order
`N` converge locally uniformly is `C^N`, with the limits as derivatives. -/
theorem contDiff_of_tendstoLocallyUniformly_iteratedFDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {f : ℕ → E → ℝ} {g : E → ℝ} {G : E → FormalMultilinearSeries ℝ E ℝ}
    (hf : ∀ n, ContDiff ℝ N (f n))
    (hG : ∀ m ≤ N, TendstoLocallyUniformly (fun n x => iteratedFDeriv ℝ m (f n) x)
      (fun x => G x m) atTop)
    (hg : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    ContDiff ℝ N g ∧ ∀ m ≤ N, ∀ x, iteratedFDeriv ℝ m g x = G x m := by
  have hT : HasFTaylorSeriesUpTo (N : ℕ∞) g G := by
    refine ⟨fun x => ?_, fun m hm x => ?_, fun m hm => ?_⟩
    · have h0 := (tendstoLocallyUniformlyOn_univ.mpr (hG 0 (Nat.zero_le _))).tendsto_at
        (mem_univ x)
      have hc : Continuous (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) ℝ =>
          A.curry0) := (continuousMultilinearCurryFin0 ℝ E ℝ).continuous
      have h1 := (hc.tendsto _).comp h0
      have h2 : (fun n => (iteratedFDeriv ℝ 0 (f n) x).curry0) = fun n => f n x := by
        funext n
        simp [ContinuousMultilinearMap.curry0_apply]
      rw [Function.comp_def, h2] at h1
      exact tendsto_nhds_unique h1 (hg x)
    · have hm' : m < N := by exact_mod_cast hm
      have hcur : UniformContinuous (fun A : ContinuousMultilinearMap ℝ
          (fun _ : Fin (m + 1) => E) ℝ => A.curryLeft) :=
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) ℝ).isometry.uniformContinuous
      have hL := hcur.comp_tendstoLocallyUniformly (hG (m + 1) hm')
      refine hasFDerivAt_of_tendstoLocallyUniformlyOn (f := fun n y => iteratedFDeriv ℝ m (f n) y)
        (f' := fun n y => (iteratedFDeriv ℝ (m + 1) (f n) y).curryLeft) isOpen_univ
        (tendstoLocallyUniformlyOn_univ.mpr hL) (fun n y _ => ?_) (fun y _ =>
          (tendstoLocallyUniformlyOn_univ.mpr (hG m hm'.le)).tendsto_at (mem_univ y)) (mem_univ x)
      have h := ((contDiff_iff_ftaylorSeries.mp (hf n)).fderiv m (by exact_mod_cast hm') y)
      exact h
    · have hm' : m ≤ N := by exact_mod_cast hm
      exact (hG m hm').continuous (Frequently.of_forall fun n =>
        (hf n).continuous_iteratedFDeriv (by exact_mod_cast hm'))
  exact ⟨hT.contDiff, fun m hm x => (hT.eq_iteratedFDeriv (by exact_mod_cast hm) x).symm⟩

/-- Factorial bounds for consecutive differences of a sequence starting at
zero give uniform convergence to the telescoping series. -/
theorem tendstoUniformlyOn_of_factorial {β F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    {u : ℕ → β → F} {s : Set β} {C : ℝ} (h0 : ∀ x, u 0 x = 0)
    (h : ∀ n, ∀ x ∈ s, ‖u (n + 1) x - u n x‖ ≤ C ^ (n + 1) / n.factorial) :
    TendstoUniformlyOn u (fun x => ∑' n, (u (n + 1) x - u n x)) atTop s := by
  have hs : Summable (fun n : ℕ => C ^ (n + 1) / n.factorial) := by
    have := (Real.summable_pow_div_factorial C).mul_left C
    refine this.congr fun n => ?_
    rw [pow_succ]; ring
  have ht := tendstoUniformlyOn_tsum_nat hs (f := fun n x => u (n + 1) x - u n x) h
  refine ht.congr (Eventually.of_forall fun N x _ => ?_)
  simp only
  rw [Finset.sum_range_sub (fun n => u n x), h0, sub_zero]

/-- The regularity of the limit on the pre-focus slab `[0,1) × E`: smooth
iterates with jointly continuous derivatives, factorial bounds for the
differences of their derivatives on `[0,S] × B_r`, and pointwise convergence
give a `C^N` limit with jointly continuous derivatives. -/
theorem slab_limit_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (F : ℕ → ℝ → E → ℝ) (f : ℝ → E → ℝ)
    (hsmooth : ∀ n, ∀ t ∈ Ico (0 : ℝ) 1, ContDiff ℝ N (F n t))
    (hcont : ∀ n, ∀ j ≤ N, ContinuousOn
      (fun p : ℝ × E => iteratedFDeriv ℝ j (F n p.1) p.2) (Ico 0 1 ×ˢ univ))
    (hzero : ∀ t z, F 0 t z = 0)
    (hfact : ∀ S < 1, ∀ r : ℝ, ∃ C : ℝ, ∀ n, ∀ j ≤ N, ∀ t ∈ Icc 0 S, ∀ z : E, ‖z‖ ≤ r →
      ‖iteratedFDeriv ℝ j (F (n + 1) t) z - iteratedFDeriv ℝ j (F n t) z‖ ≤
        C ^ (n + 1) / n.factorial)
    (hlim : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z, Tendsto (fun n => F n t z) atTop (𝓝 (f t z))) :
    (∀ t ∈ Ico (0 : ℝ) 1, ContDiff ℝ N (f t)) ∧
    ∀ j ≤ N, ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ j (f p.1) p.2)
      (Ico 0 1 ×ˢ univ) := by
  -- the limits of the derivatives
  let G : ℝ × E → FormalMultilinearSeries ℝ E ℝ := fun p m =>
    ∑' n, (iteratedFDeriv ℝ m (F (n + 1) p.1) p.2 - iteratedFDeriv ℝ m (F n p.1) p.2)
  have hF0 (m : ℕ) (p : ℝ × E) : iteratedFDeriv ℝ m (F 0 p.1) p.2 = 0 := by
    have : F 0 p.1 = fun _ => 0 := funext (hzero p.1)
    rw [this]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · ext v; simp
    · rw [iteratedFDeriv_const_of_ne hm.ne']; rfl
  have hunif (j : ℕ) (hj : j ≤ N) (S : ℝ) (hS : S < 1) (r : ℝ) :
      TendstoUniformlyOn (fun n (p : ℝ × E) => iteratedFDeriv ℝ j (F n p.1) p.2)
        (fun p => G p j) atTop (Icc 0 S ×ˢ Metric.closedBall 0 r) := by
    obtain ⟨C, hC⟩ := hfact S hS r
    exact tendstoUniformlyOn_of_factorial (u := fun n (p : ℝ × E) =>
      iteratedFDeriv ℝ j (F n p.1) p.2) (fun p => hF0 j p)
      (fun n p hp => hC n j hj p.1 hp.1 p.2 (mem_closedBall_zero_iff.mp hp.2))
  -- locally uniform convergence on the slab
  have hloc (j : ℕ) (hj : j ≤ N) :
      TendstoLocallyUniformlyOn (fun n (p : ℝ × E) => iteratedFDeriv ℝ j (F n p.1) p.2)
        (fun p => G p j) atTop (Ico 0 1 ×ˢ univ) := by
    refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun p hp => ?_
    have hp1 : p.1 < 1 := hp.1.2
    refine ⟨Icc 0 ((1 + p.1) / 2) ×ˢ Metric.closedBall 0 (‖p.2‖ + 1), ?_,
      hunif j hj _ (by linarith) _⟩
    refine mem_nhdsWithin.mpr ⟨Iio ((1 + p.1) / 2) ×ˢ Metric.ball p.2 1,
      isOpen_Iio.prod Metric.isOpen_ball, ⟨by simp only [mem_Iio]; linarith,
        Metric.mem_ball_self one_pos⟩, ?_⟩
    rintro q ⟨⟨hq1, hq2⟩, hq3, -⟩
    refine ⟨⟨hq3.1, le_of_lt hq1⟩, ?_⟩
    rw [mem_closedBall_zero_iff]
    have := norm_le_norm_add_norm_sub' q.2 p.2
    rw [Metric.mem_ball, dist_eq_norm] at hq2
    linarith
  -- each time slice
  have hslice (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ContDiff ℝ N (f t) ∧ ∀ m ≤ N, ∀ z, iteratedFDeriv ℝ m (f t) z = G (t, z) m := by
    refine contDiff_of_tendstoLocallyUniformly_iteratedFDeriv (hsmooth · t ht)
      (fun m hm => ?_) (hlim t ht)
    refine tendstoLocallyUniformlyOn_univ.mp
      (tendstoLocallyUniformlyOn_of_forall_exists_nhds fun z _ => ?_)
    refine ⟨Metric.closedBall 0 (‖z‖ + 1), mem_nhdsWithin_of_mem_nhds
      (Metric.closedBall_mem_nhds_of_mem (by
        rw [mem_ball_zero_iff]; linarith)), ?_⟩
    have h := (hunif m hm t ht.2 (‖z‖ + 1)).comp (fun w : E => (t, w))
    refine h.mono fun w hw => ⟨⟨ht.1, le_rfl⟩, hw⟩
  refine ⟨fun t ht => (hslice t ht).1, fun j hj => ?_⟩
  have hc : ContinuousOn (fun p => G p j) (Ico 0 1 ×ˢ univ) :=
    (hloc j hj).continuousOn (Frequently.of_forall fun n => hcont n j hj)
  refine hc.congr fun p hp => ?_
  exact (hslice p.1 hp.1).2 j hj p.2

end BoltzmannBlowup.Torus
