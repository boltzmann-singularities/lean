module

public import BoltzmannBlowup.Fluid.Pulse.CurrentLimit
public import BoltzmannBlowup.Fluid.Pulse.ErrorCurrent
public import BoltzmannBlowup.Fluid.Pulse.MomentSums

/-!
# Matching the prescribed current

The diagonally chosen free pulse satisfies `eq:free`. All temporal
cutoffs are kept until after the spatial limit. This proves membership
in X for every earlier time, including those when the partition of
unity is incomplete.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {ε T t d a : ℝ} {u : Field} {S : Packets} {N : ℕ}

/-- At each earlier time the dyadic cutoff sums eventually stabilise. -/
theorem eventually_χ_sum (ht : t < T) (N : ℕ) :
    ∃ a : ℝ, ∀ᶠ J in atTop, ∑ k ∈ Finset.range J, χ (clock T t (N+k)) = a := by
  let f (k : ℕ) := Real.smoothTransition (clock T t (N+k)-3/2)
  have hf (k : ℕ) : χ (clock T t (N+k)) = f (k+1) - f k := by
    rw [χ, show f (k+1) = _ by unfold f; rw [← Nat.add_assoc, clock_succ]]
  have hs : Tendsto (fun J => clock T t (N+J)) atTop atTop :=
    ((tendsto_sc (by norm_num : (0:ℝ) < 2)).atTop_mul_const
      (sub_pos.mpr ht)).comp (tendsto_atTop_mono (fun J => Nat.le_add_left J N) tendsto_id)
  refine ⟨1 - f 0,?_⟩
  filter_upwards [hs.eventually (eventually_ge_atTop 3)] with J hJ
  simp only [hf]
  rw [Finset.sum_range_sub f,show f J = 1 from Real.smoothTransition.one_of_one_le (by linarith)]

private theorem error_limit (hN : ReadyFrom S N) (hε : 0 < ε) (ht : t < T)
    (hu : Profile T u) (hr : ∀ n ≥ N, sc n (-1) ∈ scaleRange T)
    (hχ : ∀ᶠ J in atTop, ∑ k ∈ Finset.range J, χ (clock T t (N+k)) = a)
    (d : ℝ) :
    MemX (a • u t) ∧ ∀ x, ∀ᶠ J in atTop,
      (∑ k ∈ Finset.range J, currentError ε T S u d t (N+k)) =ᶠ[𝓝 x]
      current ε (pulse ε T S d N) t - a • u t := by
  constructor
  · obtain ⟨J,hJ⟩ := hχ.exists
    rw [← hJ,Finset.sum_smul]
    exact (xNorm_partial (fun k => χ (clock T t (N+k)) • u t)
      (fun k => profile_piece hu (hr _ (Nat.le_add_right _ _)) t) J).1
  intro x
  filter_upwards [hχ,eventually_current_cut hε ht S d N x] with J hJ hj
  unfold currentError
  rw [Finset.sum_sub_distrib,← Finset.sum_smul,hJ,← hN.current_cut hε]
  exact hj.sub EventuallyEq.rfl

private theorem error_mem (hN : ReadyFrom S N) (hε : 0 < ε) (ht : t < T)
    (hu : Profile T u) (hr : ∀ n ≥ N, sc n (-1) ∈ scaleRange T)
    {C : ℝ} {f : ℕ → ℝ}
    (hf : ∀ n ≥ N, MemX (currentError ε T S u d t n) ∧
        Real.sqrt (ell T t) * xNorm (currentError ε T S u d t n) ≤ f n)
    (hb : ∀ᶠ J in atTop, ∑ k ∈ Finset.range J, f (N+k) ≤ C)
    (hχ : ∀ᶠ J in atTop, ∑ k ∈ Finset.range J, χ (clock T t (N+k)) = a) :
    MemX (current ε (pulse ε T S d N) t) ∧
    xNorm (rescale (ell T t) (current ε (pulse ε T S d N) t - a • u t)) ≤ 4*C := by
  obtain ⟨hm,he⟩ := error_limit hN hε ht hu hr hχ d
  obtain ⟨hm',hb'⟩ := xNorm_series
    (f := fun k => currentError ε T S u d t (N+k)) (a := fun k => f (N+k))
    (Real.sqrt_pos.mpr (ell_pos ht)) (fun k => hf _ (Nat.le_add_right _ _)) he hb
  rw [xNorm_rescale hm' (ell_pos ht)]
  exact ⟨by simpa only [sub_add_cancel] using hm'.add hm,hb'⟩

/-- Membership and matching for the full incoming pulse of `eq:free`. -/
theorem Tracks.matching (hS : Tracks T u S) (hε : 0 < ε) (hT : 0 < T)
    (hu : Profile T u) (hd : -(1:ℝ)/256 ≤ d) :
    ∀ᶠ N in atTop, (∀ t < T, MemX (current ε (pulse ε T S d N) t)) ∧
      Tendsto (fun t => xNorm
        (rescale (ell T t) (current ε (pulse ε T S d N) t - u t))) (𝓝[<] T) (𝓝 0) := by
  obtain ⟨e,A,B,he,hA,hB,h⟩ := hS.error hε hT hu hd
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h.and (eventually_scale hT))
  filter_upwards [S.ready_from,eventually_ge_atTop M] with N hN hn
  have hr : ∀ n ≥ N, sc n (-1) ∈ scaleRange T := fun n hk => (hM n (hn.trans hk)).2
  have hf (t : ℝ) (ht : t < T) (n : ℕ) (hk : N ≤ n) := (hM n (hn.trans hk)).1 t ht
  constructor
  · intro t ht
    obtain ⟨a,ha⟩ := eventually_χ_sum ht N
    obtain ⟨C,hc⟩ := currentCost_bounded ht N he hA hB
    exact (error_mem hN hε ht hu hr (f := currentCost T e A B t)
      (hf t ht) (Eventually.of_forall hc) ha).1
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [self_mem_nhdsWithin,χ_sum T N,
    currentCost_small T N he A hB (δ/8) (by positivity)] with t ht hχ hc
  have hh := (error_mem hN hε ht hu hr (f := currentCost T e A B t) (hf t ht) hc hχ).2
  rw [one_smul] at hh
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (xNorm_nonneg _)]
  exact hh.trans_lt (by linarith)

end BoltzmannBlowup.Fluid.Pulse
