module

public import Landau.Diffusion.Smooth
public import Landau.Construction.Cutoff
public import Landau.Data.Weights
public import Landau.Linear.Smooth
public import Landau.Bernstein.Leibniz

/-!
# Smooth coefficients on the delayed time slabs

The linear problem in §3.1, (3.3) (`eq:delay`), has a known input h.
Outside one compact ball the input is P. This suffices to bound the
weighted norms for each individual step, independently of the subsequent
uniform estimates. Differentiation under the integral and dominated
convergence give continuous spatial derivatives jointly in time and phase.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ContDiff

namespace Landau

variable {a b R : ℝ} {h : ℝ → Phase → ℝ}

/-- Turning a uniform compact perturbation into a uniform bound at each
fixed order. No quantitative control on the dependence on R is needed. -/
theorem slab_normBound (ha : 0 ≤ a) (hb : b < 1) (hs : Linear.SpatiallySmooth a b h)
    (ho : ∀ t ∈ Icc a b, ∀ q : Phase, R ≤ ‖q‖ → h t q = initial q) (k : ℕ) :
    ∃ N : ℝ, ∀ t ∈ Icc a b, NormBound k (1 - t) N (h t) := by
  let K := Metric.closedBall (0 : Phase) R
  have hK : IsCompact (Icc a b ×ˢ K) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hbound (n : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ q ∈ K,
      ‖iteratedFDeriv ℝ n (h t) q‖ ≤ M * P q.1 q.2 := by
    have hc : ContinuousOn (fun p : ℝ × Phase =>
        ‖iteratedFDeriv ℝ n (h p.1) p.2‖ / P p.2.1 p.2.2) (Icc a b ×ˢ K) :=
      ((hs.joint n).norm.mono (prod_mono_right (subset_univ _))).div
        (continuous_P.comp continuous_snd).continuousOn (fun _ _ => (P_pos _ _).ne')
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
    refine ⟨max 0 B, le_max_left _ _, fun t ht q hq => ?_⟩
    have h' := hB (t, q) ⟨ht, hq⟩
    exact (div_le_iff₀ (P_pos _ _)).mp
      ((le_abs_self _).trans (h'.trans (le_max_right _ _)))
  choose M hM hMN using hbound
  obtain ⟨C, _, hC⟩ := normBound_P k
  refine ⟨max C (∑ n ∈ Finset.range (k + 1), M n), ?_⟩
  intro t ht n hn I q
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (ht.2.trans hb.le), sub_le_self _ (ha.trans ht.1)⟩
  have hw := (weight_pos (wCount I) ht'.1 q.1 q.2).le
  by_cases hq : q ∈ K
  · refine (mixed_le_norm ht' I _ _).trans ((hMN n t ht q hq).trans ?_)
    have hsum := Finset.single_le_sum (f := M) (fun m _ => hM m)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    have hP : P q.1 q.2 ≤ weight (wCount I) (1 - t) q.1 q.2 :=
      le_mul_of_one_le_right (P_pos _ _).le (one_le_pow₀ (one_le_lam ht'.1 _ _))
    exact (mul_le_mul_of_nonneg_left hP (hM n)).trans
      (mul_le_mul_of_nonneg_right (hsum.trans (le_max_right _ _)) hw)
  · have he : h t =ᶠ[𝓝 q] initial := by
      filter_upwards [(show IsClosed K from Metric.isClosed_closedBall).isOpen_compl.mem_nhds hq]
        with p hp
      exact ho t ht p (le_of_not_ge (by simpa [K, Metric.mem_closedBall] using hp))
    rw [Bernstein.mixed_congr I _ he]
    exact (hC _ ht'.1 ht'.2 hn I q).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw)

/-- Joint continuity of the integrated Taylor coefficients. A bounded ball
around each base point provides an integrable majorant independent of time. -/
theorem slab_matrixSeries (ha : 0 ≤ a) (hb : b < 1) (hs : Linear.SpatiallySmooth a b h)
    {n : ℕ} {N : ℝ} (hn : ∀ t ∈ Icc a b, NormBound n (1 - t) N (h t)) (i j : Fin 3) :
    ContinuousOn (fun p : ℝ × Phase => ∫ u, matrixSeries (1 - p.1) (h p.1) i j p.2 u n)
      (Icc a b ×ˢ univ) := by
  rintro ⟨t, q⟩ hq
  let r := ‖q‖ + 1
  let U := Icc a b ×ˢ Metric.ball (0 : Phase) r
  let H := fun (p : ℝ × Phase) u => matrixSeries (1 - p.1) (h p.1) i j p.2 u n
  have hδ := sub_pos.mpr hb
  have hc : ContinuousOn (fun p => ∫ u, H p u) U := by
    refine continuousOn_of_dominated (F := H)
      (bound := fun u => (6 ^ n * ((1 - b)⁻¹ ^ n * localFactor (1 - b) r N n)) *
        coulombTail (1 - b) u)
      (fun p hp => aestronglyMeasurable_matrixSeries (hs.smooth _ hp.1) _ _ _ _ _)
      (fun p hp => .of_forall fun u => ?_)
      ((integrable_coulombTail hδ).const_mul _) (.of_forall fun u => ?_)
    · have ht : p.1 ∈ Icc a b := hp.1
      exact norm_matrixSeries_le
        ⟨sub_pos.mpr (ht.2.trans_lt hb), sub_le_self _ (ha.trans ht.1)⟩ hδ
        (sub_le_sub_left ht.2 1) (hn _ ht) i j
        (by simpa only [dist_zero_right] using (Metric.mem_ball.mp hp.2).le) u
    · have hmap : Continuous (fun p : ℝ × Phase => (p.1, shift (1 - p.1) p.2 u)) := by
        unfold shift
        fun_prop
      exact (continuousOn_const (c := K u i j)).smul
          ((hs.joint n).comp (s := U) hmap.continuousOn (fun _ hp => ⟨hp.1, trivial⟩))
  have hr : q ∈ Metric.ball (0 : Phase) r := by simp [r]
  refine (hc (t, q) ⟨hq.1, hr⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt
      (Metric.isOpen_ball.mem_nhds hr))] with p hp hpr
  exact ⟨hp.1, hpr⟩

/-- Smoothness of the matrix entries on any slab with uniform word bounds. -/
theorem spatiallySmooth_diffusion (ha : 0 ≤ a) (hb : b < 1) (hs : Linear.SpatiallySmooth a b h)
    (hn : ∀ n, ∃ N, ∀ t ∈ Icc a b, NormBound n (1 - t) N (h t)) (i j : Fin 3) :
    Linear.SpatiallySmooth a b (fun t q => diffusion (1 - t) (h t) q i j) := by
  have ht {t : ℝ} (h' : t ∈ Icc a b) : 1 - t ∈ Ioc (0 : ℝ) 1 :=
    ⟨sub_pos.mpr (h'.2.trans_lt hb), sub_le_self _ (ha.trans h'.1)⟩
  have hN {t : ℝ} (h' : t ∈ Icc a b) (k : ℕ) : ∃ N, NormBound k (1 - t) N (h t) := by
    obtain ⟨N, hN⟩ := hn k
    exact ⟨N, hN _ h'⟩
  refine ⟨fun t h' => diffusion_smooth (ht h') (hs.smooth _ h') (hN h') _ _, fun n => ?_⟩
  obtain ⟨N, hbound⟩ := hn n
  exact (slab_matrixSeries ha hb hs hbound i j).congr fun p hp =>
    iteratedFDeriv_diffusion (ht hp.1) (hs.smooth _ hp.1) (hN hp.1) n p.2 i j

/-- The two prerequisites for applying the linear solver in §3.1. -/
theorem slab_diffusion (ha : 0 ≤ a) (hb : b < 1) (hs : Linear.SpatiallySmooth a b h)
    (ho : ∀ t ∈ Icc a b, ∀ q : Phase, R ≤ ‖q‖ → h t q = initial q) :
    (∀ i j, Linear.SpatiallySmooth a b (fun t q => diffusion (1 - t) (h t) q i j)) ∧
    (∀ t ∈ Icc a b, ∀ q, HasPotential (h t ∘ shift (1 - t) q)) := by
  have hn := slab_normBound ha hb hs ho
  refine ⟨spatiallySmooth_diffusion ha hb hs hn, ?_⟩
  obtain ⟨N, hN⟩ := hn 0
  exact fun t ht => (hN t ht).hasPotential (sub_pos.mpr (ht.2.trans_lt hb))
    (hs.smooth _ ht).continuous.measurable

end Landau
