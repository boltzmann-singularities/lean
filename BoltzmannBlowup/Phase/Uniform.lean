module

public import BoltzmannBlowup.Regularity.Data
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity of phase differences on a time slab

In §2.5 after (2.7), `eq:product`, the phase derivatives are continuous
on compact subsets. This gives pointwise control of all translated
differences, uniformly over their directions and scales. A common
integrable bound then yields the corresponding uniform estimate in
the squared phase norm by dominated convergence.

Main declarations `uniform_diff_at` and `uniform_diff_integral`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Regular

variable {F : Field} {S : Set ℝ} {t : ℝ} {j : ℕ}

private theorem uniform_derivative_on_ball (ht : t ∈ S)
    (hsm : ∀ u ∈ S, ContDiff ℝ ∞ (F u))
    (hc : ContinuousOn (fun p : ℝ × Phase => iteratedFDeriv ℝ j (F p.1) p.2) (S ×ˢ univ))
    (z : Phase) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ u in 𝓝[S] t, ∀ w ∈ closedBall z (j : ℝ),
      ‖iteratedFDeriv ℝ j (F u) w - iteratedFDeriv ℝ j (F t) w‖ ≤ ε := by
  let D := fun p : ℝ × Phase =>
    ‖iteratedFDeriv ℝ j (F p.1) p.2 - iteratedFDeriv ℝ j (F t) p.2‖
  have ht' : Continuous (iteratedFDeriv ℝ j (F t)) :=
    (hsm t ht).continuous_iteratedFDeriv (by simp)
  have hd : ContinuousOn D (S ×ˢ univ) := (hc.sub (ht'.comp continuous_snd).continuousOn).norm
  have hk := isCompact_closedBall z (j : ℝ)
  have hu : ∀ᶠ p in 𝓝[S] t ×ˢ 𝓝ˢ (closedBall z (j : ℝ)), D p ≤ ε := by
    apply hk.mem_prod_nhdsSet_of_forall
    intro w _
    have h := (hd (t,w) ⟨ht, mem_univ _⟩).eventually
      (gt_mem_nhds (show D (t,w) < ε by simpa [D] using hε))
    rw [nhdsWithin_prod_eq, nhdsWithin_univ] at h
    exact h.mono fun _ hp => hp.le
  exact hu.curry.mono fun _ h => h.self_of_nhdsSet

/-- At a fixed phase point the order-`j` time-increment differences tend
to zero uniformly after dividing by the step size to power `j`. -/
theorem uniform_diff_at (ht : t ∈ S)
    (hsm : ∀ u ∈ S, ContDiff ℝ ∞ (F u))
    (hc : ContinuousOn (fun p : ℝ × Phase => iteratedFDeriv ℝ j (F p.1) p.2) (S ×ˢ univ))
    (z : Phase) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ u in 𝓝[S] t, ∀ e : Phase, ‖e‖ ≤ 1 → ∀ h : ℝ, 0 < h → h ≤ 1 →
      |diff (F u - F t) (List.replicate j (h • e)) z| ≤ ε * h ^ j := by
  filter_upwards [uniform_derivative_on_ball ht hsm hc z ε hε, eventually_mem_nhdsWithin]
    with u hu hus e he h hh h1
  have hn : ‖h • e‖ ≤ h := by
    rw [norm_smul, Real.norm_of_nonneg hh.le]
    exact mul_le_of_le_one_right hh.le he
  let l := List.replicate j (h • e)
  have hl (v : Phase) (hv : v ∈ l) : ‖v‖ ≤ 1 := by
    rw [List.eq_of_mem_replicate hv]
    exact hn.trans h1
  have hj (w : Phase) (hw : w ∈ closedBall z (l.length : ℝ)) :
      ‖iteratedFDeriv ℝ (0 + l.length) (F u - F t) w‖ ≤ ε := by
    rw [zero_add, show l.length = j by simp [l]]
    rw [show l.length = j by simp [l]] at hw
    rw [iteratedFDeriv_sub ((hsm u hus).of_le (by simp)) ((hsm t ht).of_le (by simp)), Pi.sub_apply]
    exact hu w hw
  have hm := mixed_mvt ((hsm u hus).sub (hsm t ht)) l hl z 0 hj
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hm
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
  simpa only [l, List.map_replicate, List.prod_replicate] using pow_le_pow_left₀ (norm_nonneg _) hn j

/-- Directions in the closed unit ball and step lengths in (0,1]. -/
private def steps : Set (Phase × ℝ) := {q | ‖q.1‖ ≤ 1 ∧ 0 < q.2 ∧ q.2 ≤ 1}

/-- Squared normalised difference of order j applied to the time increment of the field. -/
private def quotientSquare (F : Field) (t : ℝ) (j : ℕ) (p : ℝ × Phase × ℝ) (z : Phase) : ℝ :=
  |diff (F p.1 - F t) (List.replicate j (p.2.2 • p.2.1)) z| ^ 2 / p.2.2 ^ (2 * j)

private theorem quotientSquare_limit (ht : t ∈ S)
    (hsm : ∀ u ∈ S, ContDiff ℝ ∞ (F u))
    (hc : ContinuousOn (fun p : ℝ × Phase => iteratedFDeriv ℝ j (F p.1) p.2) (S ×ˢ univ))
    (z : Phase) :
    Tendsto (fun p => quotientSquare F t j p z) (𝓝[S] t ×ˢ principal steps) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  rw [eventually_prod_principal_iff]
  have hpos : 0 < ε / 2 := by positivity
  filter_upwards [uniform_diff_at ht hsm hc z _ (Real.sqrt_pos.mpr hpos)] with u hu
  rintro ⟨e,h⟩ ⟨he,hh,h1⟩
  change ‖e‖ ≤ 1 at he
  change 0 < h at hh
  change h ≤ 1 at h1
  have hr := pow_le_pow_left₀ (abs_nonneg _) (hu e he h hh h1) 2
  rw [mul_pow, Real.sq_sqrt hpos.le, ← pow_mul, mul_comm j 2] at hr
  simp only [quotientSquare, dist_zero_right, Real.norm_eq_abs]
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity)), div_lt_iff₀ (by positivity)]
  exact hr.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) (by positivity))

/-- Dominated convergence in phase space is uniform in the direction
and scale of the finite difference. A product with the principal
filter on admissible steps captures both uniformities simultaneously. -/
theorem uniform_diff_integral (ht : t ∈ S)
    (hsm : ∀ u ∈ S, ContDiff ℝ ∞ (F u))
    (hc : ContinuousOn (fun p : ℝ × Phase => iteratedFDeriv ℝ j (F p.1) p.2) (S ×ˢ univ))
    {G : Phase → ℝ} (hi : Integrable G (volume.prod volume))
    (hb : ∀ u ∈ S, ∀ e : Phase, ‖e‖ ≤ 1 → ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ z,
      |diff (F u - F t) (List.replicate j (h • e)) z| ^ 2 ≤ G z * h ^ (2 * j))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ u in 𝓝[S] t, ∀ e : Phase, ‖e‖ ≤ 1 → ∀ h : ℝ, 0 < h → h ≤ 1 →
      (∫ z, |diff (F u - F t) (List.replicate j (h • e)) z| ^ 2 ∂volume.prod volume) ≤
      ε * h ^ (2 * j) := by
  let L := 𝓝[S] t ×ˢ principal steps
  have hm : ∀ᶠ p in L, AEStronglyMeasurable (quotientSquare F t j p) (volume.prod volume) := by
    apply eventually_prod_principal_iff.mpr
    filter_upwards [eventually_mem_nhdsWithin] with u hu q _
    have hd := (diff_smooth ((hsm u hu).sub (hsm t ht))
      (List.replicate j (q.2 • q.1))).continuous
    exact ((hd.abs.pow 2).div_const _).aestronglyMeasurable
  have hbound : ∀ᶠ p in L, ∀ᵐ z ∂volume.prod volume, ‖quotientSquare F t j p z‖ ≤ G z := by
    apply eventually_prod_principal_iff.mpr
    filter_upwards [eventually_mem_nhdsWithin] with u hu
    rintro ⟨e,h⟩ ⟨he,hh,h1⟩
    change 0 < h at hh
    refine Eventually.of_forall fun z => ?_
    simp only [quotientSquare, Real.norm_eq_abs]
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity)), div_le_iff₀ (by positivity)]
    exact hb u hu e he h hh h1 z
  have hlim := tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0 : ℝ))
    G hm hbound hi (Eventually.of_forall (quotientSquare_limit ht hsm hc))
  rw [integral_zero] at hlim
  have he := eventually_prod_principal_iff.mp (hlim.eventually (gt_mem_nhds hε))
  filter_upwards [he] with u hu e he h hh h1
  have hq := hu (e,h) ⟨he,hh,h1⟩
  simp only [quotientSquare, integral_div] at hq
  exact (div_le_iff₀ (by positivity)).mp hq.le

end BoltzmannBlowup.Regular
