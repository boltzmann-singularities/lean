module

public import Landau.Hydro.AwayBounds
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Uniform moment convergence away from the origin

Section 4.2, following (1.4) (`eq:hydro`). Given the trace of Theorem 1,
`tendsto_moment_away` proves convergence uniformly on the entire exterior
of any ball about the origin. This works for every continuous test
function dominated by `1 + ‖v‖²`, including vector-valued tests. The
proof combines the two bounds of `AwayBounds` with dominated convergence
on a clipped majorant, making the estimate uniform in space.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace Landau.Hydro

private def clipped (ε C d δ : ℝ) (v : Vel) : ℝ :=
  min ((1 + ‖v‖ ^ 2) * |δ|) (2 * farBound ε C d v)

private theorem clipped_nonneg {ε : ℝ} (hε : 0 < ε) (C d δ : ℝ) (v : Vel) :
    0 ≤ clipped ε C d δ v :=
  le_min (by positivity) (mul_nonneg (by norm_num) (farBound_nonneg hε C d v))

private theorem clipped_continuous (ε C d δ : ℝ) : Continuous (clipped ε C d δ) := by
  unfold clipped farBound
  fun_prop

private theorem integrable_clipped {ε : ℝ} (hε : 0 < ε) (C d δ : ℝ) :
    Integrable (clipped ε C d δ) := by
  refine ((integrable_farBound ε C d).const_mul 2).mono'
    (clipped_continuous _ _ _ _).aestronglyMeasurable (.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (clipped_nonneg hε C d δ v)]
  exact min_le_right _ _

private theorem tendsto_integral_clipped {ε : ℝ} (hε : 0 < ε) (C d : ℝ) :
    Tendsto (fun δ => ∫ v, clipped ε C d δ v) (𝓝[>] 0) (𝓝 0) := by
  have h := (integrable_farBound ε C d).const_mul 2
  have hp (v : Vel) : Continuous (fun δ => clipped ε C d δ v) := by unfold clipped; fun_prop
  have ht : Tendsto (fun δ => ∫ v, clipped ε C d δ v) (𝓝[>] 0)
      (𝓝 (∫ v, clipped ε C d 0 v)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun δ => (clipped_continuous _ _ _ _).aestronglyMeasurable) ?_ h
      (.of_forall fun v => (hp v).continuousWithinAt.tendsto)
    refine .of_forall fun δ => .of_forall fun v => ?_
    rw [Real.norm_of_nonneg (clipped_nonneg hε C d δ v)]
    exact min_le_right _ _
  have he : clipped ε C d 0 = 0 := by
    funext v
    simp [clipped, min_eq_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (farBound_nonneg hε C d v))]
  simpa only [he, Pi.zero_apply, integral_zero] using ht

private theorem diff_le {ε C d δ : ℝ} {f : Gas} {F : Phase → ℝ}
    (hε : 0 < ε) (hf : ProfileBound ε C f) (hF : Trace f F) (hd : 0 < d)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {x : Vel} (hx : 2 * d ≤ ‖x‖)
    (v : Vel) (hδ : dist (F (x, v)) (f t x v) < δ) :
    (1 + ‖v‖ ^ 2) * |F (x, v) - f t x v| ≤
      clipped ε C d δ v + tailBound ε C d (1 - t) x v := by
  rw [clipped, ← min_add_add_right]
  refine le_min ?_ ?_
  · rw [Real.dist_eq] at hδ
    have hA := amplitude_pos hε C
    have hL := L_pos (div_pos hd (sub_pos.mpr ht.2)).le
    have ht' : 0 ≤ tailBound ε C d (1 - t) x v :=
      mul_nonneg (by positivity) (Phi_pos _).le
    exact (mul_le_mul_of_nonneg_left (hδ.le.trans (le_abs_self _)) (by positivity :
      0 ≤ 1 + ‖v‖ ^ 2)).trans (le_add_of_nonneg_right ht')
  · refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity : 0 ≤ 1 + ‖v‖ ^ 2)).trans ?_
    rw [mul_add, two_mul, add_assoc]
    exact add_le_add (trace_weighted_away hε hf hF hd hx v) (weighted_away hε hf hd ht hx v)

/-- On each exterior region the integral of the time-one trace against the
velocity weight is finite on every spatial slice. -/
theorem trace_moments {ε C : ℝ} {f : Gas} {F : Phase → ℝ}
    (hε : 0 < ε) (hf : ProfileBound ε C f) (hF : Trace f F)
    {x : Vel} (hx : x ≠ 0) : FiniteVelocityMoments (fun v => F (x, v)) := by
  have hd := half_pos (norm_pos_iff.mpr hx)
  exact FiniteVelocityMoments.of_majorant
    (hF.1.continuous.measurable.comp (measurable_const.prodMk measurable_id))
    (integrable_farBound ε C (‖x‖ / 2))
    (.of_forall fun v => trace_weighted_away hε hf hF hd (by linarith : 2 * (‖x‖ / 2) ≤ ‖x‖) v)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem test_integrable {g G : Vel → ℝ} {W : Vel → E} (hg : Measurable g)
    (hW : Continuous W) (hW' : ∀ v, ‖W v‖ ≤ 1 + ‖v‖ ^ 2)
    (hi : Integrable G) (hb : ∀ v, (1 + ‖v‖ ^ 2) * |g v| ≤ G v) :
    Integrable (fun v => g v • W v) := by
  refine hi.mono' (hg.aestronglyMeasurable.smul hW.aestronglyMeasurable) (.of_forall fun v => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact (mul_le_mul_of_nonneg_right (hW' v) (abs_nonneg _)).trans (hb v)

/-- Velocity moments against tests of at most quadratic growth converge
uniformly outside any ball, without restricting the spatial variable above. -/
theorem tendsto_moment_away {ε C d : ℝ} {f : Gas} {F : Phase → ℝ}
    (hε : 0 < ε) (hf : ProfileBound ε C f) (hF : Trace f F)
    (hm : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x, Measurable (f t x))
    (hd : 0 < d) {W : Vel → E} (hW : Continuous W) (hW' : ∀ v, ‖W v‖ ≤ 1 + ‖v‖ ^ 2) :
    TendstoUniformlyOn (fun t x => ∫ v, f t x v • W v)
      (fun x => ∫ v, F (x, v) • W v) (𝓝[<] 1) {x | 2 * d ≤ ‖x‖} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  obtain ⟨δ, hδ, hclip⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
    ((tendsto_integral_clipped hε C d).eventually_lt_const (half_pos hη))).exists
  filter_upwards [Ico_mem_nhdsLT zero_lt_one, Metric.tendstoUniformly_iff.mp
    hF.tendsto_uniformly δ hδ, (tendsto_tailMass ε C hd).eventually_lt_const (half_pos hη)]
    with t ht hdiff htail
  intro x hx
  have h₁ := test_integrable (g := fun v => F (x, v))
    (hF.1.continuous.measurable.comp (measurable_const.prodMk measurable_id)) hW hW'
    (integrable_farBound ε C d) (trace_weighted_away hε hf hF hd hx)
  have h₂ := test_integrable (hm t ht x) hW hW'
    ((integrable_translated_Phi (sub_pos.mpr ht.2) x).const_mul (amplitude ε C))
    (weighted_le hε hf ht x)
  have hc := integrable_clipped hε C d δ
  have hk := integrable_tailBound ε C hd (sub_pos.mpr ht.2) x
  have hsum : Integrable (fun v => clipped ε C d δ v + tailBound ε C d (1 - t) x v) := hc.add hk
  rw [dist_eq_norm, ← integral_sub h₁ h₂]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le hsum (.of_forall fun v => ?_)) ?_
  · rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]
    exact (mul_le_mul_of_nonneg_right (hW' v) (abs_nonneg _)).trans
      (diff_le hε hf hF hd ht hx v (hdiff (x, v)))
  rw [integral_add hc hk]
  exact (add_lt_add hclip ((integral_tailBound_le hε C hd (sub_pos.mpr ht.2) x).trans_lt
    htail)).trans_eq (add_halves η)

/-- The local uniform convergence of all moments through order two stated
after (1.4), on the complement of the focus. -/
theorem tendsto_moment_locallyUniformly {ε C : ℝ} {f : Gas} {F : Phase → ℝ}
    (hε : 0 < ε) (hf : ProfileBound ε C f) (hF : Trace f F)
    (hm : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x, Measurable (f t x))
    {W : Vel → E} (hW : Continuous W) (hW' : ∀ v, ‖W v‖ ≤ 1 + ‖v‖ ^ 2) :
    TendstoLocallyUniformlyOn (fun t x => ∫ v, f t x v • W v)
      (fun x => ∫ v, F (x, v) • W v) (𝓝[<] 1) {x | x ≠ 0} := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro η hη x hx
  have hx' := norm_pos_iff.mpr (show x ≠ 0 from hx)
  have hd : 0 < ‖x‖ / 4 := by positivity
  refine ⟨{y : Vel | 2 * (‖x‖ / 4) ≤ ‖y‖}, mem_nhdsWithin_of_mem_nhds ?_,
    Metric.tendstoUniformlyOn_iff.mp (tendsto_moment_away hε hf hF hm hd hW hW') η hη⟩
  exact (continuous_norm.tendsto x).eventually (le_mem_nhds (by linarith))

end Landau.Hydro
