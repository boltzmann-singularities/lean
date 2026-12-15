module

public import BoltzmannBlowup.Torus.Regularity.Time
public import BoltzmannBlowup.Torus.Regularity.Limit
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Phase-regular families: products, truncated integrals and limits (§3.1)

Abstract tools for the regularity of the collision term in `sec:reg`
(`collision_regular`):

* `collReg_family_mul`, `collReg_family_sub`: products and differences of
  phase-regular families are phase regular (Leibniz' rule enters only
  through the norm bound `norm_iteratedFDeriv_mul_le`);
* `collReg_compact_integral`: an integral over a compact set of a family whose
  derivatives are jointly continuous in time, phase and the integration
  variable is phase regular, with the integrated derivatives;
* `collReg_limit_regular`: a limit of phase-regular families whose derivatives
  converge uniformly on `[0,S] × B_r`, `S < 1`, is phase regular.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Torus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Products -/

private theorem collReg_slice_cont {N : ℕ} {G : ℝ → E → ℝ} (hG : FamilyRegular N G) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) {j : ℕ} (hj : j ≤ N) :
    Continuous (fun z => iteratedFDeriv ℝ j (G s) z) :=
  (hG.1 s hs).continuous_iteratedFDeriv (by exact_mod_cast hj)

/-- The product of two phase-regular families is phase regular. -/
theorem collReg_family_mul {N : ℕ} {G G' : ℝ → E → ℝ} (hG : FamilyRegular N G)
    (hG' : FamilyRegular N G') : FamilyRegular N (fun t w => G t w * G' t w) := by
  refine ⟨fun t ht => (hG.1 t ht).mul (hG'.1 t ht), fun j hj => ?_⟩
  intro p₀ hp₀
  set s₀ := p₀.1
  have hs₀ : s₀ ∈ Ico (0 : ℝ) 1 := hp₀.1
  have hle : ∀ i ≤ j, i ≤ N := fun i hi => hi.trans hj
  -- the comparison function
  let Δ : ℝ × E → ℝ := fun p => ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
    (‖iteratedFDeriv ℝ i (G p.1) p.2 - iteratedFDeriv ℝ i (G s₀) p.2‖ *
        ‖iteratedFDeriv ℝ (j - i) (G' p.1) p.2‖ +
      ‖iteratedFDeriv ℝ i (G s₀) p.2‖ *
        ‖iteratedFDeriv ℝ (j - i) (G' p.1) p.2 - iteratedFDeriv ℝ (j - i) (G' s₀) p.2‖)
  have hcw : ∀ {H : ℝ → E → ℝ}, FamilyRegular N H → ∀ i ≤ N,
      ContinuousWithinAt (fun p : ℝ × E => iteratedFDeriv ℝ i (H p.1) p.2)
        (Ico 0 1 ×ˢ univ) p₀ := fun hH i hi => hH.2 i hi p₀ hp₀
  have hcs : ∀ {H : ℝ → E → ℝ}, FamilyRegular N H → ∀ i ≤ N,
      ContinuousWithinAt (fun p : ℝ × E => iteratedFDeriv ℝ i (H s₀) p.2)
        (Ico 0 1 ×ˢ univ) p₀ := fun hH i hi =>
    ((collReg_slice_cont hH hs₀ hi).comp continuous_snd).continuousWithinAt
  have hΔc : ContinuousWithinAt Δ (Ico 0 1 ×ˢ univ) p₀ := by
    refine tendsto_finsetSum _ fun i hi => ?_
    have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hji : j - i ≤ N := (Nat.sub_le j i).trans hj
    refine ContinuousWithinAt.mul continuousWithinAt_const (ContinuousWithinAt.add ?_ ?_)
    · exact ((hcw hG i (hle i hi')).sub (hcs hG i (hle i hi'))).norm.mul
        (hcw hG' (j - i) hji).norm
    · exact (hcs hG i (hle i hi')).norm.mul ((hcw hG' (j - i) hji).sub (hcs hG' (j - i) hji)).norm
  have hΔ0 : Δ p₀ = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [s₀]
  have hbound : ∀ p ∈ Ico (0 : ℝ) 1 ×ˢ (univ : Set E),
      ‖iteratedFDeriv ℝ j (fun w => G p.1 w * G' p.1 w) p.2 -
        iteratedFDeriv ℝ j (fun w => G s₀ w * G' s₀ w) p.2‖ ≤ Δ p := by
    intro p hp
    have hs := hp.1
    have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ N := by exact_mod_cast hj
    have c1 := (hG.1 p.1 hs).of_le hj'
    have c2 := (hG'.1 p.1 hs).of_le hj'
    have c3 := (hG.1 s₀ hs₀).of_le hj'
    have c4 := (hG'.1 s₀ hs₀).of_le hj'
    have hsplit : (fun w => G p.1 w * G' p.1 w) - (fun w => G s₀ w * G' s₀ w) =
        (fun w => (G p.1 w - G s₀ w) * G' p.1 w) + (fun w => G s₀ w * (G' p.1 w - G' s₀ w)) := by
      funext w; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [← iteratedFDeriv_sub_apply (c1.mul c2).contDiffAt (c3.mul c4).contDiffAt, hsplit,
      iteratedFDeriv_add_apply ((c1.sub c3).mul c2).contDiffAt (c3.mul (c2.sub c4)).contDiffAt]
    refine (norm_add_le _ _).trans ?_
    have m1 := norm_iteratedFDeriv_mul_le (c1.sub c3) c2 p.2 (n := j) le_rfl
    have m2 := norm_iteratedFDeriv_mul_le c3 (c2.sub c4) p.2 (n := j) le_rfl
    refine (add_le_add m1 m2).trans (le_of_eq ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hii : ((i : ℕ) : WithTop ℕ∞) ≤ j := by exact_mod_cast hi'
    have hji : ((j - i : ℕ) : WithTop ℕ∞) ≤ j := by exact_mod_cast Nat.sub_le j i
    have e1 : (fun x => G p.1 x - G s₀ x) = G p.1 - G s₀ := rfl
    have e2 : (fun x => G' p.1 x - G' s₀ x) = G' p.1 - G' s₀ := rfl
    rw [e1, e2, iteratedFDeriv_sub_apply (c1.of_le hii).contDiffAt (c3.of_le hii).contDiffAt,
      iteratedFDeriv_sub_apply (c2.of_le hji).contDiffAt (c4.of_le hji).contDiffAt]
    ring
  -- conclude
  have hlim0 : Tendsto (fun p : ℝ × E => iteratedFDeriv ℝ j (fun w => G s₀ w * G' s₀ w) p.2)
      (𝓝[Ico 0 1 ×ˢ univ] p₀)
      (𝓝 (iteratedFDeriv ℝ j (fun w => G s₀ w * G' s₀ w) p₀.2)) :=
    ((((hG.1 s₀ hs₀).mul (hG'.1 s₀ hs₀)).continuous_iteratedFDeriv
      (by exact_mod_cast hj)).comp continuous_snd).continuousWithinAt
  have hdiff : Tendsto (fun p : ℝ × E =>
      iteratedFDeriv ℝ j (fun w => G p.1 w * G' p.1 w) p.2 -
        iteratedFDeriv ℝ j (fun w => G s₀ w * G' s₀ w) p.2) (𝓝[Ico 0 1 ×ˢ univ] p₀) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_nhdsWithin_of_forall hbound) ?_
    have := hΔc.tendsto
    rwa [hΔ0] at this
  have := hdiff.add hlim0
  simp only [sub_add_cancel, zero_add] at this
  exact this

/-- The difference of two phase-regular families is phase regular. -/
theorem collReg_family_sub {N : ℕ} {G G' : ℝ → E → ℝ} (hG : FamilyRegular N G)
    (hG' : FamilyRegular N G') : FamilyRegular N (fun t w => G t w - G' t w) := by
  refine ⟨fun t ht => (hG.1 t ht).sub (hG'.1 t ht), fun j hj => ?_⟩
  refine ((hG.2 j hj).sub (hG'.2 j hj)).congr fun p hp => ?_
  have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ N := by exact_mod_cast hj
  exact iteratedFDeriv_sub_apply ((hG.1 p.1 hp.1).contDiffAt.of_le hj')
    ((hG'.1 p.1 hp.1).contDiffAt.of_le hj')

/-! ### Integrals over compact sets -/

section Compact

variable [ProperSpace E] {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] [SecondCountableTopology Ω] {μ : Measure Ω}

/-- Integrals over a compact set of a family whose phase derivatives are jointly
continuous in time, phase and the integration variable: joint continuity. -/
private theorem collReg_compact_cont {Φ : ℝ → E → Ω → ℝ} {K : Set Ω} (hK : IsCompact K)
    (hKm : MeasurableSet K) (hμ : μ K ≠ ⊤) {j : ℕ}
    (hc : ContinuousOn (fun q : ℝ × E × Ω => iteratedFDeriv ℝ j (fun z => Φ q.1 z q.2.2) q.2.1)
      (Ico 0 1 ×ˢ univ ×ˢ K)) :
    ContinuousOn (fun p : ℝ × E => ∫ ω in K, iteratedFDeriv ℝ j (fun z => Φ p.1 z ω) p.2 ∂μ)
      (Ico 0 1 ×ˢ univ) := by
  have _ : IsFiniteMeasure (μ.restrict K) := ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  intro p₀ hp₀
  set S := (1 + p₀.1) / 2 with hSdef
  have hp1 := hp₀.1.2
  have hS1 : S < 1 := by linarith
  have hcpt : IsCompact (Icc 0 S ×ˢ Metric.closedBall p₀.2 1 ×ˢ K) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod hK)
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn (hc.mono (prod_mono
    (fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hS1⟩) (prod_mono (subset_univ _) subset_rfl)))
  have hslice : ∀ p ∈ Ico (0 : ℝ) 1 ×ˢ (univ : Set E), ContinuousOn
      (fun ω => iteratedFDeriv ℝ j (fun z => Φ p.1 z ω) p.2) K := fun p hp =>
    hc.comp (f := fun ω : Ω => (p.1, p.2, ω)) (by fun_prop) fun ω hω => ⟨hp.1, mem_univ _, hω⟩
  refine continuousWithinAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
  · exact eventually_nhdsWithin_of_forall fun p hp => (hslice p hp).aestronglyMeasurable hKm
  · have hnhds : {p : ℝ × E | p.1 < S ∧ dist p.2 p₀.2 < 1} ∈ 𝓝 p₀ :=
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt (continuous_snd.dist continuous_const) continuous_const)).mem_nhds
        ⟨by show p₀.1 < S; linarith, by simp⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnhds] with p hp hpS
    refine ae_restrict_of_forall_mem hKm fun ω hω => ?_
    exact hC (p.1, p.2, ω) ⟨⟨hp.1.1, hpS.1.le⟩, Metric.mem_closedBall.mpr hpS.2.le, hω⟩
  · refine ae_restrict_of_forall_mem hKm fun ω hω => ?_
    exact (hc (p₀.1, p₀.2, ω) ⟨hp₀.1, mem_univ _, hω⟩).comp
      (f := fun p : ℝ × E => (p.1, p.2, ω)) (by fun_prop : Continuous fun p : ℝ × E => (p.1, p.2, ω)).continuousWithinAt
      fun p hp => ⟨hp.1, mem_univ _, ‹ω ∈ K›⟩

/-- An integral over a compact set of a family whose phase derivatives are
jointly continuous in time, phase and the integration variable is phase
regular, and its derivatives are the integrated derivatives. -/
theorem collReg_compact_integral {N : ℕ} {Φ : ℝ → E → Ω → ℝ} {K : Set Ω} (hK : IsCompact K)
    (hKm : MeasurableSet K) (hμ : μ K ≠ ⊤)
    (hs : ∀ s ∈ Ico (0 : ℝ) 1, ∀ ω ∈ K, ContDiff ℝ N (fun z => Φ s z ω))
    (hc : ∀ j ≤ N, ContinuousOn
      (fun q : ℝ × E × Ω => iteratedFDeriv ℝ j (fun z => Φ q.1 z q.2.2) q.2.1)
      (Ico 0 1 ×ˢ univ ×ˢ K)) :
    FamilyRegular N (fun s z => ∫ ω in K, Φ s z ω ∂μ) ∧
    ∀ s ∈ Ico (0 : ℝ) 1, ∀ j ≤ N, ∀ z,
      iteratedFDeriv ℝ j (fun z => ∫ ω in K, Φ s z ω ∂μ) z =
        ∫ ω in K, iteratedFDeriv ℝ j (fun z => Φ s z ω) z ∂μ := by
  have _ : IsFiniteMeasure (μ.restrict K) := ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  have hjc := fun j (hj : j ≤ N) => collReg_compact_cont (μ := μ) hK hKm hμ (hc j hj)
  have hslice (s : ℝ) (hs' : s ∈ Ico (0 : ℝ) 1) (j : ℕ) (hj : j ≤ N) (z : E) :
      ContinuousOn (fun ω => iteratedFDeriv ℝ j (fun z => Φ s z ω) z) K :=
    (hc j hj).comp (f := fun ω : Ω => (s, z, ω)) (by fun_prop) fun ω hω => ⟨hs', mem_univ _, hω⟩
  have hT (s : ℝ) (hs' : s ∈ Ico (0 : ℝ) 1) :
      HasFTaylorSeriesUpTo (N : ℕ∞) (fun z => ∫ ω in K, Φ s z ω ∂μ)
        (fun z m => ∫ ω in K, iteratedFDeriv ℝ m (fun z => Φ s z ω) z ∂μ) := by
    refine ⟨fun z => ?_, fun m hm z₀ => ?_, fun m hm => ?_⟩
    · have he : ∀ ω, iteratedFDeriv ℝ 0 (fun z => Φ s z ω) z =
          (continuousMultilinearCurryFin0 ℝ E ℝ).symm (Φ s z ω) := by
        intro ω; rw [iteratedFDeriv_zero_eq_comp]; rfl
      simp_rw [he]
      have hc0 := ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (μ := μ.restrict K)
        (continuousMultilinearCurryFin0 ℝ E ℝ).symm.toContinuousLinearEquiv (fun ω => Φ s z ω)
      simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hc0
      rw [hc0]
      simp
    · have hm' : m < N := by exact_mod_cast hm
      obtain ⟨C, hC⟩ := ((isCompact_closedBall z₀ 1).prod hK).exists_bound_of_continuousOn
        ((hc (m + 1) hm').comp (f := fun q : E × Ω => (s, q.1, q.2))
          (show Continuous (fun q : E × Ω => (s, q.1, q.2)) by fun_prop).continuousOn
          fun q hq => ⟨hs', mem_univ _, hq.2⟩)
      obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn (hslice s hs' m hm'.le z₀)
      have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ.restrict K)
        (F := fun z ω => iteratedFDeriv ℝ m (fun z => Φ s z ω) z)
        (F' := fun z ω => (iteratedFDeriv ℝ (m + 1) (fun z => Φ s z ω) z).curryLeft)
        (bound := fun _ => C) (Metric.ball_mem_nhds z₀ one_pos)
        (Eventually.of_forall fun z => (hslice s hs' m hm'.le z).aestronglyMeasurable hKm)
        ⟨(hslice s hs' m hm'.le z₀).aestronglyMeasurable hKm,
          .restrict_of_bounded (C := C₀) hμ.lt_top (ae_restrict_of_forall_mem hKm hC₀)⟩
        (by
          have hcc := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) ℝ).continuous
          exact (hcc.comp_continuousOn (hslice s hs' (m + 1) hm' z₀)).aestronglyMeasurable hKm)
        (ae_restrict_of_forall_mem hKm fun ω hω z hz => by
          rw [ContinuousMultilinearMap.curryLeft_norm]
          exact hC (z, ω) ⟨Metric.ball_subset_closedBall hz, hω⟩)
        (integrable_const C)
        (ae_restrict_of_forall_mem hKm fun ω hω z _ =>
          (contDiff_iff_ftaylorSeries.mp (hs s hs' ω hω)).fderiv m (by exact_mod_cast hm') z)
      convert hd using 1
      have := ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (μ := μ.restrict K)
        (E := ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => E) ℝ)
        (F := E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) ℝ).toContinuousLinearEquiv
        (fun ω => iteratedFDeriv ℝ (m + 1) (fun z => Φ s z ω) z₀)
      exact this.symm
    · have hm' : m ≤ N := by exact_mod_cast hm
      exact (hjc m hm').comp_continuous (f := fun z : E => (s, z)) (by fun_prop)
        fun z => ⟨hs', mem_univ _⟩
  have hid (s : ℝ) (hs' : s ∈ Ico (0 : ℝ) 1) (j : ℕ) (hj : j ≤ N) (z : E) :
      iteratedFDeriv ℝ j (fun z => ∫ ω in K, Φ s z ω ∂μ) z =
        ∫ ω in K, iteratedFDeriv ℝ j (fun z => Φ s z ω) z ∂μ :=
    ((hT s hs').eq_iteratedFDeriv (by exact_mod_cast hj) z).symm
  refine ⟨⟨fun s hs' => (hT s hs').contDiff, fun j hj => (hjc j hj).congr fun p hp => ?_⟩, hid⟩
  exact hid p.1 hp.1 j hj p.2

end Compact

/-! ### Limits -/

/-- A pointwise limit of phase-regular families whose derivatives of order
`≤ N` converge uniformly on every `[0,S] × B_r`, `S < 1`, is phase regular,
with the limits as derivatives. -/
theorem collReg_limit_regular [ProperSpace E] {N : ℕ} (F : ℕ → ℝ → E → ℝ) (f : ℝ → E → ℝ)
    (G : ℝ → E → FormalMultilinearSeries ℝ E ℝ) (hF : ∀ n, FamilyRegular N (F n))
    (hconv : ∀ S < 1, ∀ r : ℝ, ∀ j ≤ N, ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t ∈ Icc 0 S, ∀ z : E,
      ‖z‖ ≤ r → ‖iteratedFDeriv ℝ j (F n t) z - G t z j‖ ≤ ε)
    (hlim : ∀ t ∈ Ico (0 : ℝ) 1, ∀ z, Tendsto (fun n => F n t z) atTop (𝓝 (f t z))) :
    FamilyRegular N f ∧ ∀ t ∈ Ico (0 : ℝ) 1, ∀ j ≤ N, ∀ z, iteratedFDeriv ℝ j (f t) z = G t z j := by
  -- uniform convergence on `[0,S] × B_r`
  have hU : ∀ S < 1, ∀ r : ℝ, ∀ j ≤ N, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 S, ∀ z : E,
      ‖z‖ ≤ r → dist (G t z j) (iteratedFDeriv ℝ j (F n t) z) < ε := by
    intro S hS r j hj ε hε
    obtain ⟨n₀, hn₀⟩ := hconv S hS r j hj (ε / 2) (by positivity)
    refine eventually_atTop.mpr ⟨n₀, fun n hn t ht z hz => ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact (hn₀ n hn t ht z hz).trans_lt (by linarith)
  have hslice : ∀ t ∈ Ico (0 : ℝ) 1,
      ContDiff ℝ N (f t) ∧ ∀ m ≤ N, ∀ z, iteratedFDeriv ℝ m (f t) z = G t z m := by
    intro t ht
    refine contDiff_of_tendstoLocallyUniformly_iteratedFDeriv (fun n => (hF n).1 t ht)
      (fun m hm => ?_) (hlim t ht)
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro Kc hKc
    obtain ⟨r, hr⟩ := hKc.isBounded.subset_closedBall 0
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hU t ht.2 r m hm ε hε] with n hn z hz
    exact hn t ⟨ht.1, le_rfl⟩ z (by simpa using hr hz)
  refine ⟨⟨fun t ht => (hslice t ht).1, fun j hj => ?_⟩, fun t ht => (hslice t ht).2⟩
  have hcont : ContinuousOn (fun p : ℝ × E => G p.1 p.2 j) (Ico 0 1 ×ˢ univ) := by
    refine TendstoLocallyUniformlyOn.continuousOn (F := fun n (p : ℝ × E) =>
      iteratedFDeriv ℝ j (F n p.1) p.2) (p := atTop) ?_
      (Frequently.of_forall fun n => (hF n).2 j hj)
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε p₀ hp₀
    set S := (1 + p₀.1) / 2
    have hp1 := hp₀.1.2
    have hS1 : S < 1 := by show (1 + p₀.1) / 2 < 1; linarith
    have hnhds : {p : ℝ × E | p.1 < S ∧ ‖p.2‖ < ‖p₀.2‖ + 1} ∈ 𝓝 p₀ :=
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_snd.norm continuous_const)).mem_nhds
        ⟨by show p₀.1 < (1 + p₀.1) / 2; linarith, by simp⟩
    refine ⟨_, inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hnhds), ?_⟩
    filter_upwards [hU S hS1 (‖p₀.2‖ + 1) j hj ε hε] with n hn p hp
    exact hn p.1 ⟨hp.1.1.1, hp.2.1.le⟩ p.2 hp.2.2.le
  exact hcont.congr fun p hp => (hslice p.1 hp.1).2 j hj p.2

end BoltzmannBlowup.Torus
