module

public import BoltzmannBlowup.Fluid.Averaging.Smoothing

/-!
# Sequential compactness from one-sided translation control

For Remark 4 of `sec:conclude`, apply the smoothing estimate with
errors tending to zero and extract at once on a countable dense set of
space-time points. Equicontinuity gives the Cauchy property everywhere
at each fixed smoothing scale. Dominated convergence and the triangle
inequality then give local integral compactness.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace

namespace BoltzmannBlowup.Fluid.Averaging

variable {μ : Measure ST} {B δ : ℝ} {g f : ℕ → ST → ℝ}

private theorem dense_cauchy (h : Approximate μ B δ g f) (τ : ℕ → ℕ)
    (hc : ∀ q, CauchySeq (fun i => f (τ i) (denseSeq ST q))) (z : ST) :
    CauchySeq (fun i => f (τ i) z) := by
  refine Metric.cauchySeq_iff.mpr fun η hη => ?_
  have hη' : 0 < η / 4 := by positivity
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (h.uniform _ hη')
  obtain ⟨q, hq⟩ := (denseRange_denseSeq ST).exists_dist_lt z hr
  have hsub : z - denseSeq ST q ∈ ball (0 : ST) r := by
    rwa [mem_ball, dist_zero_right, ← dist_eq_norm]
  have hd (n) : dist (f n z) (f n (denseSeq ST q)) ≤ η / 4 := by
    simpa only [add_sub_cancel, Real.dist_eq] using hr' hsub n (denseSeq ST q)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hc q) _ hη'
  refine ⟨N, fun i hi j hj => ?_⟩
  let y := denseSeq ST q
  exact (dist_triangle (f (τ i) z) (f (τ i) y) (f (τ j) z)).trans_lt
    (by
      have hh := dist_triangle (f (τ i) y) (f (τ j) y) (f (τ j) z)
      have h' := hd (τ j)
      rw [dist_comm] at h'
      dsimp [y] at *
      linarith [hN i hi j hj, hd (τ i)])

private theorem integral_cauchy [IsFiniteMeasure μ] (hf : ∀ n, Packet μ B (f n))
    (hc : ∀ z, CauchySeq (fun i => f i z)) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, (∫ z, |f i z - f j z| ∂μ) ≤ δ := by
  have ht : Tendsto (fun p : ℕ × ℕ => ∫ z, |f p.1 z - f p.2 z| ∂μ)
      atTop (𝓝 (∫ _ : ST, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B + B)
      (.of_forall fun p =>
        ((hf p.1).integrable.sub (hf p.2).integrable).abs.aestronglyMeasurable)
      (.of_forall fun p => .of_forall fun z => ?_) (integrable_const _) (.of_forall fun z => ?_)
    · rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add ((hf _).bound _) ((hf _).bound _))
    refine Metric.tendsto_nhds.mpr fun η hη => eventually_atTop_prod_self.mpr ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hc z) η hη
    refine ⟨N, fun i j hi hj => ?_⟩
    simpa only [dist_zero_right, Real.norm_eq_abs, abs_abs, Real.dist_eq] using hN i hi j hj
  rw [integral_zero] at ht
  obtain ⟨N, hN⟩ := eventually_atTop_prod_self.mp (ht.eventually (gt_mem_nhds hδ))
  exact ⟨N, fun i hi j hj => (hN i j hi hj).le⟩

private theorem compare_integral (hg : ∀ n, Packet μ B (g n))
    (h : Approximate μ B δ g f) (i j : ℕ) :
    (∫ z, |g i z - g j z| ∂μ) ≤ δ + (∫ z, |f i z - f j z| ∂μ) + δ := by
  have hi := ((h.packet i).integrable.sub (hg i).integrable).abs
  have hj := ((h.packet j).integrable.sub (hg j).integrable).abs
  have hk := ((h.packet i).integrable.sub (h.packet j).integrable).abs
  refine (integral_mono (((hg i).integrable.sub (hg j).integrable).abs)
    ((hi.add hk).add hj) (fun z => ?_)).trans ?_
  · simp only [Pi.add_apply, Pi.sub_apply]
    rw [abs_sub_comm (f i z) (g i z)]
    exact (abs_sub_le _ (f j z) _).trans (add_le_add_left (abs_sub_le _ (f i z) _) _)
  rw [integral_add' (hi.add hk) hj, integral_add' hi hk]
  exact add_le_add (add_le_add_left (h.near i) _) (h.near j)

/-- L¹ compactness on a finite space-time measure from uniform forward translation control. -/
theorem extract [IsFiniteMeasure μ] (hB : 0 < B) (hg : ∀ n, Packet μ B (g n))
    (h : ∀ η > (0 : ℝ), ∀ᶠ a in 𝓝 (0 : ST), 0 ≤ a.1 → ∀ n,
      (∫ z, |g n (z + a) - g n z| ∂μ) ≤ η)
    (σ : ℕ → ℕ) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      (∫ z, |g (σ (τ i)) z - g (σ (τ j)) z| ∂μ) ≤ δ := by
  let η := fun k : ℕ => 1 / ((k : ℝ) + 1)
  choose f hf using fun k => exists_approximate hB hg (h (η k) (by unfold η; positivity))
  let u := fun n : ℕ => fun p : ℕ × ℕ => f p.1 (σ n) (denseSeq ST p.2)
  have hk : IsCompact (univ.pi (fun _ : ℕ × ℕ => Icc (-B) B)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨L, _, τ, hτ, ht⟩ := hk.tendsto_subseq (x := u)
    (fun n p _ => abs_le.mp (((hf p.1).packet (σ n)).bound (denseSeq ST p.2)))
  refine ⟨τ, hτ, fun δ hδ => ?_⟩
  have hδ' : 0 < δ / 3 := by positivity
  have htη : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k, hk'⟩ := (htη.eventually (gt_mem_nhds hδ')).exists
  have hc := dense_cauchy (hf k) (σ ∘ τ) (fun q => (tendsto_pi_nhds.mp ht (k,q)).cauchySeq)
  obtain ⟨N, hN⟩ := integral_cauchy (f := fun i => f k (σ (τ i)))
    (fun i => (hf k).packet (σ (τ i))) hc hδ'
  refine ⟨N, fun i hi j hj => (compare_integral hg (hf k) _ _).trans ?_⟩
  linarith [hN i hi j hj]

end BoltzmannBlowup.Fluid.Averaging
