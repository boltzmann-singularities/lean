module

public import Landau.Limit.Equation

/-!
# A single subsequence for the current and delayed profiles

In §3.3 (`sec:construction`) the compactness statement concerns the
original family of approximations. We record strict increase of the
retained indices and uniform convergence on every compact set before
time one, at every spatial order, for both profiles. The time
Lipschitz estimate on each cylinder bounds the delay error by a
constant times 1/n.
-/

@[expose] public section

noncomputable section
open Set Filter Metric Topology

namespace Landau.Limit

variable {ε T : ℝ} {C : ℕ → ℝ}

/-- Keep an actual strict subsequence of the given family. Its cut-off
indices can also be taken strictly increasing. -/
theorem Family.extract_strict (X : Family ε C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (X.index ∘ φ) ∧ ∃ Y : Convergent ε C,
      Y.index = X.index ∘ φ ∧ Y.f = X.f ∘ φ := by
  obtain ⟨a, ha, Y, hi, hf⟩ := X.extract_cofinal
  obtain ⟨b, hb, hb'⟩ := strictMono_subseq_of_tendsto_atTop ha
  obtain ⟨d, hd, hd'⟩ := strictMono_subseq_of_tendsto_atTop (Y.growth.comp hb.tendsto_atTop)
  have h := hb.comp hd
  refine ⟨a ∘ b ∘ d, hb'.comp hd, by rw [hi] at hd'; exact hd',
    ⟨⟨Y.index ∘ b ∘ d, Y.growth.comp h.tendsto_atTop, Y.f ∘ b ∘ d,
        fun r => Y.valid (b (d r))⟩,
      Y.z, fun k T R hT u hu => h.tendsto_atTop.eventually (Y.conv k T R hT u hu)⟩,
    congrArg (fun w => w ∘ b ∘ d) hi, congrArg (fun w => w ∘ b ∘ d) hf⟩

/-- The cylinders contain all compact subsets of the half-open domain. -/
theorem compact_in_box {K : Set (ℝ × Phase)} (hc : IsCompact K)
    (hs : K ⊆ Ico 0 1 ×ˢ univ) : ∃ T < (1 : ℝ), ∃ R, K ⊆ box T R := by
  rcases K.eq_empty_or_nonempty with rfl | h
  · exact ⟨0, zero_lt_one, 0, empty_subset _⟩
  obtain ⟨p, hp, ht⟩ := hc.exists_isMaxOn h continuous_fst.continuousOn
  obtain ⟨R, hR⟩ := hc.exists_bound_of_continuousOn continuous_snd.continuousOn
  exact ⟨p.1, (hs hp).1.2, R, fun y hy => ⟨⟨(hs hy).1.1, ht hy⟩,
    mem_closedBall.mpr (by rw [dist_zero_right]; exact hR y hy)⟩⟩

namespace Convergent

variable (Y : Convergent ε C)

/-- Uniform convergence of the current spatial derivatives on a cylinder. -/
theorem uniform_jet (k : ℕ) (hT : T < 1) (R : ℝ) :
    TendstoUniformlyOn (fun r => jet k (Y.f r)) (jet k Y.solution) atTop (box T R) :=
  (Y.conv k T R hT).congr_right fun p hp =>
    (congrFun (Y.jet_eq ⟨hp.1.1, hp.1.2.trans_lt hT⟩ k) p.2).symm

/-- Uniform convergence on the very same cylinders for the delayed
spatial derivatives, including times whose delay is clamped to zero. -/
theorem uniform_delayed_jet (k : ℕ) (hT : T < 1) (R : ℝ) :
    TendstoUniformlyOn (fun r => jet k (fun t => Y.f r (delay (Y.index r) t)))
      (jet k Y.solution) atTop (box T R) := by
  obtain ⟨B, hB, hl⟩ := jet_lipschitz hT R ε C k
  have h₀ : Tendsto (fun r => B * (1 / (Y.index r : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_natCast_atTop_atTop.comp Y.growth).const_div_atTop 1).const_mul B
  refine tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  filter_upwards [Y.covers hT, h₀.eventually_lt_const (half_pos hδ),
    tendstoUniformlyOn_iff.mp (Y.uniform_jet k hT R) _ (half_pos hδ)] with r hr hd hu p hp
  let q : ℝ × Phase := (delay (Y.index r) p.1, p.2)
  have hq : q ∈ box T R := ⟨Icc_subset_Icc_right hp.1.2 (delay_mem _ hp.1.1), hp.2⟩
  have hdist : dist p q ≤ 1 / (Y.index r : ℝ) := by
    rw [Prod.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (delay_mem _ hp.1.1).2)]
    exact max_le (sub_le_comm.mp (le_max_left _ _)) (by simp [q])
  have h := (hl (Y.valid r) hr p hp q hq).trans (mul_le_mul_of_nonneg_left hdist hB.le)
  have h' := add_lt_add (hu p hp) (h.trans_lt hd)
  rw [add_halves] at h'
  exact (dist_triangle _ (jet k (Y.f r) p) (jet k (Y.f r) q)).trans_lt h'

end Convergent

/-- Compactness in §3.3 and identification of the common limit with a
solution of (2.1), satisfying (3.1) and (3.2). -/
theorem Family.subsequence (X : Family ε C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (X.index ∘ φ) ∧
    ∃ g, Controlled ε C g ∧ ∀ k : ℕ, ∀ K : Set (ℝ × Phase),
      IsCompact K → K ⊆ Ico 0 1 ×ˢ univ →
      TendstoUniformlyOn (fun r => jet k (X.f (φ r))) (jet k g) atTop K ∧
      TendstoUniformlyOn
        (fun r => jet k (fun t => X.f (φ r) (delay (X.index (φ r)) t))) (jet k g) atTop K := by
  obtain ⟨φ, hφ, hi, Y, hY, hf⟩ := X.extract_strict
  refine ⟨φ, hφ, hi, Y.solution, Y.controlled, fun k K hc hs => ?_⟩
  obtain ⟨T, hT, R, hsub⟩ := compact_in_box hc hs
  have h₁ := (Y.uniform_jet k hT R).mono hsub
  have h₂ := (Y.uniform_delayed_jet k hT R).mono hsub
  rw [hf] at h₁
  rw [hf, hY] at h₂
  exact ⟨h₁, h₂⟩

end Landau.Limit
