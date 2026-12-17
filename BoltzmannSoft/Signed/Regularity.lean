module

public import BoltzmannSoft.Signed.Bounds
public import BoltzmannSoft.Regularity.Physical

/-!
# Phase derivatives of the signed iterates

Section 2.4 after (2.8), `eq:product`. The sequence starting at zero
has bounds at every order, uniform in the iteration index, with exactly
the logarithmic profile and width of the paper. The mixed phase derivatives
converge uniformly on compact cylinders and are locally equicontinuous.
The proof passes through finite differences, avoiding an extraction of
subsequences. The principal results are `signed_phase_bound_uniform`,
`signed_derivatives_converge` and `signed_time_equicontinuous`.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Topology

namespace BoltzmannSoft.Regular

variable {k : Kernel} {d T : ℝ} {f : Gas}

/-- Uniform mixed differences for one fixed parameter set. -/
theorem signed_differences (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ t ∈ Icc 0 T, ∀ l : List Phase,
      l.length = j → Small l → ∀ z : Phase,
      |diff (signedField k d n t) l z| ≤ C * (l.map norm).prod * Z k j (1/2) z := by
  obtain ⟨C,hC,h⟩ := signed_differences_uniform k hT j
  exact ⟨C,hC,h k rfl rfl d hd hs⟩

/-- All mixed phase derivatives exist and are jointly continuous on each slab. -/
theorem signed_jets (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (hT : T < 1) (n : ℕ) : PhaseJets T (signedField k d n) := by
  have hb (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ l : List Phase,
      l.length = j → Small l → ∀ z : Phase,
      |diff (signedField k d n t) l z| ≤ C * (l.map norm).prod * Z k j (1/2) z := by
    obtain ⟨C,hC,h⟩ := signed_differences k hd hs hT j
    exact ⟨C,hC,h n⟩
  have hj := phase_diff_smooth (signed_moving_continuous k hd hs n hT) hb
  refine ⟨fun l => ?_,fun l h t ht z => (hj l).2.1 t ht z h⟩
  obtain ⟨hc,_,C,hC,h⟩ := hj l
  exact tame_of_Z hc hC h

/-- A free shear transforms each directional derivative by the same
linear transformation of its direction. -/
theorem mixed_backward (t : ℝ) (G : Phase → ℝ) (l : List Phase) (z : Phase) :
    InitialChain.mixed (fun w => G (backward t w)) l z =
      InitialChain.mixed G (l.map (backward t)) (backward t z) := by
  induction l generalizing z with
  | nil => rfl
  | cons v l ih =>
    simp only [List.map_cons,InitialChain.mixed,lineDeriv,ih,map_add,map_smul]

/-- Returning to physical coordinates costs at most two for each direction. -/
theorem backward_cost {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (l : List Phase) :
    ((l.map (backward t)).map norm).prod ≤ 2 ^ l.length * (l.map norm).prod := by
  induction l with
  | nil => simp
  | cons v l ih =>
    have hv := ((backward t).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (backward_norm ht) (norm_nonneg v))
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ]
    exact (mul_le_mul hv ih (prod_nonneg _) (by positivity)).trans_eq (by ring)

/-- Uniform bounds for the phase derivatives of all signed iterates in
the original coordinates with the exact weight of (2.8). -/
theorem signed_phase_bound_uniform (k₀ : Kernel) (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Kernel, k.γ = k₀.γ → k.T = k₀.T →
      ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold k → ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      ∀ l : List Phase, l.length = j → ∀ z,
      |InitialChain.mixed (fun w => picard (signedMap k d) n t w.1 w.2) l z| ≤
        C * (l.map norm).prod * paperWeight k j t z.1 z.2 := by
  obtain ⟨C,hC,H⟩ := signed_mixed_uniform k₀ hT j
  refine ⟨C * 2 ^ j,by positivity,fun k hg hL d hd hs n t ht l hl z => ?_⟩
  let g := picard (signedMap k d) n
  have he : (fun w : Phase => g t w.1 w.2) = fun w => signedField k d n t (backward t w) := by
    funext w
    simp only [g,signedField,moving,backward_apply,sub_add_cancel]
  change |InitialChain.mixed (fun w => g t w.1 w.2) l z| ≤ _
  rw [he,mixed_backward]
  have hb := backward_cost ⟨ht.1,ht.2.trans hT.le⟩ l
  rw [hl] at hb
  refine (H k hg hL d hd hs n t ht (l.map (backward t)) (by simp [hl]) (backward t z)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC) (Z_pos ..).le).trans_eq ?_
  rw [backward_apply,paperWeight]
  ring

/-- Signed iterates converge uniformly to the moving solution, on every slab. -/
theorem signed_moving_uniform {k : Kernel} {d T : ℝ} {f : Gas} (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) :
    TendstoUniformlyOn
      (fun n (p : ℝ × Phase) => signedField k d n p.1 p.2)
      (fun p => moving f p.1 p.2) atTop (Icc 0 T ×ˢ univ) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have h : Tendsto (fun n : ℕ => 2 * d * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * d)
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn
  intro p _
  rw [dist_comm,Real.dist_eq]
  exact ((hf.signed_picard_gap hd hs n _ _ _).trans
    (mul_le_of_le_one_right (by positivity) (envelope_le_one _ _ _ _))).trans_lt hn


/-- Every mixed phase derivative converges on compact cylinders in
characteristic coordinates, without taking a subsequence. -/
theorem signed_derivatives_converge (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hT : T < 1)
    (l : List Phase) {K : Set Phase} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n (p : ℝ × Phase) => InitialChain.mixed (signedField k d n p.1) l p.2)
      (fun p => InitialChain.mixed (moving f p.1) l p.2) atTop (Icc 0 T ×ˢ K) :=
  phase_diff_uniform (signed_moving_uniform hf hd hs) (signed_differences k hd hs hT) l hK

/-- Uniformity of time continuity on compact phase sets, independent of
the iterate index and valid up to both time endpoints. -/
theorem signed_time_equicontinuous (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (hT : T < 1)
    (l : List Phase) {K : Set Phase} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |s-t| < δ → ∀ n : ℕ, ∀ z ∈ K,
      |InitialChain.mixed (signedField k d n s) l z -
        InitialChain.mixed (signedField k d n t) l z| < ε :=
  phase_diff_time_equicontinuous (fun n => signed_moving_continuous k hd hs n hT)
    (signed_moving_uniform hf hd hs) (signed_differences k hd hs hT) l hK hε

end BoltzmannSoft.Regular
