module

public import BoltzmannBlowup.Signed.Bounds
public import BoltzmannBlowup.Signed.Moving
public import BoltzmannBlowup.Signed.Limit
public import BoltzmannBlowup.Regularity.SharpPhysical

/-!
# Phase derivatives of the signed iterates

Section 2.5 after (2.7), `eq:product`. The sequence starting at zero
has bounds at every order, uniform in the iteration index, with exactly
the logarithmic profile and width of the paper. The mixed phase derivatives
converge uniformly on compact cylinders and are locally equicontinuous.
The proof passes through finite differences, avoiding an extraction of
subsequences. The principal results are `signed_phase_bound`,
`signed_derivatives_converge` and `signed_time_equicontinuous`.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Topology

namespace BoltzmannBlowup.Regular

variable {k : Kernel} {d T : ℝ} {f : Gas}

/-- The undamped Picard sequence in characteristic coordinates. -/
def signedField (k : Kernel) (d : ℝ) (n : ℕ) : Field :=
  moving (picard (signedMap k d) n)

/-- The signed iterates satisfy the recursion used in the uniform estimates. -/
theorem signed_scheme (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    (hT : T < 1) : SignedScheme k d T (signedField k d) := by
  refine ⟨hd.le, fun _ _ _ => rfl, fun n t _ => signed_moving_bound k hd hs n t,
    fun n _ ht => signed_integrable_pair k hd hs n (ht.2.trans_lt hT),
    fun n _ ht => signed_collision_integrable k hd hs n (ht.2.trans (by linarith)),
    fun n _ ht => signed_moving_equation k hd hs n ⟨ht.1, ht.2.trans (by linarith)⟩⟩

/-- The same refinement of velocity decay applies to the entire sequence. -/
theorem SignedScheme.phase_family {G : ℕ → Field} (hG : SignedScheme k d T G) (hT : T < 1) :
    PhaseFamily k d T G := by
  refine ⟨hG.nonneg, hG.bound, hG.pair, hG.good hT, ?_⟩
  rintro (_ | n) t ht l z
  · exact Or.inl (hG.diff_zero ht l z)
  · exact Or.inr ⟨n, hG.diff_step n ht l z⟩

/-- The polynomial Gaussian estimate for all forward differences, uniform
in the iteration index. -/
theorem signed_differences (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ t ∈ Icc 0 T, ∀ l : List Phase,
      l.length = j → Small l → ∀ z : Phase,
      |diff (signedField k d n t) l z| ≤
        C * (l.map norm).prod * radius z ^ j * Real.exp (-(‖Y z‖ ^ 2) / 4) :=
  uniform_phase_difference_bound ((signed_scheme k hd hs hT).good hT j) hT

/-- All mixed phase derivatives exist and are jointly continuous on each slab. -/
theorem signed_jets (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    (hT : T < 1) (n : ℕ) : PhaseJets T (signedField k d n) := by
  have hb (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ l : List Phase,
      l.length = j → Small l → ∀ z : Phase,
      |diff (signedField k d n t) l z| ≤
        C * (l.map norm).prod * radius z ^ j * Real.exp (-(‖Y z‖ ^ 2) / 4) := by
    obtain ⟨C, hC, h⟩ := signed_differences k hd hs hT j
    exact ⟨C, hC, h n⟩
  have hj := phase_diff_smooth (signed_moving_continuous k hd hs n hT) hb
  refine ⟨fun l => ?_,fun l h t ht z => (hj l).2.1 t ht z h⟩
  obtain ⟨hc, _, C, hC, h⟩ := hj l
  exact ⟨hc, C, hC, l.length, h⟩

/-- Uniform bounds for the phase derivatives of all signed iterates with
the precise profile, width and Gaussian of §2.5 after (2.7). -/
theorem signed_phase_bound (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    (h₀ : 0 ≤ T) (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length = j → ∀ z,
      |InitialChain.mixed (fun w => picard (signedMap k d) n t w.1 w.2) l z| ≤
        C * (l.map norm).prod * paperWeight k j t (backward t z) := by
  obtain ⟨C,hC,H⟩ := ((signed_scheme k hd hs hT).phase_family hT).sharp h₀ hT j
    (3/4) (by norm_num) (by linarith only [hT])
  refine ⟨C * 2 ^ j,by positivity,fun n t ht l hl z => ?_⟩
  have h := (cascade_self _).jet_bound (signed_jets k hd hs hT n) hT ht j (H n t ht)
  let g := picard (signedMap k d) n
  have he : (fun w : Phase => g t w.1 w.2) = fun w => moving g t (backward t w) := by
    funext w
    simp only [moving,backward,sub_add_cancel]
  change |InitialChain.mixed (fun w => g t w.1 w.2) l z| ≤ _
  rw [he,mixed_backward]
  have hb := backward_cost ⟨ht.1,ht.2.trans hT.le⟩ l
  rw [hl] at hb
  refine (h (l.map (backward t)) (by simp [hl]) (backward t z)).trans ?_
  have hw := prod_nonneg l
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hb hC) (sharp_paper k j ht.1 le_rfl _)
    (sharpWeight_pos ..).le (by positivity)).trans_eq (by ring)

/-- Signed iterates converge uniformly to the moving solution, on every slab. -/
theorem signed_moving_uniform {k : Kernel} {d T : ℝ} {f : Gas} (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) :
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
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) (hT : T < 1)
    (l : List Phase) {K : Set Phase} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n (p : ℝ × Phase) => InitialChain.mixed (signedField k d n p.1) l p.2)
      (fun p => InitialChain.mixed (moving f p.1) l p.2) atTop (Icc 0 T ×ˢ K) :=
  phase_diff_uniform (signed_moving_uniform hf hd hs) (signed_differences k hd hs hT) l hK

/-- Uniformity of time continuity on compact phase sets, independent of
the iterate index and valid up to both time endpoints. -/
theorem signed_time_equicontinuous (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) (hT : T < 1)
    (l : List Phase) {K : Set Phase} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |s-t| < δ → ∀ n : ℕ, ∀ z ∈ K,
      |InitialChain.mixed (signedField k d n s) l z -
        InitialChain.mixed (signedField k d n t) l z| < ε :=
  phase_diff_time_equicontinuous (fun n => signed_moving_continuous k hd hs n hT)
    (signed_moving_uniform hf hd hs) (signed_differences k hd hs hT) l hK hε

end BoltzmannBlowup.Regular
