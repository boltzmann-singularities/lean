module

public import BoltzmannSoft.Signed.Coordinate

/-!
# Weighted supremum of mixed phase derivatives

Section 2.4 after `eq:product` (2.8). The quantity `signedMaximum` is
Mⱼⁿ in the physical coordinates of the paper, the supremum over phase
points and all ordered coordinate derivatives of order j. Theorems
`signedMaximum_uniform` and `signedMaximum_integrable` guarantee finiteness
and time integrability. The proof writes each strict superlevel set of
the supremum as a union of open sets, so no countability assumption on
the set of phase points is needed.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff

namespace BoltzmannSoft.Regular

variable {d T t : ℝ} {j n : ℕ} {k : Kernel}

/-- The nth signed iterate in physical phase space. -/
def signedSlice (k : Kernel) (d : ℝ) (n : ℕ) : Field :=
  fun t z => picard (signedMap k d) n t z.1 z.2

/-- A list of phase-space coordinate vectors. -/
def coordinates (r : Fin j → PhaseIndex) : List Phase :=
  List.ofFn (phaseAxis ∘ r)

/-- The number of directions is the order. -/
theorem coordinates_length (r : Fin j → PhaseIndex) : (coordinates r).length = j :=
  List.length_ofFn

/-- Coordinate vectors have unit length. -/
theorem coordinates_prod (r : Fin j → PhaseIndex) : ((coordinates r).map norm).prod = 1 := by
  simp [coordinates, List.map_ofFn, Function.comp_def, phaseAxis_norm]

/-- Absolute value of a physical coordinate derivative normalised by Zⱼ. -/
def signedQuotient (k : Kernel) (d : ℝ) (n j : ℕ) (t : ℝ)
    (p : (Fin j → PhaseIndex) × Phase) : ℝ :=
  |jet (signedSlice k d n) (coordinates p.1) t p.2| / paperWeight k j t p.2.1 p.2.2

/-- The weighted supremum Mⱼⁿ(t) of §2.4. -/
def signedMaximum (k : Kernel) (d : ℝ) (n j : ℕ) (t : ℝ) : ℝ :=
  sSup (range (signedQuotient k d n j t))

/-- Changing to characteristic coordinates. -/
theorem signedSlice_eq (k : Kernel) (d : ℝ) (n : ℕ) (t : ℝ) :
    signedSlice k d n t = fun w => signedField k d n t (backward t w) := by
  funext w
  simp only [signedSlice, signedField, moving, backward_apply, sub_add_cancel]

private theorem signed_smooth (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (n : ℕ) (hT : T < 1) :
    (∀ i : ℕ, ContinuousOn (fun p : ℝ × Phase => iteratedFDeriv ℝ i (signedField k d n p.1) p.2)
      (Icc 0 T ×ˢ univ)) ∧ ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (signedField k d n t) := by
  refine phase_frechet_smooth (k := k) (signed_moving_continuous k hd hs n hT) fun i => ?_
  obtain ⟨C,hC,h⟩ := signed_differences k hd hs hT i
  exact ⟨C,hC,h n⟩

/-- The physical slice at each time is smooth. -/
theorem signedSlice_smooth (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (n : ℕ) (ht : t ∈ Ico (0:ℝ) 1) : ContDiff ℝ ∞ (signedSlice k d n t) := by
  rw [signedSlice_eq]
  exact ((signed_smooth k hd hs n ht.2).2 t ⟨ht.1,le_rfl⟩).comp (backward t).contDiff

/-- The mixed phase derivatives vary continuously in time up to the endpoints. -/
theorem signedSlice_time_continuous (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (n : ℕ) (hT : T < 1) (u : Fin j → Phase) (z : Phase) :
    ContinuousOn (fun t => jet (signedSlice k d n) (List.ofFn u) t z) (Icc 0 T) := by
  obtain ⟨hc,hs'⟩ := signed_smooth k hd hs n hT
  have hA := (hc j).comp (f := fun t => (t,backward t z))
    (by simp only [backward_apply]; fun_prop) (fun t ht => ⟨ht, mem_univ _⟩)
  have hB : Continuous (fun t => (backward t) ∘ u) := by
    simp only [Function.comp_def,backward_apply]
    fun_prop
  refine (hA.eval hB.continuousOn).congr ?_
  intro t ht
  simp only [jet, signedSlice_eq, mixed_backward, List.map_ofFn, Function.comp_apply,
    iteratedFDeriv_mixed (hs' t ht)]

/-- Each quotient is continuous on every closed pre-focus slab. -/
theorem signedQuotient_continuous (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (n j : ℕ) (hT : T < 1) (p : (Fin j → PhaseIndex) × Phase) :
    ContinuousOn (fun t => signedQuotient k d n j t p) (Icc 0 T) := by
  have hu := signedSlice_time_continuous k hd hs n hT (phaseAxis ∘ p.1) p.2
  have hw : Continuous (fun t => paperWeight k j t p.2.1 p.2.2) :=
    (continuous_Z k j (1/2)).comp (show Continuous (fun t : ℝ => (p.2.1 - t • p.2.2,p.2.2))
      by fun_prop)
  exact hu.abs.div hw.continuousOn fun _ _ => (Z_pos ..).ne'

/-- A bound independent of the iteration index, amplitude and angular law. -/
theorem signedQuotient_uniform (k₀ : Kernel) (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Kernel, k.γ = k₀.γ → k.T = k₀.T →
      ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold k → ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      ∀ p, signedQuotient k d n j t p ≤ C := by
  obtain ⟨C,hC,H⟩ := signed_phase_bound_uniform k₀ hT j
  refine ⟨C,hC,fun k hg hL d hd hs n t ht p => (div_le_iff₀ (Z_pos ..)).mpr ?_⟩
  have h := H k hg hL d hd hs n t ht (coordinates p.1) (coordinates_length _) p.2
  rw [coordinates_prod,mul_one] at h
  exact h

/-- Finiteness of each weighted supremum. -/
theorem signedQuotient_bounded (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (n j : ℕ) (ht : t ∈ Ico (0:ℝ) 1) : BddAbove (range (signedQuotient k d n j t)) := by
  obtain ⟨C,_,H⟩ := signedQuotient_uniform k ht.2 j
  exact ⟨C,forall_mem_range.mpr (H k rfl rfl d hd hs n t ⟨ht.1,le_rfl⟩)⟩

/-- The maximum is nonnegative. -/
theorem signedMaximum_nonneg (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (n j : ℕ) (ht : t ∈ Ico (0:ℝ) 1) : 0 ≤ signedMaximum k d n j t := by
  let p : (Fin j → PhaseIndex) × Phase := (fun _ => .inl 0,0)
  have hp : 0 ≤ signedQuotient k d n j t p := div_nonneg (abs_nonneg _) (Z_pos ..).le
  exact hp.trans (le_csSup (signedQuotient_bounded k hd hs n j ht) (mem_range_self p))

/-- Mⱼⁿ is bounded on each slab, uniformly in n and the angular density. -/
theorem signedMaximum_uniform (k₀ : Kernel) (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Kernel, k.γ = k₀.γ → k.T = k₀.T →
      ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold k → ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      signedMaximum k d n j t ≤ C := by
  obtain ⟨C,hC,H⟩ := signedQuotient_uniform k₀ hT j
  exact ⟨C,hC,fun k hg hL d hd hs n t ht =>
    csSup_le (range_nonempty _) (forall_mem_range.mpr (H k hg hL d hd hs n t ht))⟩

/-- Integrability in time of Mⱼⁿ on every closed pre-focus slab.
The supremum of the continuous functions is lower semicontinuous. -/
theorem signedMaximum_integrable (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (n j : ℕ) (hT₀ : 0 ≤ T) (hT : T < 1) :
    IntegrableOn (signedMaximum k d n j) (Icc 0 T) := by
  let c := fun t : ℝ => min (max t 0) T
  have hc : Continuous c := by unfold c; fun_prop
  have hm (t : ℝ) : c t ∈ Icc 0 T :=
    ⟨le_min (le_max_right _ _) hT₀,min_le_right _ _⟩
  have hm' (t : ℝ) : c t ∈ Ico (0:ℝ) 1 := ⟨(hm t).1,(hm t).2.trans_lt hT⟩
  let M := signedMaximum k d n j
  have hmeas : Measurable (M ∘ c) := by
    refine measurable_of_Ioi fun a => ?_
    have he : M ∘ c ⁻¹' Ioi a = ⋃ p, {s | a < signedQuotient k d n j (c s) p} := by
      ext s
      change a < sSup (range (signedQuotient k d n j (c s))) ↔ _
      rw [lt_csSup_iff (signedQuotient_bounded k hd hs n j (hm' s)) (range_nonempty _)]
      simp
    rw [he]
    exact (isOpen_iUnion fun p => isOpen_lt continuous_const
      ((signedQuotient_continuous k hd hs n j hT p).comp_continuous hc hm)).measurableSet
  obtain ⟨C,_,H⟩ := signedMaximum_uniform k hT j
  have hi : IntegrableOn (M ∘ c) (Icc 0 T) := by
    refine (integrableOn_const (C := C) isCompact_Icc.measure_lt_top.ne).mono' hmeas.aestronglyMeasurable ?_
    refine Eventually.of_forall fun s => ?_
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (signedMaximum_nonneg k hd hs n j (hm' s))]
    exact H k rfl rfl d hd hs n (c s) (hm s)
  refine hi.congr_fun ?_ measurableSet_Icc
  intro s hs'
  simp only [Function.comp_apply, c, M, max_eq_left hs'.1,min_eq_left hs'.2]

end BoltzmannSoft.Regular
