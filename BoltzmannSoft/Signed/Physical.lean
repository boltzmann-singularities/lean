module

public import BoltzmannSoft.Signed.Regularity
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Local convergence in the original phase coordinates

In §2.4 after `eq:product` (2.8) the phase derivatives are taken at fixed
position and velocity. The inverse free shear turns each direction into
a sum of two fixed directions with time-dependent coefficients.
Theorem `signed_physical_derivatives_converge` transports convergence to
the original coordinates by expanding one direction at a time.
Theorem `signed_physical_time_equicontinuous` uses compactness of the
convergent sequence of continuous functions on each compact cylinder.
The bound on the limit, uniform in angular density and amplitude, is
`phase_bound_uniform`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace BoltzmannSoft.Regular

variable {k : Kernel} {d T t : ℝ} {f : Gas} {F : Field}

private theorem mixed_differentiable (hb : PhaseBounds k F T 0) (ht : t ∈ Icc 0 T)
    (l : List Phase) : Differentiable ℝ (InitialChain.mixed (F t) l) := by
  have h : PhaseBounds k (fun s => InitialChain.mixed (F s) l) T l.length := by
    induction l with
    | nil => exact hb
    | cons v l ih => exact ih.deriv v
  exact h.differentiable ht

-- The direction being expanded can occur after an arbitrary fixed prefix.
private theorem mixed_split (hb : PhaseBounds k F T 0) (ht : t ∈ Icc 0 T)
    (r l : List Phase) (v : Phase) :
    InitialChain.mixed (F t) (r ++ backward t v :: l) =
      fun z => InitialChain.mixed (F t) (r ++ v :: l) z -
        t * InitialChain.mixed (F t) (r ++ (v.2,0) :: l) z := by
  induction r with
  | nil =>
    funext z
    have he : backward t v = v - t • (v.2, (0 : Vel)) := by
      ext <;> simp [backward_apply]
    have hd := mixed_differentiable hb ht l z
    simp only [List.nil_append, InitialChain.mixed, hd.lineDeriv_eq_fderiv, he,
      map_sub, map_smul, smul_eq_mul]
  | cons u r ih =>
    funext z
    simp only [List.cons_append, InitialChain.mixed, ih]
    have h₁ := ((mixed_differentiable hb ht (r ++ v :: l) z).lineDifferentiableAt
      (v := u)).hasLineDerivAt
    have h₂ := ((mixed_differentiable hb ht (r ++ (v.2,0) :: l) z).lineDifferentiableAt
      (v := u)).hasLineDerivAt
    unfold HasLineDerivAt at h₁ h₂
    exact (h₁.sub (h₂.const_mul t)).deriv

/-- A convergent sequence in the space of continuous functions, with the
underlying functions specified pointwise. -/
private def Converges {X : Type*} [TopologicalSpace X] (U : ℕ → X → ℝ) (V : X → ℝ) : Prop :=
  ∃ A : ℕ → C(X, ℝ), ∃ B : C(X, ℝ),
    (∀ n x, A n x = U n x) ∧ (∀ x, B x = V x) ∧ Tendsto A atTop (𝓝 B)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {U U' : ℕ → X → ℝ} {V V' : X → ℝ}

private theorem Converges.of_uniform (hc : ∀ n, Continuous (U n))
    (hu : TendstoUniformly U V atTop) : Converges U V :=
  ⟨fun n => ⟨_,hc n⟩, ⟨_,hu.continuous (Frequently.of_forall hc)⟩,
    fun _ _ => rfl, fun _ => rfl, ContinuousMap.tendsto_iff_tendstoUniformly.mpr hu⟩

private theorem Converges.sub_mul (h : Converges U V) (h' : Converges U' V')
    (a : C(X, ℝ)) :
    Converges (fun n x => U n x - a x * U' n x) (fun x => V x - a x * V' x) := by
  obtain ⟨A,B,hA,hB,hAB⟩ := h
  obtain ⟨A',B',hA',hB',hAB'⟩ := h'
  refine ⟨fun n => A n - a * A' n, B - a * B', ?_, ?_, hAB.sub (hAB'.const_mul a)⟩
  · exact fun n x => congrArg₂ (fun y z => y - a x * z) (hA n x) (hA' n x)
  · exact fun x => congrArg₂ (fun y z => y - a x * z) (hB x) (hB' x)

/-- The prefix records the directions already expanded, while the remaining
directions and the evaluation point are still transformed by the shear. -/
private def pulled (r l : List Phase) (G : Field) (p : ℝ × Phase) : ℝ :=
  InitialChain.mixed (G p.1) (r ++ l.map (backward p.1)) (backward p.1 p.2)

private theorem pulled_cons (hb : PhaseBounds k F T 0) (r l : List Phase) (v : Phase)
    (p : ℝ × Phase) (hp : p.1 ∈ Icc 0 T) :
    pulled r (v :: l) F p =
      pulled (r ++ [v]) l F p - p.1 * pulled (r ++ [(v.2,0)]) l F p := by
  simp only [pulled, List.map_cons, List.append_assoc, List.cons_append, List.nil_append]
  exact congrFun (mixed_split hb hp r _ v) _

private theorem pulled_moving (l : List Phase) (g : Gas) (p : ℝ × Phase) :
    pulled [] l (moving g) p =
      InitialChain.mixed (fun w => g p.1 w.1 w.2) l p.2 := by
  rw [pulled, List.nil_append, ← mixed_backward]
  simp only [moving, backward_apply, sub_add_cancel]

private theorem signed_pulled (hf : IsMildFixedPoint k d f) (hd : 0 < d)
    (hs : d ≤ SmallData.threshold k) (hT : T < 1) {K : Set Phase} (hK : IsCompact K)
    (r l : List Phase) :
    Converges (fun n (p : ↥(Icc 0 T ×ˢ K)) => pulled r l (signedField k d n) p)
      (fun p => pulled r l (moving f) p) := by
  let S := Icc 0 T ×ˢ K
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_Icc.prod hK)
  induction l generalizing r with
  | nil =>
    let P := fun p : S => (p.1.1, backward p.1.1 p.1.2)
    have hP : Continuous P := by simp only [P,backward_apply]; fun_prop
    simp only [pulled, List.map_nil, List.append_nil]
    refine Converges.of_uniform (fun n => ?_) ?_
    · exact ((signed_jets k hd hs hT n).tame r).cont.comp_continuous hP
        (fun p => ⟨p.2.1,mem_univ _⟩)
    · have hL := isCompact_range hP.snd
      have hu := (signed_derivatives_converge hf hd hs hT r hL).comp P
      exact tendstoUniformlyOn_univ.mp (hu.mono
        (fun p _ => ⟨p.2.1,mem_range_self p⟩))
  | cons v l ih =>
    have hF (n : ℕ) : PhaseBounds k (signedField k d n) T 0 := by
      intro j
      obtain ⟨C,hC,h⟩ := signed_differences k hd hs hT j
      exact ⟨C,hC,by simpa only [zero_add] using h n⟩
    have hg : PhaseBounds k (moving f) T 0 := by
      exact phase_diff_limit_bounds (signed_moving_uniform hf hd hs) (signed_differences k hd hs hT)
    let a : C(S, ℝ) := ⟨fun p => p.1.1, continuous_subtype_val.fst⟩
    have hc := (ih (r ++ [v])).sub_mul (ih (r ++ [(v.2,0)])) a
    have h₁ (n : ℕ) (p : S) := pulled_cons (hF n) r l v p p.2.1
    have h₂ (p : S) := pulled_cons hg r l v p p.2.1
    simp only [h₁,h₂]
    exact hc

private theorem signed_physical_maps (hf : IsMildFixedPoint k d f) (hd : 0 < d)
    (hs : d ≤ SmallData.threshold k) (hT : T < 1)
    (l : List Phase) {K : Set Phase} (hK : IsCompact K) :
    Converges (fun n (p : ↥(Icc 0 T ×ˢ K)) =>
      InitialChain.mixed (fun w => picard (signedMap k d) n p.1.1 w.1 w.2) l p.1.2)
      (fun p => InitialChain.mixed (fun w => f p.1.1 w.1 w.2) l p.1.2) := by
  simpa only [signedField, pulled_moving] using signed_pulled hf hd hs hT hK [] l

/-- In physical coordinates the full signed sequence converges with all
mixed phase derivatives, uniformly on each compact pre-focus cylinder. -/
theorem signed_physical_derivatives_converge (hf : IsMildFixedPoint k d f) (hd : 0 < d)
    (hs : d ≤ SmallData.threshold k) (hT : T < 1)
    (l : List Phase) {K : Set Phase} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n (p : ℝ × Phase) =>
        InitialChain.mixed (fun w => picard (signedMap k d) n p.1 w.1 w.2) l p.2)
      (fun p => InitialChain.mixed (fun w => f p.1 w.1 w.2) l p.2) atTop (Icc 0 T ×ˢ K) := by
  let : CompactSpace ↥(Icc 0 T ×ˢ K) := isCompact_iff_compactSpace.mp (isCompact_Icc.prod hK)
  obtain ⟨A,B,hA,hB,hu⟩ := signed_physical_maps hf hd hs hT l hK
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp hu) ε hε] with n hn
  intro p hp
  simpa only [hA,hB] using hn ⟨p,hp⟩

/-- At fixed physical position and velocity, every mixed phase derivative
of the signed iterates has a common time modulus on compact phase sets,
including the endpoints of the slab, as required in §2.4 after (2.8). -/
theorem signed_physical_time_equicontinuous (hf : IsMildFixedPoint k d f) (hd : 0 < d)
    (hs : d ≤ SmallData.threshold k) (hT : T < 1)
    (l : List Phase) {K : Set Phase} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |s-t| < δ → ∀ n : ℕ, ∀ z ∈ K,
      |InitialChain.mixed (fun w => picard (signedMap k d) n s w.1 w.2) l z -
        InitialChain.mixed (fun w => picard (signedMap k d) n t w.1 w.2) l z| < ε := by
  let S := Icc 0 T ×ˢ K
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_Icc.prod hK)
  obtain ⟨A,B,hA,_,hu⟩ := signed_physical_maps hf hd hs hT l hK
  have hc : Continuous (fun p : C(S, ℝ) × S => p.1 p.2) := continuous_eval
  have he := (hu.isCompact_insert_range.prod isCompact_univ).uniformContinuousOn_of_continuous
    hc.continuousOn
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp he ε hε
  refine ⟨δ,hδ,fun s hs t ht hst n z hz => ?_⟩
  let x : S := ⟨(s,z),hs,hz⟩
  let y : S := ⟨(t,z),ht,hz⟩
  have hxy : dist x y < δ := by
    change dist (s,z) (t,z) < δ
    simpa only [Prod.dist_eq, dist_self, max_lt_iff, Real.dist_eq] using And.intro hst hδ
  have hA' : A n ∈ insert B (range A) := mem_insert_of_mem _ (mem_range_self n)
  have hx := hd (A n,x) ⟨hA',mem_univ _⟩ (A n,y) ⟨hA',mem_univ _⟩
    (by simpa only [Prod.dist_eq, dist_self, max_lt_iff] using And.intro hδ hxy)
  simpa only [hA, Real.dist_eq] using hx

/-- The physical derivative estimates pass to the limit with constants
uniform in the angular kernel and the initial amplitude. -/
theorem phase_bound_uniform (k₀ : Kernel) (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Kernel, k.γ = k₀.γ → k.T = k₀.T →
      ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold k → ∀ f : Gas, IsMildFixedPoint k d f →
      ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length = j → ∀ z,
      |InitialChain.mixed (fun w => f t w.1 w.2) l z| ≤
        C * (l.map norm).prod * paperWeight k j t z.1 z.2 := by
  obtain ⟨C,hC,h⟩ := signed_phase_bound_uniform k₀ hT j
  refine ⟨C,hC,fun k hg hL d hd hs f hf t ht l hl z => ?_⟩
  have hu := signed_physical_derivatives_converge hf hd hs hT l
    (isCompact_singleton (x := z))
  exact le_of_tendsto (hu.tendsto_at (x := (t,z)) ⟨ht,mem_singleton _⟩).abs
    (Eventually.of_forall fun n => h k hg hL d hd hs n t ht l hl z)

end BoltzmannSoft.Regular
