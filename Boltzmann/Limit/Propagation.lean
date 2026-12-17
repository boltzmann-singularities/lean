module

public import Boltzmann.Limit.WordContinuity
public import Boltzmann.Existence.Mild
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fixed-kernel propagation on the interval of existence

In §4 one continues the solution as long as its weighted order-zero norm
is bounded. The local construction in `SmoothIteration.solution` has a
step size depending only on this norm and the fixed kernel. A finite
iteration therefore propagates the full smooth class up to the original
endpoint, without a loss of time as the number of commutations grows.

Section 4 (`sec:construction`). See `Regularized.smoothSlab` and `Regularized.word_transport`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set MeasureTheory
open scoped ContDiff

variable {p s t T : ℝ} {g₀ : Vel → Vel → ℝ} {f g : Gas} {Q : ℕ → Gas → Gas → Gas}
  {a : ℝ → ℝ} {μ : Measure ℝ}

/-- The regularised solution is a weighted continuous profile on every subslab. -/
theorem Regularized.weightedSlab (h : Regularized p a μ g₀ T f) : WeightedSlab p 0 T f :=
  ⟨h.continuous, h.bounded⟩

/-- The regularised equation with arbitrary starting time, in integral form. -/
theorem Regularized.phaseStep_eq (h : Regularized p a μ g₀ T f) (hT : T ∈ Icc (0 : ℝ) 2)
    (hQ : SmoothKernel p Q)
    (he : ∀ F t x v, Q 0 F F t x v = carleman a μ (F t x) (F t x) v)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    f t = phaseStep s f (Q 0 f f) t := by
  have hw := h.weightedSlab
  have hq := hQ.weighted ⟨le_rfl, hT.1, hT.2⟩ hw hw 0
  have hi : Icc s t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc hs ht
  have hd (y v : Vel) (r : ℝ) (hr : r ∈ Ioo s t) :
      HasDerivAt (fun b => f b (y + b • v) v) (Q 0 f f r (y + r • v) v) r := by
    rw [he]
    exact (h.transport r (hi (Ioo_subset_Icc_self hr)) y v).hasDerivAt
      (Icc_mem_nhds (hs.trans_lt hr.1) (hr.2.trans_le ht))
  funext x v
  let y := x - t • v
  have hq' := (hq.line y v).mono hi
  rw [← uIcc_of_le hst] at hq'
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
    ((hw.line y v).mono hi) (hd y v) hq'.intervalIntegrable
  change f t x v = f s (y + s • v) v + ∫ r in s..t, Q 0 f f r (y + r • v) v
  rw [hI, add_sub_cancel, show y + t • v = x from sub_add_cancel _ _]

/-- The fixed-time hypothesis depends only on the given slice. -/
theorem KernelSmooth.congr (hf : KernelSmooth p t f) (he : f t = g t) :
    KernelSmooth p t g := by
  refine ⟨?_, fun I => ?_⟩
  · simp only [← he]
    exact hf.smooth
  · obtain ⟨B, hB, hb⟩ := hf.bound I
    exact ⟨B, hB, hb.congr (word_congr he I)⟩

private theorem smoothSlab_self (hp : 0 ≤ p) (hg : KernelSmooth p s g) :
    SmoothSlab p s s g := by
  refine smoothSlab_of_bounded hp ?_ ?_ ?_
  · intro t ht
    rw [le_antisymm ht.2 ht.1]
    exact hg.smooth
  · have hc : Continuous (fun z : ℝ × Vel × Vel => g s z.2.1 z.2.2) :=
      hg.smooth.continuous.comp continuous_snd
    refine hc.continuousOn.congr fun z hz => ?_
    simp only [le_antisymm hz.1.2 hz.1.1]
  · intro I
    obtain ⟨B, hB, hb⟩ := hg.bound I
    refine ⟨B, hB, fun t ht => ?_⟩
    rw [le_antisymm ht.2 ht.1]
    exact hb

/-- Joining adjacent intervals preserves weighted bounds at every order. -/
theorem SmoothSlab.join (hp : 0 ≤ p) (hc : WeightedSlab p 0 T f)
    (h₁ : SmoothSlab p 0 s f) (h₂ : SmoothSlab p s T f) :
    SmoothSlab p 0 T f := by
  refine smoothSlab_of_bounded hp ?_ hc.continuous ?_
  · intro r hr
    rcases le_total r s with hl | hr'
    · exact h₁.smooth r ⟨hr.1, hl⟩
    · exact h₂.smooth r ⟨hr', hr.2⟩
  · intro I
    obtain ⟨B, hB, hb⟩ := (h₁.words I).bound
    obtain ⟨D, _, hd⟩ := (h₂.words I).bound
    refine ⟨max B D, hB.trans (le_max_left _ _), fun r hr => ?_⟩
    rcases le_total r s with hl | hr'
    · exact (hb r ⟨hr.1, hl⟩).mono (le_max_left _ _)
    · exact (hd r ⟨hr', hr.2⟩).mono (le_max_right _ _)

/-- Phase smoothness and the weighted bounds of every word persist throughout
the interval of existence of a regularised solution. -/
theorem Regularized.smoothSlab (h : Regularized p a μ g₀ T f) (hT : T ∈ Icc (0 : ℝ) 2)
    (hp : 0 ≤ p) (hg : KernelSmooth p 0 (fun _ => g₀)) (hQ : SmoothKernel p Q)
    (he : ∀ F t x v, Q 0 F F t x v = carleman a μ (F t x) (F t x) v) :
    SmoothSlab p 0 T f := by
  have hi : KernelSmooth p 0 f :=
    hg.congr (funext fun x => funext fun v => (h.initial x v).symm)
  obtain ⟨B, hB, hb⟩ := h.weightedSlab.bound
  obtain ⟨C, hC, hc⟩ := hQ.bound 0
  let M := 2 * (B + 1)
  have hM : 0 < M := by unfold M; positivity
  have hB₀ : B ≤ M / 2 := by unfold M; linarith
  let δ := (1 / 2) / (2 * C * M)
  have hδ : 0 < δ := by unfold δ; positivity
  have step (s b : ℝ) (hs : 0 ≤ s) (hsb : s ≤ b) (hb' : b ≤ T) (hlen : b - s ≤ δ)
      (hprev : SmoothSlab p 0 s f) : SmoothSlab p 0 b f := by
    have hiter : SmoothIteration p s b C M Q f :=
      ⟨⟨hs, hsb, hb'.trans hT.2⟩, hQ, hc, hC, hM,
        hprev.slice ⟨hs, le_rfl⟩, (hb s ⟨hs, hsb.trans hb'⟩).mono hB₀,
        (le_div_iff₀ (by positivity : 0 < 2 * C * M)).mp hlen⟩
    apply SmoothSlab.join hp (h.weightedSlab.mono le_rfl hb') hprev
    exact hiter.solution hp (h.weightedSlab.mono hs hb')
      (fun r hr => (hb r ⟨hs.trans hr.1, hr.2.trans hb'⟩).mono
        (hB₀.trans (by linarith)))
      (fun _ hr => h.phaseStep_eq hT hQ he hs hr.1 (hr.2.trans hb'))
  have aux (n : ℕ) (b : ℝ) (hb₀ : 0 ≤ b) (hbt : b ≤ T) (hbn : b ≤ n * δ) :
      SmoothSlab p 0 b f := by
    induction n generalizing b with
    | zero =>
      rw [Nat.cast_zero, zero_mul] at hbn
      rw [le_antisymm hbn hb₀]
      exact smoothSlab_self hp hi
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul] at hbn
      let r := min b (n * δ)
      have hr : 0 ≤ r := le_min hb₀ (by positivity)
      have hrb : r ≤ b := min_le_left _ _
      refine step r b hr hrb hbt ?_ (ih r hr (hrb.trans hbt) (min_le_right _ _))
      rw [sub_le_comm]
      exact le_min (sub_le_self b hδ.le) (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt (T / δ)
  exact aux n T hT.1 le_rfl ((div_lt_iff₀ hδ).mp hn).le

/-- Integrating or differentiating the regularised equation along characteristics
commutes with any word. This includes the one-sided endpoint derivatives. -/
theorem Regularized.word_transport (h : Regularized p a μ g₀ T f)
    (hT : T ∈ Icc (0 : ℝ) 2) (hf : SmoothSlab p 0 T f) (hQ : SmoothKernel p Q)
    (he : ∀ F t x v, Q 0 F F t x v = carleman a μ (F t x) (F t x) v)
    (I : List TransportField) (ht : t ∈ Icc (0 : ℝ) T) (y v : Vel) :
    HasDerivWithinAt (fun r => word I f r (y + r • v) v)
      ((KernelExpr.expand 0 I).eval Q f f t (y + t • v) v) (Icc 0 T) t := by
  have hs : Subslab 0 T := ⟨le_rfl, hT.1, hT.2⟩
  have hq := hQ.smoothSlab hs hf hf 0
  let q := word I (Q 0 f f)
  have hc : ContinuousOn (fun r => q r (y + r • v) v) (Icc 0 T) := (hq.words I).line y v
  have hi : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  have : Fact (t ∈ Icc (0 : ℝ) T) := ⟨ht⟩
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 T)
    (hc.mono hi).intervalIntegrable (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
    (hc t ht)
  rw [← hQ.word_eq (hs.subset ht) (hf.slice ht) (hf.slice ht) 0 I]
  refine (hd.const_add (movingFrame (word I f) 0 (y, v))).congr ?_ ?_
  · intro r hr
    rw [word_congr (h.phaseStep_eq hT hQ he le_rfl hr.1 hr.2) I,
      word_phaseStep (hf.slice ⟨le_rfl, hT.1⟩) hq hr]
    simp only [phaseStep, add_sub_cancel_right, q, movingFrame]
  · rw [word_congr (h.phaseStep_eq hT hQ he le_rfl ht.1 ht.2) I,
      word_phaseStep (hf.slice ⟨le_rfl, hT.1⟩) hq ht]
    simp only [phaseStep, add_sub_cancel_right, q, movingFrame]

end Boltzmann
