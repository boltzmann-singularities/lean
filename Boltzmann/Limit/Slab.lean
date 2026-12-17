module

public import Boltzmann.Limit.Kernel
public import Boltzmann.Construction.Uniform

/-!
# Weighted calculus on short time intervals

For the fixed regularisation in §4, `SmoothSlab` requires a uniform
weighted bound and joint continuity for every commuted field. No
constant here is assumed to be independent of the regularisation.

Section 4 (`sec:construction`).
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set
open scoped ContDiff

/-- A closed time interval contained in the full slab. -/
structure Subslab (s T : ℝ) : Prop where
  left : 0 ≤ s
  order : s ≤ T
  right : T ≤ 2

/-- A density with phase-smooth slices and bounded continuous words. -/
structure SmoothSlab (p s T : ℝ) (f : Gas) : Prop where
  smooth : ∀ t ∈ Icc s T, ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2)
  words : ∀ I, WeightedSlab p s T (word I f)

variable {p s T t B D : ℝ} {f g : Gas} {Q : ℕ → Gas → Gas → Gas}

/-- Inclusion in the time domain of the equation. -/
theorem Subslab.subset (h : Subslab s T) : Icc s T ⊆ Icc (0 : ℝ) 2 :=
  Icc_subset_Icc h.left h.right

/-- Enlarging the constant in a slice estimate. -/
theorem SliceBound.mono (h : SliceBound p t B f) (hBD : B ≤ D) : SliceBound p t D f :=
  fun x v => (h x v).trans (mul_le_mul_of_nonneg_right hBD (W_pos _ _ _ _).le)

/-- Addition of slice estimates. -/
theorem SliceBound.add (hf : SliceBound p t B f) (hg : SliceBound p t D g) :
    SliceBound p t (B + D) (f + g) := by
  intro x v
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf x v) (hg x v))

/-- Subtraction of slice estimates. -/
theorem SliceBound.sub (hf : SliceBound p t B f) (hg : SliceBound p t D g) :
    SliceBound p t (B + D) (f - g) := by
  intro x v
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (hf x v) (hg x v))

/-- The factor in a scaled bound is the absolute value of the scalar. -/
theorem SliceBound.smul (hf : SliceBound p t B f) (c : ℝ) :
    SliceBound p t (|c| * B) (c • f) := by
  intro x v
  change |c * f t x v| ≤ _
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf x v) (abs_nonneg _)

/-- Weighted bounds depend only on a slice. -/
theorem SliceBound.congr (hf : SliceBound p t B f) (he : f t = g t) : SliceBound p t B g :=
  fun x v => by rw [← he]; exact hf x v

/-- Word concatenation acts by successive application. -/
theorem word_append_apply (I J : List TransportField) (f : Gas) :
    word (I ++ J) f = word I (word J f) := by
  simp only [word, List.foldr_append]

/-- The empty word gives the underlying continuous bounded density. -/
theorem KernelSmooth.slice (h : KernelSmooth p t f) : KernelSlice p t f :=
  ⟨h.smooth.continuous, h.bound []⟩

/-- Commuting a word preserves the fixed-time assumptions. -/
theorem KernelSmooth.commute (h : KernelSmooth p t f) (I : List TransportField) :
    KernelSmooth p t (word I f) := by
  refine ⟨word_contDiff h.smooth I, ?_⟩
  intro J
  rw [← word_append_apply]
  exact h.bound _

/-- A jointly continuous weighted density gives a bounded continuous slice. -/
theorem WeightedSlab.slice (h : WeightedSlab p s T f) (ht : t ∈ Icc s T) :
    KernelSlice p t f := by
  obtain ⟨B, hB, hb⟩ := h.bound
  exact ⟨h.continuous.comp_continuous (continuous_const.prodMk continuous_id)
    (fun z => ⟨ht, mem_univ z⟩), B, hB, hb t ht⟩

/-- Every trajectory is continuous up to both interval boundaries. -/
theorem WeightedSlab.line (h : WeightedSlab p s T f) (y v : Vel) :
    ContinuousOn (fun t => f t (y + t • v) v) (Icc s T) :=
  h.continuous.comp (f := fun r => (r, y + r • v, v))
    (by fun_prop) (fun _ hr => ⟨hr, mem_univ _⟩)

/-- Weighted continuity is unchanged when restricting the time interval. -/
theorem WeightedSlab.mono (h : WeightedSlab p s T f) {s' T' : ℝ}
    (hs : s ≤ s') (hT : T' ≤ T) : WeightedSlab p s' T' f := by
  have hi := Icc_subset_Icc hs hT
  obtain ⟨B, hB, hb⟩ := h.bound
  exact ⟨h.continuous.mono (prod_mono_left hi), B, hB, fun t ht => hb t (hi ht)⟩

/-- Weighted continuity depends only on the closed subslab. -/
theorem WeightedSlab.congr (h : WeightedSlab p s T f) (he : ∀ t ∈ Icc s T, f t = g t) :
    WeightedSlab p s T g := by
  obtain ⟨B, hB, hb⟩ := h.bound
  refine ⟨h.continuous.congr ?_, B, hB, fun t ht => (hb t ht).congr (he t ht)⟩
  intro z hz
  simp only [he z.1 hz.1]

/-- Addition preserves weighted continuity. -/
theorem WeightedSlab.add (hf : WeightedSlab p s T f) (hg : WeightedSlab p s T g) :
    WeightedSlab p s T (f + g) := by
  obtain ⟨B, hB, hb⟩ := hf.bound
  obtain ⟨D, hD, hd⟩ := hg.bound
  exact ⟨hf.continuous.add hg.continuous, B + D, add_nonneg hB hD,
    fun t ht => (hb t ht).add (hd t ht)⟩

/-- Scaling preserves weighted continuity. -/
theorem WeightedSlab.smul (hf : WeightedSlab p s T f) (c : ℝ) :
    WeightedSlab p s T (c • f) := by
  obtain ⟨B, hB, hb⟩ := hf.bound
  exact ⟨continuousOn_const.mul hf.continuous, |c| * B, by positivity,
    fun t ht => (hb t ht).smul c⟩

/-- Boundedness and continuity of every regularised collision kernel. -/
theorem SmoothKernel.weighted (h : SmoothKernel p Q) (hT : Subslab s T)
    (hf : WeightedSlab p s T f) (hg : WeightedSlab p s T g) (j : ℕ) :
    WeightedSlab p s T (Q j f g) := by
  obtain ⟨B, hB, hb⟩ := hf.bound
  obtain ⟨D, hD, hd⟩ := hg.bound
  obtain ⟨C, hC, hc⟩ := h.bound j
  exact ⟨h.continuous j s T hT.left hT.order hT.right f g hf hg, C * B * D, by positivity,
    fun t ht => hc t (hT.subset ht) f g B D hB hD (hf.slice ht).continuous
      (hg.slice ht).continuous (hb t ht) (hd t ht)⟩

/-- Restriction to a single time of a smooth density with bounded words. -/
theorem SmoothSlab.slice (hf : SmoothSlab p s T f) (ht : t ∈ Icc s T) :
    KernelSmooth p t f :=
  ⟨hf.smooth t ht, fun I => ((hf.words I).slice ht).bound⟩

/-- The weighted smooth class is stable under commuting any further word. -/
theorem SmoothSlab.commute (h : SmoothSlab p s T f) (I : List TransportField) :
    SmoothSlab p s T (word I f) := by
  refine ⟨fun t ht => word_contDiff (h.smooth t ht) I, ?_⟩
  intro J
  rw [← word_append_apply]
  exact h.words _

end Boltzmann
