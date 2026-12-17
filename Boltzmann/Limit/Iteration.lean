module

public import Boltzmann.Limit.StepCommute
public import Boltzmann.Existence.Forcing

/-!
# Uniform control of the smooth Picard iterates

At a fixed regularisation, take the time step using only the weighted
size of the given density and the undifferentiated collision norm. The
commutator formula from §4 places exactly two terms at the highest
word order, so induction bounds every order on that same time step.

Section 4 (`sec:construction`). See `KernelExpr.sequenceBound` and `SmoothIteration.words`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set
open scoped ContDiff

/-- A sequence bound in the weighted norm on a closed time subinterval. -/
def SequenceBound (p s T : ℝ) (A : ℕ → Gas) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ t ∈ Icc s T, SliceBound p t B (A n)

/-- Smooth Picard iteration, starting with homogeneous free transport. -/
def smoothIterates (Q : ℕ → Gas → Gas → Gas) (s : ℝ) (g : Gas) : ℕ → Gas
  | 0 => phaseStep s g 0
  | n + 1 => phaseStep s g (Q 0 (smoothIterates Q s g n) (smoothIterates Q s g n))

/-- The fixed-kernel iteration and its step-size condition. -/
structure SmoothIteration (p s T C M : ℝ) (Q : ℕ → Gas → Gas → Gas) (g : Gas) : Prop where
  interval : Subslab s T
  kernel : SmoothKernel p Q
  base : Picard.BilinearBound p C Q
  positive : 0 < C
  size : 0 < M
  initial : KernelSmooth p s g
  bound : SliceBound p s (M / 2) g
  short : (T - s) * (2 * C * M) ≤ 1 / 2

variable {p s T t C M : ℝ} {Q : ℕ → Gas → Gas → Gas} {g : Gas}

private theorem word_zero_eq (I : List TransportField) : word I (0 : Gas) = 0 := by
  induction I with
  | nil => rfl
  | cons Z I ih =>
    rw [word_cons, ih]
    funext t x v
    simp [TransportField.act]

private theorem zero_slice (p t : ℝ) : SliceBound p t 0 (0 : Gas) := by
  intro x v
  simp

private theorem zero_slab (p s T : ℝ) : SmoothSlab p s T 0 := by
  constructor
  · exact fun _ _ => contDiff_const
  · intro I
    rw [word_zero_eq]
    exact ⟨continuousOn_const, 0, le_rfl, fun t _ => zero_slice p t⟩

/-- Weighted continuity and smoothness hold for each Picard iterate separately. -/
theorem SmoothIteration.smooth (h : SmoothIteration p s T C M Q g) (n : ℕ) :
    SmoothSlab p s T (smoothIterates Q s g n) := by
  induction n with
  | zero =>
    exact phaseStep_smooth h.interval.order h.initial (zero_slab _ _ _)
  | succ n ih =>
    exact phaseStep_smooth h.interval.order h.initial
      (h.kernel.smoothSlab h.interval ih ih 0)

/-- Every undifferentiated iterate stays bounded by the same constant `M`. -/
theorem SmoothIteration.bounded (h : SmoothIteration p s T C M Q g)
    (n : ℕ) (t : ℝ) (ht : t ∈ Icc s T) : SliceBound p t M (smoothIterates Q s g n) := by
  have hM := h.size
  have hC := h.positive
  induction n generalizing t with
  | zero =>
    refine (phaseStep_bound ht le_rfl h.bound (fun t _ => zero_slice p t)).mono ?_
    linarith
  | succ n ih =>
    have hb (r : ℝ) (hr : r ∈ Icc s T) := ih r hr
    have hc (r : ℝ) (hr : r ∈ Icc s T) :=
      ((h.smooth n).smooth r hr).continuous
    refine (phaseStep_bound ht (by positivity : 0 ≤ C * M * M) h.bound
      (fun r hr => h.base r (h.interval.subset hr) _ _ M M hM.le hM.le
        (hc r hr) (hc r hr) (hb r hr) (hb r hr))).mono ?_
    linarith only [hM, mul_le_mul_of_nonneg_right h.short hM.le]

/-- Each expression of depth below `k` uses only bounds already known at
earlier stages of the word induction. -/
theorem KernelExpr.sequenceBound (A : KernelExpr) {k : ℕ}
    (h : SmoothIteration p s T C M Q g) (hA : A.depth < k)
    (hb : ∀ I : List TransportField, I.length < k →
      SequenceBound p s T (fun n => word I (smoothIterates Q s g n))) :
    SequenceBound p s T
      (fun n => A.eval Q (smoothIterates Q s g n) (smoothIterates Q s g n)) := by
  induction A with
  | term j I J =>
    rw [KernelExpr.depth, max_lt_iff] at hA
    obtain ⟨B, hB, hI⟩ := hb I hA.1
    obtain ⟨D, hD, hJ⟩ := hb J hA.2
    obtain ⟨L, hL, hl⟩ := h.kernel.bound j
    refine ⟨L * B * D, by positivity, fun n t ht => ?_⟩
    exact hl t (h.interval.subset ht) _ _ B D hB hD
      (((h.smooth n).commute I).smooth t ht).continuous
      (((h.smooth n).commute J).smooth t ht).continuous (hI n t ht) (hJ n t ht)
  | add A D ha hd =>
    rw [KernelExpr.depth, max_lt_iff] at hA
    obtain ⟨a, ha₀, ha'⟩ := ha hA.1
    obtain ⟨d, hd₀, hd'⟩ := hd hA.2
    exact ⟨a + d, add_nonneg ha₀ hd₀, fun n t ht => (ha' n t ht).add (hd' n t ht)⟩
  | smul c A ha =>
    obtain ⟨a, ha₀, ha'⟩ := ha hA
    exact ⟨|c| * a, by positivity, fun n t ht => (ha' n t ht).smul c⟩

open KernelExpr

private theorem SmoothIteration.leading (h : SmoothIteration p s T C M Q g)
    {I : List TransportField} (hI : I ≠ []) {D L : ℝ} (hL : 0 ≤ L)
    (n : ℕ) (t : ℝ) (ht : t ∈ Icc s T)
    (hl : SliceBound p t L (word I (smoothIterates Q s g n)))
    (hd : SliceBound p t D ((remainder 0 I).eval Q
      (smoothIterates Q s g n) (smoothIterates Q s g n))) :
    SliceBound p t (C * L * M + C * M * L + D)
      (word I (Q 0 (smoothIterates Q s g n) (smoothIterates Q s g n))) := by
  have hf := (h.smooth n).slice ht
  have hb := h.bounded n t ht
  have hc := hf.slice.continuous
  have hc' := (hf.commute I).slice.continuous
  have h₁ := h.base t (h.interval.subset ht) _ _ L M hL h.size.le hc' hc hl hb
  have h₂ := h.base t (h.interval.subset ht) _ _ M L h.size.le hL hc hc' hb hl
  apply ((h₁.add h₂).add hd).congr
  rw [h.kernel.word_eq (h.interval.subset ht) hf hf 0 I]
  simp only [expand, hI, ↓reduceIte, eval, word_nil]

private theorem SmoothIteration.word_step (h : SmoothIteration p s T C M Q g)
    (I : List TransportField) (hI : I ≠ [])
    (ih : ∀ J : List TransportField, J.length < I.length →
      SequenceBound p s T (fun n => word J (smoothIterates Q s g n))) :
    SequenceBound p s T (fun n => word I (smoothIterates Q s g n)) := by
  obtain ⟨D, hD, hd⟩ := (remainder 0 I).sequenceBound h (depth_remainder 0 I hI) ih
  obtain ⟨B, hB, hb⟩ := h.initial.bound I
  have hτ := sub_nonneg.mpr h.interval.order
  let L := 2 * (B + (T - s) * D)
  have hL : 0 ≤ L := by unfold L; positivity
  have hC := h.positive
  have hM := h.size
  refine ⟨L, hL, ?_⟩
  intro n
  induction n with
  | zero =>
    intro t ht
    change SliceBound p t L (word I (phaseStep s g 0))
    have hh := phaseStep_bound ht le_rfl hb (fun r _ => zero_slice p r)
    refine (hh.mono ?_).congr ?_
    · unfold L
      linarith [mul_nonneg hτ hD]
    · rw [word_phaseStep h.initial (zero_slab p s T) ht, word_zero_eq]
  | succ n ih =>
    intro t ht
    have hq := h.kernel.smoothSlab h.interval (h.smooth n) (h.smooth n) 0
    have hK : 0 ≤ C * L * M + C * M * L + D := by positivity
    have hh := phaseStep_bound ht hK hb
      (fun r hr => h.leading hI hL n r hr (ih r hr) (hd n r hr))
    refine (hh.mono ?_).congr (word_phaseStep h.initial hq ht I).symm
    calc
      B + (T - s) * (C * L * M + C * M * L + D) =
          B + (T - s) * D + (T - s) * (2 * C * M) * L := by ring
      _ ≤ B + (T - s) * D + (1 / 2) * L :=
        add_le_add_right (mul_le_mul_of_nonneg_right h.short hL) _
      _ = L := by unfold L; ring

/-- Uniform boundedness at every word order, with one step-size condition
depending only on the order-zero collision and density bounds. -/
theorem SmoothIteration.words (h : SmoothIteration p s T C M Q g)
    (I : List TransportField) :
    SequenceBound p s T (fun n => word I (smoothIterates Q s g n)) := by
  suffices aux : ∀ k : ℕ, ∀ J : List TransportField, J.length ≤ k →
      SequenceBound p s T (fun n => word J (smoothIterates Q s g n)) from aux _ I le_rfl
  intro k
  induction k with
  | zero =>
    intro J hJ
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hJ)]
    exact ⟨M, h.size.le, h.bounded⟩
  | succ k ih =>
    intro J hJ
    by_cases h₀ : J = []
    · subst J
      exact ⟨M, h.size.le, h.bounded⟩
    exact h.word_step J h₀ fun K hK => ih K (by omega)

end Boltzmann
