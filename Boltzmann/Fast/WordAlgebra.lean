module

public import Boltzmann.Fast.JetAlgebra
public import Boltzmann.Construction.Uniform

/-!
# Uniform envelopes for transport words

For the induction in §5 the family index can include both the amplitude
and the velocity truncation. Thus an envelope constant is automatically
uniform in both. This file proves the closure rules needed to pass from
the commutation formula for one field to the bound for any ordered word.

Equation (4.3) (`eq:commute`). See `Fast.word_constants` and `Fast.Control.uniform`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast

open Set
open scoped ContDiff

variable {f g : Gas} {t : ℝ}

/-- Appending an innermost field amounts to applying it before the word. -/
theorem word_last (I : List TransportField) (Z : TransportField) (f : Gas) :
    word (I ++ [Z]) f = word I (Z.act f) := by simp [word, List.foldr_append]

/-- Two consecutive words act by concatenation. -/
theorem word_word (I J : List TransportField) (f : Gas) :
    word I (word J f) = word (I ++ J) f := by simp [word, List.foldr_append]

/-- Sum rule for an arbitrary ordered word. -/
theorem word_add (hf : ContDiff ℝ ∞ (atTime f t)) (hg : ContDiff ℝ ∞ (atTime g t))
    (I : List TransportField) : word I (f + g) t = (word I f + word I g) t := by
  unfold atTime at hf hg
  induction I with
  | nil => rfl
  | cons Z I ih =>
    funext x v
    simp only [word_cons, TransportField.act, ih, Pi.add_apply]
    rw [fderiv_fun_add ((word_contDiff hf I).differentiable (by simp) (x,v))
      ((word_contDiff hg I).differentiable (by simp) (x,v))]
    rfl

/-- Real constants commute with all words. -/
theorem word_smul (hf : ContDiff ℝ ∞ (atTime f t)) (I : List TransportField) (c : ℝ) :
    word I (c • f) t = (c • word I f) t := by
  unfold atTime at hf
  induction I with
  | nil => rfl
  | cons Z I ih =>
    funext x v
    simp only [word_cons, TransportField.act, ih, Pi.smul_apply]
    rw [fderiv_fun_const_smul ((word_contDiff hf I).differentiable (by simp) (x,v))]
    rfl

/-- Product rule for each transport field. -/
theorem act_mul (hf : ContDiff ℝ ∞ (atTime f t)) (hg : ContDiff ℝ ∞ (atTime g t))
    (Z : TransportField) : Z.act (f * g) t = (Z.act f * g + f * Z.act g) t := by
  unfold atTime at hf hg
  funext x v
  simp only [TransportField.act, Pi.mul_apply, Pi.add_apply]
  rw [fderiv_fun_mul (hf.differentiable (by simp) (x,v))
    (hg.differentiable (by simp) (x,v))]
  simp [smul_eq_mul, add_comm, mul_comm]

variable {α : Type*} {M D F G : α → Gas}

/-- Common envelope for all transport words. Each word can have its own
constant, independent of the family index. -/
structure Control (M F : α → Gas) : Prop where
  /-- Every phase slice is smooth. -/
  smooth : PhaseSmooth F
  /-- The common majorant. -/
  words : ∀ I, Envelope M (fun a => word I (F a))

/-- Addition for two envelopes, at a single word. -/
theorem envelope_add (hf : Envelope M F) (hg : Envelope M G) : Envelope M (F + G) := by
  obtain ⟨C, hC, h⟩ := hf
  obtain ⟨B, hB, k⟩ := hg
  refine ⟨C + B, add_nonneg hC hB, fun a t ht x v => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h a t ht x v) (k a t ht x v))

/-- Multiplication for two envelopes, at a single word. -/
theorem envelope_mul (hf : Envelope M F) (hg : Envelope D G) : Envelope (M * D) (F * G) := by
  obtain ⟨C, hC, h⟩ := hf
  obtain ⟨B, hB, k⟩ := hg
  refine ⟨C * B, mul_nonneg hC hB, fun a t ht x v => ?_⟩
  simp only [Pi.mul_apply, abs_mul]
  exact (mul_le_mul (h a t ht x v) (k a t ht x v) (abs_nonneg _)
    ((abs_nonneg _).trans (h a t ht x v))).trans_eq (by ring)

/-- A real multiple preserves an envelope. -/
theorem envelope_smul (hf : Envelope M F) (c : ℝ) : Envelope M (c • F) := by
  obtain ⟨C, hC, h⟩ := hf
  refine ⟨|c| * C, by positivity, fun a t ht x v => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h a t ht x v) (abs_nonneg _)

/-- Envelopes depend only on values on the time slab. -/
theorem envelope_congr (hf : Envelope M F)
    (he : ∀ a, ∀ t ∈ Icc (0 : ℝ) 2, F a t = G a t) : Envelope M G := by
  obtain ⟨C, hC, h⟩ := hf
  exact ⟨C, hC, fun a t ht x v => by rw [← he a t ht]; exact h a t ht x v⟩

/-- Bounds can be transferred to a larger weight. -/
theorem Control.mono (hf : Control M F)
    (he : ∀ a, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, M a t x v ≤ D a t x v) : Control D F := by
  refine ⟨hf.smooth, fun I => ?_⟩
  obtain ⟨C, hC, h⟩ := hf.words I
  exact ⟨C, hC, fun a t ht x v =>
    (h a t ht x v).trans (mul_le_mul_of_nonneg_left (he a t ht x v) hC)⟩

/-- All word bounds are preserved by equality on time slices. -/
theorem Control.congr (hf : Control M F)
    (he : ∀ a, ∀ t ∈ Icc (0 : ℝ) 2, F a t = G a t) : Control M G := by
  refine ⟨fun a t ht => ?_, fun I =>
    envelope_congr (hf.words I) fun a t ht => word_congr (he a t ht) I⟩
  simpa only [he a t ht] using hf.smooth a t ht

/-- Applying a word to every family member preserves the same weight. -/
theorem Control.word (hf : Control M F) (J : List TransportField) :
    Control M (fun a => Boltzmann.word J (F a)) := by
  refine ⟨fun a t ht => word_contDiff (hf.smooth a t ht) J, fun I => ?_⟩
  simp only [word_word]
  exact hf.words _

/-- A single transport generator preserves all word bounds. -/
theorem Control.act (hf : Control M F) (Z : TransportField) :
    Control M (fun a => Z.act (F a)) := hf.word [Z]

/-- Sum rule for uniformly bounded families. -/
theorem Control.add (hf : Control M F) (hg : Control M G) : Control M (F + G) := by
  refine ⟨fun a t ht => (hf.smooth a t ht).add (hg.smooth a t ht), fun I => ?_⟩
  exact envelope_congr (envelope_add (hf.words I) (hg.words I)) fun a t ht =>
    (word_add (f := F a) (g := G a) (t := t) (hf.smooth a t ht) (hg.smooth a t ht) I).symm

/-- Multiplication by a fixed real constant preserves control. -/
theorem Control.smul (hf : Control M F) (c : ℝ) : Control M (c • F) := by
  refine ⟨fun a t ht => (contDiff_const (c := c)).mul (hf.smooth a t ht), fun I => ?_⟩
  exact envelope_congr (envelope_smul (hf.words I) c) fun a t ht =>
    (word_smul (f := F a) (t := t) (hf.smooth a t ht) I c).symm

/-- Difference rule for uniformly bounded families. -/
theorem Control.sub (hf : Control M F) (hg : Control M G) : Control M (F - G) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hf.add (hg.smul (-1))

/-- The envelope of the product is the product of envelopes. -/
theorem Control.mul (hf : Control M F) (hg : Control D G) : Control (M * D) (F * G) := by
  refine ⟨fun a t ht => (hf.smooth a t ht).mul (hg.smooth a t ht), fun I => ?_⟩
  induction I using List.reverseRecOn generalizing F G with
  | nil => exact envelope_mul (hf.words []) (hg.words [])
  | append_singleton I Z ih =>
    refine envelope_congr (envelope_add (ih (hf.act Z) hg) (ih hf (hg.act Z))) ?_
    intro a t ht
    have h₁ := hf.smooth a t ht
    have h₂ := hg.smooth a t ht
    have h₃ := (hf.act Z).smooth a t ht
    have h₄ := (hg.act Z).smooth a t ht
    rw [word_last]
    exact ((word_congr (act_mul (f := F a) (g := G a) (t := t) h₁ h₂ Z) I).trans
      (word_add (f := Z.act (F a) * G a) (g := F a * Z.act (G a)) (t := t)
        (h₃.mul h₂) (h₁.mul h₄) I)).symm

/-- The zero family satisfies every envelope. -/
theorem control_zero (M : α → Gas) : Control M 0 := by
  refine ⟨fun _ _ _ => contDiff_const, fun I => ⟨0, le_rfl, fun _ t _ x v => ?_⟩⟩
  have h : word I 0 = 0 := by
    induction I with
    | nil => rfl
    | cons Z I ih =>
      rw [word_cons, ih]
      funext t x v
      simp [TransportField.act]
  simp [h]

/-- Finite sums of controlled families retain the common envelope. -/
theorem control_sum {ι : Type*} {A : Finset ι} {H : ι → α → Gas}
    (h : ∀ i ∈ A, Control M (H i)) : Control M (∑ i ∈ A, H i) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact control_zero _
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i A)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A common constant for all finite words through a fixed length. -/
theorem word_constants (C : List TransportField → ℝ) (hC : ∀ I, 0 ≤ C I) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ I : List TransportField, I.length ≤ n → C I ≤ B := by
  induction n generalizing C with
  | zero =>
    refine ⟨C [], hC _, fun I h => ?_⟩
    simp only [Nat.le_zero, List.length_eq_zero_iff] at h
    exact h ▸ le_rfl
  | succ n ih =>
    choose D hD hI using fun Z : TransportField => ih (fun I => C (Z :: I)) (fun I => hC _)
    have hsum : 0 ≤ ∑ Z, D Z := Finset.sum_nonneg fun Z _ => hD Z
    refine ⟨C [] + ∑ Z, D Z, add_nonneg (hC _) hsum, ?_⟩
    rintro (_ | ⟨Z, I⟩) hi
    · exact le_add_of_nonneg_right hsum
    · refine le_add_of_nonneg_of_le (hC _) ?_
      exact (hI Z I (by simpa using hi)).trans
        (Finset.single_le_sum (fun Z _ => hD Z) (Finset.mem_univ Z))

/-- Uniform constants through an arbitrary finite order, in particular two. -/
theorem Control.uniform (hf : Control M F) (hM : ∀ a t x v, 0 ≤ M a t x v) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a, ∀ t ∈ Icc (0 : ℝ) 2, ∀ I : List TransportField, I.length ≤ n →
      ∀ x v, |Boltzmann.word I (F a) t x v| ≤ B * M a t x v := by
  have h := hf.words
  unfold Envelope at h
  choose C hC hI using h
  obtain ⟨B, hB, h⟩ := word_constants C hC n
  exact ⟨B, hB, fun a t ht I hi x v => (hI I a t ht x v).trans
    (mul_le_mul_of_nonneg_right (h I hi) (hM _ _ _ _))⟩

end Boltzmann.Fast
