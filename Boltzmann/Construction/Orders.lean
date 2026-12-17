module

public import Boltzmann.Construction.Development

/-!
# Uniform estimates through a bounded word order

Section 4, (4.6) `eq:uniform`. Finite-order constants can be enlarged to common
bounds, without shrinking the amplitude threshold. This distinction is important
in the induction because the final solution is smooth through all orders with a
single lower bound on the lifespan.

Main declarations
* `UniformEstimates`
* `uniformWord_through`
* `KernelExpr.source_bound`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set

/-- All ordered words of length at most m. -/
def wordsLE : ℕ → Finset (List TransportField)
  | 0 => {[]}
  | m+1 => insert [] (Finset.univ.biUnion fun Z => (wordsLE m).image (List.cons Z))

/-- Membership is exactly the length condition, including the empty word. -/
@[simp] theorem mem_wordsLE (I : List TransportField) (m : ℕ) :
    I ∈ wordsLE m ↔ I.length ≤ m := by
  induction m generalizing I with
  | zero => simp [wordsLE]
  | succ m ih =>
    cases I with
    | nil => simp [wordsLE]
    | cons Z I => simp [wordsLE, ih]

variable {p γ s ε ε₀ T t C : ℝ} {N : Bool} {A : AngularLaw s N} {n m : ℕ}
variable {U : WordConstants} {f : Gas}

/-- The first bound of `eq:uniform` for one word on every interval
of regularised existence. -/
def UniformWord (p γ s : ℝ) {N : Bool} (A : AngularLaw s N)
    (U : WordConstants) (ε₀ : ℝ) (I : List TransportField) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ} {n : ℕ} {T : ℝ} {f : Gas},
    Development p γ s A U ε n T f → ε ≤ ε₀ →
      ∀ t ∈ Icc (0 : ℝ) T, SliceBound p t (C * ε) (word I f)

/-- All first estimates at the same threshold, with order-dependent constants. -/
def UniformEstimates (p γ s : ℝ) {N : Bool} (A : AngularLaw s N)
    (U : WordConstants) (ε₀ : ℝ) : Prop :=
  ∀ I, UniformWord p γ s A U ε₀ I

/-- Bounds on a slice through a specified order. -/
def SliceThrough (p t B : ℝ) (m : ℕ) (f : Gas) : Prop :=
  ∀ I : List TransportField, I.length ≤ m → SliceBound p t B (word I f)

/-- A common constant for all lower derivatives of a given order. -/
theorem uniformWord_through
    (h : ∀ I : List TransportField, I.length ≤ m → UniformWord p γ s A U ε₀ I) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ} {n : ℕ} {T : ℝ} {f : Gas},
      Development p γ s A U ε n T f → ε ≤ ε₀ → ∀ t ∈ Icc (0 : ℝ) T,
        SliceThrough p t (C * ε) m f := by
  let W := {I : List TransportField // I ∈ wordsLE m}
  have hh (I : W) := h I.val ((mem_wordsLE _ _).mp I.property)
  unfold UniformWord at hh
  choose D hD hb using hh
  have hpos : 0 ≤ ∑ I : W, D I := Finset.sum_nonneg fun I _ => (hD I).le
  refine ⟨1 + ∑ I : W, D I, by positivity, ?_⟩
  intro ε n T f hf hε t ht I hI
  let J : W := ⟨I,(mem_wordsLE _ _).mpr hI⟩
  have hd : D J ≤ ∑ I : W, D I :=
    Finset.single_le_sum (fun I _ => (hD I).le) (Finset.mem_univ J)
  exact (hb J hf hε t ht).mono (mul_le_mul_of_nonneg_right
    (hd.trans (le_add_of_nonneg_left zero_le_one)) hf.amplitude.le)

/-- A differentiated profile has the expected remaining order of control. -/
theorem SliceThrough.word {B : ℝ} (h : SliceThrough p t B m f)
    {j : ℕ} {I : List TransportField} (hI : I.length + j ≤ m) :
    SliceThrough p t B j (word I f) := by
  intro J hJ
  rw [← word_append_apply]
  exact h (J ++ I) (by rw [List.length_append]; omega)

/-- The constants in the initial estimates can likewise be taken common
on every finite set of orders. -/
theorem wordConstants_bound (U : WordConstants) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ I : List TransportField, I.length ≤ m → U I ≤ C := by
  have h₀ : 0 ≤ ∑ I ∈ wordsLE m, |U I| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨1 + ∑ I ∈ wordsLE m, |U I|, by positivity, fun I hI => ?_⟩
  exact (le_abs_self _).trans ((Finset.single_le_sum (fun J _ => abs_nonneg (U J))
    ((mem_wordsLE _ _).mpr hI)).trans (le_add_of_nonneg_left zero_le_one))

/-- A source estimate on one slice with characteristic weight D. -/
def SourceBound (p : ℝ) (D : Gas) (t C : ℝ) (f : Gas) : Prop :=
  ∀ x v, |f t x v| ≤ C * D t x v * W p t x v

/-- Sum of two source estimates. -/
theorem SourceBound.add {D g : Gas} {B : ℝ} (hf : SourceBound p D t B f)
    (hg : SourceBound p D t C g) : SourceBound p D t (B + C) (f + g) := by
  intro x v
  rw [add_mul, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf x v) (hg x v))

/-- Scaling by a commutator coefficient. -/
theorem SourceBound.smul {D : Gas} (hf : SourceBound p D t C f) (c : ℝ) :
    SourceBound p D t (|c| * C) (c • f) := by
  intro x v
  change |c * f t x v| ≤ _
  rw [abs_mul, mul_assoc |c| C, mul_assoc |c|]
  exact mul_le_mul_of_nonneg_left (hf x v) (abs_nonneg _)

/-- Absolute estimates for finite expansions only use the specified
order plus two extra orders on the second slot in the noncutoff case. -/
theorem KernelExpr.source_bound (P : KernelExpr) (hp : Parameters p γ s N)
    (A : AngularLaw s N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε : ℝ} {n : ℕ} {T : ℝ} {f : Gas} {U : WordConstants},
      Development p γ s A U ε n T f →
      ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) T → t ≠ 1 →
      ∀ {B : ℝ}, 0 ≤ B → SliceThrough p t B (P.depth + if N then 2 else 0) f →
        SourceBound p (collisionWeight p γ s A) t (K * B ^ 2)
          (P.eval (regularQ γ (A.μn n) n) f f) := by
  induction P with
  | term j I J =>
    obtain ⟨K,hK,h⟩ := regularQ_bilinear hp A j
    refine ⟨K,hK.le,?_⟩
    intro ε n T f U hf t ht ht' B hB hb
    have hI := hb I (by rw [depth]; omega)
    have hJ : SliceThrough p t B (if N then 2 else 0) (word J f) :=
      hb.word (by rw [depth]; omega)
    rw [sq, ← mul_assoc]
    exact h (A.μn_le n) (Nat.cast_pos.mpr hf.index)
      ⟨ht.1,ht.2.trans hf.endpoint.2⟩ (fun _ => ht') hB hB hI
      (word_contDiff (hf.smooth.smooth _ ht) J) hJ
  | add P Q ihp ihq =>
    obtain ⟨K,hK,hp⟩ := ihp
    obtain ⟨L,hL,hq⟩ := ihq
    refine ⟨K+L, add_nonneg hK hL, ?_⟩
    intro ε n T f U hf t ht ht' B hB hb
    rw [depth, ← max_add_add_right] at hb
    rw [add_mul]
    exact (hp hf ht ht' hB (fun I hI => hb I (le_max_of_le_left hI))).add
      (hq hf ht ht' hB (fun I hI => hb I (le_max_of_le_right hI)))
  | smul c P ih =>
    obtain ⟨K,hK,hp⟩ := ih
    refine ⟨|c| * K, by positivity, ?_⟩
    intro ε n T f U hf t ht ht' B hB hb
    rw [mul_assoc]
    exact (hp hf ht ht' hB hb).smul c

end Boltzmann
