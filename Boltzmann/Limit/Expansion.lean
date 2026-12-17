module

public import Boltzmann.Limit.Slab
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Tactic.Abel

/-!
# The iterated commutator in §4

We encode the finite sums in `eq:commute` so that the two top-order
terms have coefficient exactly one at every positive order. This
separation is used to obtain one time of propagation for all words at a
fixed regularisation. The same expansion works for two distinct inputs.

Equation (4.3) (`eq:commute`). See `SmoothKernel.word_eq` and `SmoothKernel.smoothSlab`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set
open scoped ContDiff

/-- Differentiability of all words suffices for phase smoothness, since
translations and boosts span the tangent space at every fixed time. -/
theorem contDiff_of_differentiable_words {t : ℝ} {f : Gas}
    (h : ∀ I, Differentiable ℝ (fun z : Vel × Vel => word I f t z.1 z.2)) :
    ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2) := by
  have hc (n : ℕ) (I : List TransportField) :
      ContDiff ℝ n (fun z : Vel × Vel => word I f t z.1 z.2) := by
    induction n generalizing I with
    | zero => rw [Nat.cast_zero, contDiff_zero]; exact (h I).continuous
    | succ n ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
      refine ⟨h I, by simp, ?_⟩
      intro y
      let g := fun z : Vel × Vel => word I f t z.1 z.2
      have ha (i : PhaseIndex) :
          ContDiff ℝ n (fun z => fderiv ℝ g z (phaseAxis i)) := by
        cases i with
        | inl i => exact ih (.space i :: I)
        | inr i =>
          have he : (fun z => fderiv ℝ g z (phaseAxis (.inr i))) =
              fun z : Vel × Vel => word (.boost i :: I) f t z.1 z.2 -
                t • word (.space i :: I) f t z.1 z.2 := by
            funext z
            simp only [word_cons, TransportField.act, TransportField.dir, phaseAxis]
            rw [← map_smul, ← map_sub]
            simp [g]
          rw [he]
          exact (ih (.boost i :: I)).sub ((ih (.space i :: I)).const_smul t)
      change ContDiff ℝ n (fun z => fderiv ℝ g z y)
      rw [← sum_phaseAxis y]
      simp_rw [map_sum, map_smul]
      exact ContDiff.sum fun i _ => (ha i).const_smul _
  exact contDiff_infty.mpr fun n => hc n []

/-- Finite linear combinations of collisions with radial and phase derivatives. -/
inductive KernelExpr where
  /-- A differentiated collision. -/
  | term (j : ℕ) (I J : List TransportField)
  /-- A sum, without expanding into repeated summands. -/
  | add (A B : KernelExpr)
  /-- Scalar multiplication, in particular by the degree of a generator. -/
  | smul (c : ℝ) (A : KernelExpr)

namespace KernelExpr

/-- Evaluate a commutator expression. -/
def eval (Q : ℕ → Gas → Gas → Gas) (f g : Gas) : KernelExpr → Gas
  | term j I J => Q j (word I f) (word J g)
  | add A B => eval Q f g A + eval Q f g B
  | smul c A => c • eval Q f g A

/-- Largest number of phase derivatives falling on either factor. -/
def depth : KernelExpr → ℕ
  | term _ I J => max I.length J.length
  | add A B => max A.depth B.depth
  | smul _ A => A.depth

/-- Formal action of one field by the commutator formula. -/
def derive (Z : TransportField) : KernelExpr → KernelExpr
  | term j I J => add (add (term j (Z :: I) J) (term j I (Z :: J)))
      (smul (Fast.degree Z) (term (j + 1) I J))
  | add A B => add (derive Z A) (derive Z B)
  | smul c A => smul c (derive Z A)

/-- One commutation increases the maximal phase order by at most one. -/
theorem depth_derive (Z : TransportField) (A : KernelExpr) :
    (derive Z A).depth ≤ A.depth + 1 := by
  induction A <;> simp only [derive, depth, List.length_cons] <;> omega

/-- The terms left after the two leading contributions for a nonempty word. -/
def remainder (j : ℕ) : List TransportField → KernelExpr
  | [] => term j [] []
  | [Z] => smul (Fast.degree Z) (term (j + 1) [] [])
  | Z :: W :: I =>
    add (add (term j (W :: I) [Z]) (term j [Z] (W :: I)))
      (add (smul (Fast.degree Z) (add (term (j + 1) (W :: I) []) (term (j + 1) [] (W :: I))))
        (derive Z (remainder j (W :: I))))

/-- Every factor of the remainder is strictly below top phase order. -/
theorem depth_remainder (j : ℕ) (I : List TransportField) (hI : I ≠ []) :
    (remainder j I).depth < I.length := by
  induction I with
  | nil => contradiction
  | cons Z I ih =>
    cases I with
    | nil => simp [remainder, depth]
    | cons W I =>
      have h := depth_derive Z (remainder j (W :: I))
      specialize ih (by simp)
      rw [remainder]
      simp only [depth, List.length_cons, List.length_nil] at *
      omega

/-- Full expansion of the differentiated collision. -/
def expand (j : ℕ) (I : List TransportField) : KernelExpr :=
  if I = [] then term j [] [] else
    add (add (term j I []) (term j [] I)) (remainder j I)

variable {p s T t : ℝ} {f g : Gas} {Q : ℕ → Gas → Gas → Gas}

/-- The separated expansion is exactly the product rule, up to reordering
the pointwise sum. -/
theorem eval_derive_expand (Q : ℕ → Gas → Gas → Gas) (f g : Gas)
    (j : ℕ) (Z : TransportField) (I : List TransportField) :
    eval Q f g (derive Z (expand j I)) = eval Q f g (expand j (Z :: I)) := by
  cases I with
  | nil => simp [expand, derive, remainder, eval]
  | cons W I =>
    simp only [expand, List.cons_ne_nil, ↓reduceIte, derive, eval, remainder, smul_add]
    abel

/-- A commutator expression has a differentiable phase slice. -/
theorem differentiable (A : KernelExpr) (h : SmoothKernel p Q) (ht : t ∈ Icc (0 : ℝ) 2)
    (hf : KernelSmooth p t f) (hg : KernelSmooth p t g) :
    Differentiable ℝ (fun z : Vel × Vel => A.eval Q f g t z.1 z.2) := by
  induction A with
  | term j I J => exact h.differentiable j t ht _ _ (hf.commute I) (hg.commute J)
  | add A B ha hb => exact ha.add hb
  | smul c A ha => exact ha.const_smul c

/-- Differentiation of an evaluated expression agrees with the formal commutator. -/
theorem act (A : KernelExpr) (h : SmoothKernel p Q) (ht : t ∈ Icc (0 : ℝ) 2)
    (hf : KernelSmooth p t f) (hg : KernelSmooth p t g) (Z : TransportField) :
    Z.act (A.eval Q f g) t = (derive Z A).eval Q f g t := by
  induction A with
  | term j I J => exact h.derivative j t ht _ _ (hf.commute I) (hg.commute J) Z
  | add A B ha hb =>
    simp only [derive, eval, Pi.add_apply, ← ha, ← hb]
    funext x v
    simp only [TransportField.act, Pi.add_apply]
    rw [fderiv_fun_add (A.differentiable h ht hf hg (x, v))
      (B.differentiable h ht hf hg (x, v))]
    rfl
  | smul c A ha =>
    simp only [derive, eval, Pi.smul_apply, ← ha]
    funext x v
    simp only [TransportField.act, Pi.smul_apply]
    rw [fderiv_fun_const_smul (A.differentiable h ht hf hg (x, v)) c]
    rfl

/-- Each finite commutator expression has uniform weighted continuity on the slab. -/
theorem weighted (A : KernelExpr) (h : SmoothKernel p Q) (hT : Subslab s T)
    (hf : SmoothSlab p s T f) (hg : SmoothSlab p s T g) :
    WeightedSlab p s T (A.eval Q f g) := by
  induction A with
  | term j I J => exact h.weighted hT (hf.words I) (hg.words J) j
  | add A B ha hb => exact ha.add hb
  | smul c A ha => exact ha.smul c

end KernelExpr

open KernelExpr

variable {p s T t : ℝ} {f g : Gas} {Q : ℕ → Gas → Gas → Gas}

/-- The iterated commutator with the two top-order terms separated. -/
theorem SmoothKernel.word_eq (h : SmoothKernel p Q) (ht : t ∈ Icc (0 : ℝ) 2)
    (hf : KernelSmooth p t f) (hg : KernelSmooth p t g) (j : ℕ)
    (I : List TransportField) : word I (Q j f g) t = (expand j I).eval Q f g t := by
  induction I with
  | nil => simp [expand, eval]
  | cons Z I ih =>
    rw [word_cons, ← eval_derive_expand, ← (expand j I).act h ht hf hg Z]
    exact word_congr ih [Z]

/-- The fixed kernel preserves smoothness and all weighted bounds on a subslab. -/
theorem SmoothKernel.smoothSlab (h : SmoothKernel p Q) (hT : Subslab s T)
    (hf : SmoothSlab p s T f) (hg : SmoothSlab p s T g) (j : ℕ) :
    SmoothSlab p s T (Q j f g) := by
  have he (t : ℝ) (ht : t ∈ Icc s T) (I : List TransportField) :=
    h.word_eq (hT.subset ht) (hf.slice ht) (hg.slice ht) j I
  constructor
  · intro t ht
    apply contDiff_of_differentiable_words
    intro I
    simp only [he t ht I]
    exact (expand j I).differentiable h (hT.subset ht) (hf.slice ht) (hg.slice ht)
  · intro I
    exact ((expand j I).weighted h hT hf hg).congr fun t ht => (he t ht I).symm

end Boltzmann
