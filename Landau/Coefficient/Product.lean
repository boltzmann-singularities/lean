module

public import Landau.Bernstein.Words

/-!
# Finite-order product estimate for weighted words

To multiply by the square cutoff in `eq:coeff` the matrix only needs
k bounded derivatives at scale λ. The rule `WordBound.mul_le` spends at
most a factor of two per derivative. We peel off the last direction to
avoid any excess smoothness assumption.
-/

@[expose] public section
noncomputable section
open scoped ContDiff

namespace Landau.Coefficient

open Bernstein

/-- Add a final direction to a word. -/
def snoc {n : ℕ} (I : Word n) (d : Direction) : Word (n + 1) :=
  Fin.snoc I d

/-- The spatial derivative count is additive on adjoining a direction. -/
theorem wCount_snoc {n : ℕ} (I : Word n) (d : Direction) :
    wCount (snoc I d) = wCount I + cost d := by
  rw [wCount_eq_sum, Fin.sum_univ_castSucc, wCount_eq_sum]
  simp [snoc]

/-- Evaluate an iterated derivative at its last argument first. -/
theorem mixed_snoc {n : ℕ} (I : Word n) (d : Direction) (s : ℝ)
    {f : Phase → ℝ} (hf : ContDiff ℝ (n + 1 : ℕ) f) (q : Phase) :
    mixed (snoc I d) s f q = mixed I s (directional (dir s d) f) q := by
  have hd := hf.fderiv_right (m := n) (by simp)
  have hi : Fin.init (dir s ∘ snoc I d) = dir s ∘ I := by
    funext i
    simp [snoc, Fin.init]
  have hl : (dir s ∘ snoc I d) (Fin.last n) = dir s d := by simp [snoc]
  let L := ContinuousLinearMap.apply ℝ ℝ (dir s d)
  have he : directional (dir s d) f = L ∘ fderiv ℝ f := rfl
  rw [he, mixed, iteratedFDeriv_succ_apply_right, hi, hl, mixed,
    L.iteratedFDeriv_comp_left hd.contDiffAt le_rfl]
  rfl

/-- At one point, all words of length ≤ n have a uniform bound with one
factor of λ per occurrence of W. -/
structure WordBound (n : ℕ) (s : ℝ) (q : Phase) (L₀ A : ℝ) (f : Phase → ℝ) : Prop where
  /-- Smoothness through the last order. -/
  regular : ContDiff ℝ n f
  /-- The weighted inequality for all shorter words. -/
  bound : ∀ ⦃l : ℕ⦄, l ≤ n → ∀ I : Word l, |mixed I s f q| ≤ A * L₀ ^ wCount I

namespace WordBound

variable {n : ℕ} {s L₀ A B : ℝ} {q : Phase} {f g : Phase → ℝ}

/-- Keep fewer of the controlled derivatives. -/
theorem lower (hf : WordBound (n + 1) s q L₀ A f) : WordBound n s q L₀ A f :=
  ⟨hf.regular.of_le (by exact_mod_cast n.le_succ), fun _ hl => hf.bound (hl.trans n.le_succ)⟩

/-- Take one derivative and transfer its weight to the constant. -/
theorem deriv (hf : WordBound (n + 1) s q L₀ A f) (d : Direction) :
    WordBound n s q L₀ (A * L₀ ^ cost d) (directional (dir s d) f) := by
  refine ⟨(hf.regular.fderiv_right (m := n) (by simp)).clm_apply contDiff_const, ?_⟩
  intro l hl I
  have hd := hf.regular.of_le (m := (l + 1 : ℕ)) (by exact_mod_cast Nat.succ_le_succ hl)
  rw [← mixed_snoc I d s hd q]
  exact (hf.bound (Nat.succ_le_succ hl) (snoc I d)).trans_eq (by rw [wCount_snoc, pow_add]; ring)

/-- Every split in the Leibniz rule has the same total weight. -/
theorem mul_le (hf : WordBound n s q L₀ A f) (hg : WordBound n s q L₀ B g)
    (I : Word n) :
    |mixed I s (fun p => f p * g p) q| ≤ 2 ^ n * (A * B) * L₀ ^ wCount I := by
  induction n generalizing A B f g with
  | zero =>
    have h₁ : |f q| ≤ A := by simpa using hf.bound le_rfl I
    have h₂ : |g q| ≤ B := by simpa using hg.bound le_rfl I
    simpa only [mixed_zero, wCount_empty, abs_mul, pow_zero, one_mul, mul_one] using
      mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
  | succ n ih =>
    let d := I (Fin.last n)
    let J : Word n := Fin.init I
    have he : I = snoc J d := (Fin.snoc_init_self I).symm
    have hf' := hf.deriv d
    have hg' := hg.deriv d
    have hm : directional (dir s d) (fun p => f p * g p) =
        fun p => directional (dir s d) f p * g p + f p * directional (dir s d) g p := by
      funext p
      simp only [directional, fderiv_fun_mul (hf.regular.differentiable (by simp) p)
        (hg.regular.differentiable (by simp) p), add_apply, smul_apply, smul_eq_mul]
      ring
    rw [he, mixed_snoc J d s (hf.regular.mul hg.regular), hm, wCount_snoc]
    have hsum : mixed J s (fun p => directional (dir s d) f p * g p +
        f p * directional (dir s d) g p) q =
        mixed J s (fun p => directional (dir s d) f p * g p) q +
        mixed J s (fun p => f p * directional (dir s d) g p) q := by
      unfold mixed
      rw [fun_iteratedFDeriv_add_apply
        (hf'.regular.mul hg.lower.regular).contDiffAt
        (hf.lower.regular.mul hg'.regular).contDiffAt]
      rfl
    rw [hsum]
    exact (abs_add_le _ _).trans ((add_le_add (ih hf' hg.lower J) (ih hf.lower hg' J)).trans_eq
      (by rw [pow_add, pow_succ]; ring))

end WordBound
end Landau.Coefficient
