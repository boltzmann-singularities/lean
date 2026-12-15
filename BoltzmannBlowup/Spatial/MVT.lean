module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Mean value estimates for the spatial difference at zero velocity

In §6.2 (`eq:diff`), a lower bound on the time derivative of a signed
spatial difference forces a large value at one endpoint of the time
window. At order two, the forward difference starting at −h is the
negative of the centred difference in the manuscript. The iterated
mean value formula thus gives a spatial second derivative on [−h,h].
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

namespace BoltzmannBlowup

/-- A signed lower derivative bound forces at least one large endpoint. -/
theorem endpoint_of_deriv_lower {a b L : ℝ} {F G : ℝ → ℝ} (hab : a < b)
    (hd : ∀ s ∈ Icc a b, HasDerivAt F (G s) s)
    (hl : ∀ s ∈ Ioo a b, L ≤ G s) :
    L * (b - a) / 2 ≤ max |F a| |F b| := by
  have hcont : ContinuousOn F (Icc a b) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope F G hab hcont
    (fun x hx => hd x ⟨hx.1.le, hx.2.le⟩)
  have h := hl s hs
  rw [he] at h
  have h₁ : -F a ≤ max |F a| |F b| := (neg_le_abs _).trans (le_max_left _ _)
  have h₂ : F b ≤ max |F a| |F b| := (le_abs_self _).trans (le_max_right _ _)
  linarith only [h₁, h₂, (le_div_iff₀ (sub_pos.mpr hab)).mp h]

/-- Repeated translation differences of a scalar function. -/
def axisDelta (h : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n + 1 => fun x => axisDelta h f n (x + h) - axisDelta h f n x

/-- Translations and hence their iterated differences commute with the derivative. -/
theorem axisDelta_deriv (h : ℝ) {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (n : ℕ) (x : ℝ) :
    HasDerivAt (axisDelta h f n) (axisDelta h (deriv f) n x) x := by
  induction n generalizing x with
  | zero => exact (hf x).hasDerivAt
  | succ n ih =>
    exact (HasDerivAt.comp_add_const x h (ih (x + h))).sub (ih x)

/-- Exact forward difference formula for every order n and every positive step. -/
theorem axisDelta_mvt {h : ℝ} (hh : 0 < h) (n : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : ℝ) :
    ∃ r ∈ Icc x (x + n * h), axisDelta h f n x = h ^ n * iteratedDeriv n f r := by
  induction n generalizing x f with
  | zero => exact ⟨x, by simp, by simp [axisDelta]⟩
  | succ n ih =>
    obtain ⟨hd, hd'⟩ := contDiff_infty_iff_deriv.mp hf
    have hdΔ := axisDelta_deriv h hd n
    obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope (axisDelta h f n)
      (axisDelta h (deriv f) n) (lt_add_of_pos_right x hh)
      (fun s _ => (hdΔ s).continuousAt.continuousWithinAt) (fun s _ => hdΔ s)
    obtain ⟨r, hr, hr'⟩ := ih (x := y) (f := deriv f) hd'
    refine ⟨r, ⟨hy.1.le.trans hr.1, ?_⟩, ?_⟩
    · rw [Nat.cast_succ, add_mul, one_mul]
      linarith only [hy.2, hr.2]
    · rw [add_sub_cancel_left] at he
      change axisDelta h f n (x + h) - axisDelta h f n x = _
      rw [← (eq_div_iff hh.ne').mp he, hr', iteratedDeriv_succ', pow_succ]
      ring

end BoltzmannBlowup
