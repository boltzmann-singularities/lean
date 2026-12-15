module

public import BoltzmannBlowup.Fluid.ExactData.Factor
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A compact parameter extension of the local Maxwellian

The initial temperature and the initial velocity in §2 (`sec:regular`)
have compact spatial support. One smooth cutoff suffices to localise
the position, expansion variable and amplitude. It gives a global
parameter domain with temperature uniformly away from zero and two.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Thermal.ExactData

open Metric

/-- Expansion parameter, thermal amplitude and position. -/
abbrev Base := ℝ × ℝ × Vel

/-- Joint domain, with velocity in the last component. -/
abbrev Domain := Base × Vel

/-- Temperature increment after localisation. -/
def offset (χ : Base → ℝ) (ψ : Vel → ℝ) (p : Base) :=
  χ p * (p.1 * (p.2.1 * ψ p.2.2))

/-- Bulk velocity after localisation. -/
def drift (χ : Base → ℝ) (u : Vel → Vel) (p : Base) :=
  χ p • p.1 • u p.2.2

/-- Cutoff on which the exact data are unchanged for small expansion parameter.
The complement at the relevant amplitudes has only equilibrium values. -/
structure Window (u : Vel → Vel) (ψ : Vel → ℝ) (r : ℝ) (χ : Base → ℝ) : Prop where
  /-- Size of the expansion interval. -/
  pos : 0 < r
  /-- Smoothness of the cutoff. -/
  smooth : ContDiff ℝ ∞ χ
  /-- Compact support in all three variables. -/
  compact : HasCompactSupport χ
  /-- Uniform bound on the localised temperature increment. -/
  small : ∀ p, |offset χ ψ p| ≤ 1/2
  /-- The cutoff is one wherever the initial Maxwellian can differ from M. -/
  covers : ∀ s a, |s| ≤ r → |a| ≤ 1 → ∀ x,
    χ (s,a,x) = 1 ∨ (u x = 0 ∧ ψ x = 0)

variable {u : Vel → Vel} {ψ : Vel → ℝ} {r s a : ℝ} {χ : Base → ℝ}

private theorem position_cutoff (hu : HasCompactSupport u) (hp : HasCompactSupport ψ) :
    ∃ X : ContDiffBump (0 : Vel), ∀ x, X x = 1 ∨ (u x = 0 ∧ ψ x = 0) := by
  obtain ⟨R,hR⟩ := (hu.isCompact.union hp.isCompact).isBounded.subset_closedBall 0
  let X : ContDiffBump (0 : Vel) := ⟨max R 1,max R 1 + 1,by positivity,lt_add_one _⟩
  refine ⟨X,fun x => ?_⟩
  by_cases hx : x ∈ tsupport u ∪ tsupport ψ
  · exact Or.inl (X.one_of_mem_closedBall
      (closedBall_subset_closedBall (le_max_left R 1) (hR hx)))
  refine Or.inr ⟨not_ne_iff.mp (fun hn => hx (Or.inl ?_)),
    not_ne_iff.mp (fun hn => hx (Or.inr ?_))⟩
  · exact subset_closure (Function.mem_support.mpr hn)
  · exact subset_closure (Function.mem_support.mpr hn)

/-- Construct the cutoff independently of both small parameters. -/
theorem window_exists (hu : HasCompactSupport u) (hp : HasCompactSupport ψ)
    (hs : Continuous ψ) : ∃ r χ, Window u ψ r χ := by
  obtain ⟨X,hX⟩ := position_cutoff hu hp
  obtain ⟨L,hL⟩ := hp.exists_bound_of_continuous hs
  let C := max L 1
  have hC : 0 < C := lt_max_of_lt_right zero_lt_one
  let r := 1 / (8*C)
  have hr : 0 < r := by unfold r; positivity
  let κ₁ : ContDiffBump (0:ℝ) := ⟨r,2*r,hr,by linarith only [hr]⟩
  let κ₂ : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let χ (p : Base) := κ₁ p.1 * (κ₂ p.2.1 * X p.2.2)
  refine ⟨r,χ,hr,?_,?_,?_,?_⟩
  · exact (κ₁.contDiff.comp contDiff_fst).mul
      ((κ₂.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul
        (X.contDiff.comp (contDiff_snd.comp contDiff_snd)))
  · refine HasCompactSupport.of_support_subset_isCompact
      (κ₁.hasCompactSupport.isCompact.prod
        (κ₂.hasCompactSupport.isCompact.prod X.hasCompactSupport.isCompact)) ?_
    intro p h
    have ht := mul_ne_zero_iff.mp (show κ₁ p.1 * (κ₂ p.2.1 * X p.2.2) ≠ 0 from h)
    obtain ⟨h₂,h₃⟩ := mul_ne_zero_iff.mp ht.2
    exact ⟨subset_closure (Function.mem_support.mpr ht.1),
      subset_closure (Function.mem_support.mpr h₂),subset_closure (Function.mem_support.mpr h₃)⟩
  · intro p
    by_cases hχ : χ p = 0
    · simp [offset,hχ]
    have ht := mul_ne_zero_iff.mp hχ
    have h₁ : |p.1| ≤ 2*r := by
      rw [← Real.norm_eq_abs,← dist_zero_right]
      exact le_of_not_ge (fun h => ht.1 (κ₁.zero_of_le_dist h))
    have h₂ : |p.2.1| ≤ 2 := by
      rw [← Real.norm_eq_abs,← dist_zero_right]
      exact le_of_not_ge (fun h => (mul_ne_zero_iff.mp ht.2).1 (κ₂.zero_of_le_dist h))
    have h₃ : |ψ p.2.2| ≤ C := (hL _).trans (le_max_left _ _)
    have hm : |χ p| ≤ 1 := by
      rw [abs_of_nonneg (show 0 ≤ χ p from
        mul_nonneg κ₁.nonneg (mul_nonneg κ₂.nonneg X.nonneg))]
      exact (mul_le_of_le_one_left (mul_nonneg κ₂.nonneg X.nonneg) κ₁.le_one).trans
        ((mul_le_of_le_one_left X.nonneg κ₂.le_one).trans X.le_one)
    rw [offset,abs_mul,abs_mul p.1,abs_mul p.2.1]
    calc
      _ ≤ 1 * (2*r * (2*C)) := by gcongr
      _ = 1/2 := by unfold r; field_simp; ring
  · intro s a hs' ha x
    have h₁ : κ₁ s = 1 := κ₁.one_of_mem_closedBall (by
      rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs]; exact hs')
    have h₂ : κ₂ a = 1 := κ₂.one_of_mem_closedBall (by
      rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs]; exact ha)
    simpa only [χ,h₁,h₂,one_mul] using hX x

/-- On the selected parameter interval, the cutoff preserves the
temperature and bulk velocity increments exactly. -/
theorem Window.exact (h : Window u ψ r χ) (hs : |s| ≤ r) (ha : |a| ≤ 1) (x : Vel) :
    offset χ ψ (s,a,x) = s * (a * ψ x) ∧ drift χ u (s,a,x) = s • u x := by
  rcases h.covers _ _ hs ha x with h₁ | ⟨h₁,h₂⟩
  · simp [offset,drift,h₁]
  · simp [offset,drift,h₁,h₂]


end BoltzmannBlowup.Fluid.Thermal.ExactData
