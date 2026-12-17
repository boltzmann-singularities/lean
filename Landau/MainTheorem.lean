module

public import Landau.Main
public import Landau.Construction.Existence
public import Landau.Conservation.Main
public import Landau.Data.Entropy
public import Landau.Focusing.Main
public import Landau.Joint.Smooth

/-!
# Proof of Theorem 1

The proof of `theo:main` uses a single amplitude threshold, the minimum
of the threshold from §3 and the threshold for positivity in §4.3. The
same controlled solution supplies all the physical conclusions, including
the trace and both singular laws. The main theorem is
`Landau.kinetic_focusing_holds`. The more detailed `Landau.kinetic_focusing`
also records the witness in moving coordinates.
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

namespace Landau
open Singularity

/-- Assembling the conclusions for an actual solution of (2.1) with
the bounds in (3.1)–(3.2). The coefficient is measured on that solution. -/
theorem Controlled.focusingSolution {ε A : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}
    (hg : Controlled ε C g) (hε : ε ≤ -deriv B 1 / (6 * C 2))
    (h₀ : 3 * C 0 ≤ A) (h₂ : 3 * C 2 ≤ A) :
    FocusingSolution ε A (physical ε g) (focusTrace ε g) (c g) where
  initial := hg.datum_eq
  positive := fun _ ht => hg.positive ht
  bounded := by
    intro t ht x v
    refine (le_abs_self _).trans ((hg.physical_bound ht (x, v)).trans ?_)
    have hp := (P_le_B (x + (1 - t) • v) v).trans (B_le_one (one_le_bracket _))
    have hc : C 0 ≤ A := by linarith only [h₀, hg.const_pos 0]
    exact (mul_le_of_le_one_right (mul_pos hg.pos (hg.const_pos 0)).le hp).trans
      ((mul_comm ε (C 0)).trans_le (mul_le_mul_of_nonneg_right hc hg.pos.le))
  smooth := hg.physical_contDiffOn
  equation := hg.landau
  pointwise := fun _ ht => hg.landau.pointwise hg.physical_contDiffOn ht
  regularity := hg.phaseRegularity
  profile := by
    intro t ht x v
    exact (hg.profile t ht x v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₀ hg.pos.le)
      (Real.rpow_nonneg (bracket_pos _).le _))
  unique := hg.unique
  conservation := fun _ ht => hg.conserves ht
  moments := hg.entropyMomentBound
  trace := hg.trace
  trace_positive := hg.focusTrace_pos
  trace_conservation := hg.conserves_trace hg.trace
  hydrodynamics := hg.hydrodynamics
  coefficient_pos := c_pos hg hε
  coefficient := (c_close hg).trans (mul_le_mul_of_nonneg_right h₂ hg.pos.le)
  singularity := hg.focusingLaws

/-- The construction with parameters uniform over the complete amplitude
interval. In addition to the physical solution, this gives the moving
solution and its bounds at every order. -/
theorem kinetic_focusing :
    ∃ ε₀ A : ℝ, 0 < ε₀ ∧ 0 < A ∧ ∃ C : ℕ → ℝ, (∀ k, 1 ≤ C k) ∧
      ∀ ε ∈ Ioc (0 : ℝ) ε₀, SmallDatum ε A ∧
        ∃ g, Controlled ε C g ∧ FocusingSolution ε A (physical ε g) (focusTrace ε g) (c g) := by
  obtain ⟨ε₁, hε₁, _, C, hC, hg⟩ := exists_controlled
  obtain ⟨B₀, hB₀, hi⟩ := smallDatum_holds
  have hcut : 0 < -deriv B 1 / (6 * C 2) :=
    div_pos (neg_pos.mpr (deriv_B_neg zero_lt_one))
      (mul_pos (by norm_num) (zero_lt_one.trans_le (hC 2)))
  let A := max B₀ (max (3 * C 0) (3 * C 2))
  refine ⟨min ε₁ (-deriv B 1 / (6 * C 2)), A, lt_min hε₁ hcut,
    hB₀.trans_le (le_max_left _ _), C, hC, ?_⟩
  intro ε hε
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hε.2
  obtain ⟨g, h⟩ := hg ε ⟨hε.1, h₁⟩
  exact ⟨(hi ε hε.1).mono hε.1.le (le_max_left _ _), g, h,
    h.focusingSolution h₂ ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- Theorem 1, kinetic focusing for the Landau equation with Coulomb interaction. -/
theorem kinetic_focusing_holds : KineticFocusing := by
  obtain ⟨ε₀, A, he, hA, C, _, h⟩ := kinetic_focusing
  refine ⟨ε₀, A, he, hA, ?_⟩
  intro ε hε
  obtain ⟨hi, g, _, hg⟩ := h ε hε
  exact ⟨hi, physical ε g, focusTrace ε g, c g, hg⟩

end Landau
