module

public import Boltzmann.ChallengeStatement.Angle
public import Boltzmann.Uniqueness.Main
public import Boltzmann.Main

/-!
# Theorem 1 and uniqueness in the original scattering variables

The collision value at t ≠ 1 is the original scattering integral in
(1.1). The same is true at t = 1 if k ≥ 1. This conversion also goes
in the other direction for arbitrary competitors in §6, with no
uniform bounds on derivatives of the competing densities.

Equation (1.1) (`eq:boltz`). See `FocusingSolution.tail` and
`FocusingWithUniqueness.physical`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Set Filter MeasureTheory
open scoped ContDiff

variable {p γ s : ℝ} {N : Bool} {L : AngularLaw s N} {f : Gas} {g : Vel → Vel → ℝ}

/-- Identification of a solution with the equation stated in θ. -/
theorem Solves.physical (hf : Solves γ L.μ g f) (hp : Parameters p γ s N)
    {S : Set ℝ} (hS : S ⊆ Icc 0 2)
    (he : ∀ t ∈ S, ∀ x v, ClassicalAt γ L.μ f 2 t x v)
    {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x w, |f t x w| ≤ B * bracket w ^ (-p)) :
    BoltzmannChallenge.Solution γ N L.β g f S := by
  refine ⟨hf.initial, hf.nonneg, hf.continuous, source γ L.μ f, hf.weak, ?_⟩
  intro t ht x v
  have hv := Uniqueness.OnSlab.velocity hf.continuous (hS ht) x
  exact ⟨(he t ht x v).collision.physical hp hv hB (hb t (hS ht) x),
    (he t ht x v).transport⟩

/-- A competitor given only in the original variables also coincides
with this solution. -/
theorem UniqueSolution.physical (hu : UniqueSolution p γ L.μ N g f) (hp : Parameters p γ s N) :
    BoltzmannChallenge.UniqueSolution p γ N L.β g f := by
  intro T hT h hi hn hc he hv hb
  refine hu.eq_of_scattering hp hT hi hn hc ?_ hv hb
  intro t ht ht' x v
  obtain ⟨q, hq, hd⟩ := he t ht ht' x v
  have hcont := Uniqueness.OnSlab.velocity hc (Ioo_subset_Icc_self ht) x
  exact ⟨q, hd, scattering_of_physical hcont hq⟩

variable {ε δ c C : ℝ} {A : ℕ → ℝ}

/-- Integral clauses including the two local densities. -/
theorem FocusingSolution.moments (hf : FocusingSolution p γ s L ε δ c C A f)
    (ha : Additional p γ s L ε f) : BoltzmannChallenge.MomentBounds f := by
  obtain ⟨B, D, hb⟩ := hf.integrals
  obtain ⟨M, E, hm⟩ := ha.densities
  refine ⟨hf.conservative.mass, hf.conservative.momentum, hf.conservative.energy,
    B, D, M, E, ?_⟩
  intro t ht
  obtain ⟨hB, hD⟩ := hb t ht
  refine ⟨⟨hB.integrable, hB.le⟩, ⟨hD.integrable, hD.le⟩, ?_⟩
  intro x
  obtain ⟨hM, hE⟩ := hm t ht x
  exact ⟨⟨hM.integrable, hM.le⟩, ⟨hE.integrable, hE.le⟩⟩

/-- Extraction of the order-zero velocity tail of (1.3). -/
theorem FocusingSolution.tail (hf : FocusingSolution p γ s L ε δ c C A f)
    (hp : Parameters p γ s N) (he : 0 < ε) (hA : 0 < A 0) :
    ∀ t ∈ Icc (0 : ℝ) 2, ∀ x w, |f t x w| ≤ A 0 * ε * bracket w ^ (-p) := by
  intro t ht x w
  have hb := (hf.approximation.bounds he (Nat.zero_le _) 0 ht x w).1
  simp only [slabD_zero, norm_phaseD_zero, pow_zero, mul_one] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (W_le_tail (by linarith [hp.p_gt]) t x w)
    (mul_pos hA he).le)

/-- Theorem 1 and the uniqueness proposition as a single statement
in the variables of §1. -/
theorem FocusingWithUniqueness.physical (h : FocusingWithUniqueness p γ s L)
    (hp : Parameters p γ s N) : BoltzmannChallenge.Focusing p γ s N L.β := by
  obtain ⟨r, δ, c, C, A, hr, hδ, hc, hC, hA, h⟩ := h
  refine ⟨r, δ, c, C, A, hr, hδ, hc, hC, hA, ?_⟩
  intro ε hε
  obtain ⟨hd, f, hf, ha⟩ := h ε hε
  refine ⟨hd.1, hd.2, f, ?_, hf.positive, hf.smooth, hf.moments ha,
    ⟨hf.regular.time, hf.regular.phase, hf.regular.joint⟩,
    hf.approximation, hf.sobolev, hf.blowup, ha.unique.physical hp⟩
  refine hf.solves.physical hp (fun _ ht => ht.1) ?_ (mul_pos (hA _) hε.1).le
    (hf.tail hp hε.1 (hA 0))
  intro t ht
  by_cases he : t = 1
  · subst t
    exact ha.through (ht.2.resolve_left (by simp))
  · exact hf.solves.classical t ht.1 he

end Boltzmann
