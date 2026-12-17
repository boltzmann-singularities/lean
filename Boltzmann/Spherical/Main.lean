module

public import Boltzmann.Spherical.Equivalence
public import Boltzmann.Spherical.Folding
public import Boltzmann.Spherical.Signed
public import Boltzmann.Spherical.Value
public import Boltzmann.ChallengeStatement.Main

/-!
# The main theorem with a differential cross section on the full sphere

Theorems `agreement` and `finite_time_focusing` start with b(cos θ)
in the first display after `eq:boltz` (1.1). Hypotheses (N) and (C)
are imposed on the folded density. At positive truncation height h,
the excluded directions are the two caps of opening h. All identities
for the truncated integrals are proved before the limit in h.

Theorem 1 (`theo:main`), Proposition 4 and Corollary 5 (`sec:consequences`)
use this same collision law, including in the competing solution class.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Spherical
open Set MeasureTheory
open scoped Real

variable {s : ℝ} {N : Bool} {b : ℝ → ℝ}

/-- Angular folding preserves the full signed collision value of
every continuous velocity slice, for either angular hypothesis. -/
theorem agreement (γ : ℝ) (hb : Measurable b) (hn : Nonnegative b)
    (hs : 0 ≤ s) (hs' : s < 1)
    (hN : N = true → BoltzmannChallenge.AngularNoncutoff (density b) s)
    (hC : N = false → BoltzmannChallenge.AngularCutoff (density b)) :
    Agreement γ N b := by
  apply agreement_of_identities γ hb hn
  intro h hh
  cases N with
  | false =>
    simp only [Bool.false_eq_true, ite_false, mem_singleton_iff] at hh
    subst h
    have hi := angularIdentity hb hn (h := 0) ⟨le_rfl, (half_pos Real.pi_pos).le⟩
    let := polarMeasure_cutoff (hC rfl)
    exact ⟨hi, signedIdentity hb hn hi⟩
  | true =>
    simp only [ite_true] at hh
    have hi := angularIdentity hb hn (Ioc_subset_Icc_self hh)
    let := polarMeasure_noncutoff hb hn hs hs' (hN rfl) hh
    exact ⟨hi, signedIdentity hb hn hi⟩

/-- Theorem 1 and §6 in the original full-sphere variables.
The integral is taken against Lebesgue measure in the partner
velocity and surface area in the outgoing direction. -/
theorem finite_time_focusing (p γ s : ℝ) (N : Bool) (b : ℝ → ℝ)
    (hp : 5 < p) (hg : -3 < γ) (hg' : γ ≤ 1) (hs : 0 ≤ s) (hs' : s < 1)
    (hb : Measurable b) (hn : Nonnegative b)
    (hN : N = true → BoltzmannChallenge.AngularNoncutoff (density b) s)
    (hC : N = false → s = 0 ∧ BoltzmannChallenge.AngularCutoff (density b)) :
    Focusing p γ s N b ∧ SchwartzApproximation p γ s N b := by
  have h := agreement γ hb hn hs hs' hN (fun h => (hC h).2)
  rw [h.focusing_iff, h.schwartz_iff]
  apply challenge_statement p γ s N (density b) hp hg hg' hs hs'
    (measurable_density hb).aemeasurable _ hN hC
  exact (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ => density_nonneg hn θ hθ

end Boltzmann.Spherical
