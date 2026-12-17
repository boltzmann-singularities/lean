module

public import Boltzmann.Theorem.Profiles
public import Boltzmann.Angular.Positivity
public import Boltzmann.Fast.Blowup

/-!
# From the uniform estimates to Theorem 1 and uniqueness

All conclusions are proved for the same limit. The smallness threshold
is fixed after the uniform a priori estimates, the fast-particle
calculation, the positivity argument and the uniqueness proof. Only
the threshold in u is allowed to depend on the amplitude.

Theorem 1 (`theo:main`). See `AllOrders.focusing_strong` and
`AllOrders.focusingWithUniqueness`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Set ProfileIndex

variable {p γ s : ℝ} {N : Bool} {L : AngularLaw s N}

/-- Theorem 1 with uniqueness, the symmetric weak formulation and rapid
decay in the transported position. This is the reduction to §4. -/
theorem AllOrders.focusing_strong (hu : AllOrders p γ s L) (hp : Parameters p γ s N) :
    ∃ ε₀ δ c C : ℝ, ∃ A : ℕ → ℝ, 0 < ε₀ ∧ 0 < δ ∧ 0 < c ∧ 0 < C ∧
      (∀ j, 0 < A j) ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀, AnalyticData p ε ∧
        ∃ f : Gas, FocusingSolution p γ s L ε δ c C A f ∧ Additional p γ s L ε f ∧
          SymmetricDistributional γ L.μ f ∧ Rapid f H := by
  obtain ⟨r, hr, F, φ, f, h⟩ := hu.profiles hp
  obtain ⟨hreg, A, hA, happrox⟩ := h.regularity
  obtain ⟨b, δ, c, C, hb, hδ, hc, hC, hblow⟩ := Fast.blowup hp L A
  obtain ⟨q, hq, huniq⟩ := h.unique
  have h₀ := hA 0
  let ε₀ := min (min r b) (min q ((1 / 2) / A 0))
  have hε₀ : 0 < ε₀ := by unfold ε₀; positivity
  refine ⟨ε₀, δ, c, C, A, hε₀, hδ, hc, hC, hA, ?_⟩
  intro ε hε
  obtain ⟨⟨her, heb⟩, heq, heA⟩ := (show (ε ≤ r ∧ ε ≤ b) ∧
      ε ≤ q ∧ ε ≤ (1 / 2) / A 0 by simpa only [ε₀, le_min_iff] using hε.2)
  let a : ProfileIndex r := (⟨ε,hε.1,her⟩, none)
  have hsol : Solves γ L.μ (datum p ε) (f a) := h.solves a
  have ha : Approximation p ε (k p γ s) A (f a) (free p ε) := happrox a
  have hs : A 0 * ε < 1 := ((le_div_iff₀' h₀).mp heA).trans_lt (by norm_num)
  have hR := h.limit.rapid_H hp L h.pos h.le_one Nat.succ_pos h.uniform h.equations a
    (fun _ _ => le_rfl)
  have hsm := Fast.smooth_off_focus hp L (h.limit.regular a) hsol hR
  refine ⟨analyticData p hε.1, f a, ?_, ?_, h.symmetric a, hR⟩
  · refine ⟨hsol, fun _ ht ht' => hsol.positive_off_focus ha hε.1 hs ht ht',
      hsm, h.conservative a, h.limit.integrals hp.p_gt (h.pos a).le, hreg a, ha, ?_,
      hblow hε.1 heb hsol hsm (hreg a) ha⟩
    intro z hz
    obtain ⟨_, _, hS⟩ := h.limit.sobolev hp.p_gt h.pos z hz
    exact (hS a).1
  · exact ⟨h.limit.densities hp.p_gt (h.pos a).le, h.through a, huniq a heq⟩

/-- Theorem 1 and the uniqueness statement of §6 with one common threshold. -/
theorem AllOrders.focusingWithUniqueness (hu : AllOrders p γ s L) (hp : Parameters p γ s N) :
    FocusingWithUniqueness p γ s L := by
  obtain ⟨r, δ, c, C, A, hr, hδ, hc, hC, hA, h⟩ := hu.focusing_strong hp
  refine ⟨r, δ, c, C, A, hr, hδ, hc, hC, hA, ?_⟩
  intro ε hε
  obtain ⟨hd, f, hf, hx, _⟩ := h ε hε
  exact ⟨hd, f, hf, hx⟩

/-- Extract Theorem 1 with its original quantifiers. -/
theorem FocusingWithUniqueness.focusing (h : FocusingWithUniqueness p γ s L) :
    Focusing p γ s L := by
  obtain ⟨r, δ, c, C, A, hr, hδ, hc, hC, hA, he⟩ := h
  refine ⟨r, δ, c, C, A, hr, hδ, hc, hC, hA, ?_⟩
  intro ε hε
  obtain ⟨hd, f, hf, _⟩ := he ε hε
  exact ⟨hd, f, hf⟩

/-- Theorem 1 with uniqueness for every Grad cutoff kernel. -/
theorem Cutoff.focusingWithUniqueness (hp : Parameters p γ s false) (A : AngularLaw s false) :
    FocusingWithUniqueness p γ s A :=
  (Cutoff.allOrders hp A).focusingWithUniqueness hp

/-- Theorem 1 for all cutoff kernels, including soft potentials. -/
theorem Cutoff.focusing (hp : Parameters p γ s false) (A : AngularLaw s false) :
    Focusing p γ s A :=
  (Cutoff.focusingWithUniqueness hp A).focusing

end Boltzmann
