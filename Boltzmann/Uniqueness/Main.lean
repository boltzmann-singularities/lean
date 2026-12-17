module

public import Boltzmann.Uniqueness.Original
public import Boltzmann.Geometry.LargeCutoff

/-!
# Uniqueness on every initial interval

The proposition in §6 holds for the constructed family whenever its
amplitude is sufficiently small, with a common threshold independent
of the competitor. The hypotheses on the family are the conclusion
of the existence argument and the uniform word estimates of §4.
`UniqueSolution.eq_of_scattering` gives the same conclusion for the
original equation with a physical-angle cutoff.

Section 6 (`sec:consequences`). See `unique_of_wordEstimates` and `unique_of_uniformWords`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Geometry Uniqueness

variable {p γ s η : ℝ} {N : Bool} {L : AngularLaw s N}
    {α : Type*} {F : α → Gas} {ε : α → ℝ} {d : α → Vel → Vel → ℝ} {D : Gas}

/-- Uniform line integrability of the comparison weight for both angular laws. -/
theorem collisionWeight_line (hp : Parameters p γ s N) (A : AngularLaw s N) :
    ∃ B : ℝ, 0 < B ∧ LineBound (collisionWeight p γ s A) B := by
  have hB : 0 < 16 / (1 - eta p γ s) := div_pos (by norm_num) (sub_pos.mpr hp.eta_lt_one)
  cases N with
  | false =>
    obtain ⟨C, hC, h⟩ := large_cutoff_line hp A
    exact ⟨_, add_pos hB hC, line_cutoff hp A hC h⟩
  | true =>
    rw [collisionWeight_noncutoff]
    exact ⟨_, hB, line_E hp.eta_nonneg hp.eta_lt_one⟩

/-- Section 6, uniqueness for all sufficiently small members of the family.
The result also applies with a truncation parameter in the family index.
The competitor's decay constant can be arbitrarily large. -/
theorem unique_of_wordEstimates (hp : Parameters p γ s N) (hε : ∀ a, 0 < ε a)
    (hw : WordEstimates p ε F) (hf : ∀ a, Solves γ L.μ (d a) (F a)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ a, ε a ≤ ε₀ → UniqueSolution p γ L.μ N (d a) (F a) := by
  obtain ⟨ξ, hξ, hξp, _⟩ := hp.exists_margin
  have hq := hp.weaken hξp
  obtain ⟨C, hC, hbil⟩ := power_bilinear hq L
  obtain ⟨B, hB, hline⟩ := collisionWeight_line hq L
  exact unique_family hp hξ hξp hC hbil hB hline hε hw hf

/-- The stronger estimates on the approximating families also suffice
whenever the hypotheses hold directly for the solution family. -/
theorem unique_of_uniformWords (hp : Parameters p γ s N) (hε : ∀ a, 0 < ε a)
    (hw : UniformWords p η ε F D) (hf : ∀ a, Solves γ L.μ (d a) (F a)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ a, ε a ≤ ε₀ → UniqueSolution p γ L.μ N (d a) (F a) :=
  unique_of_wordEstimates hp hε ⟨hw.smooth, hw.words⟩ hf

end Boltzmann
