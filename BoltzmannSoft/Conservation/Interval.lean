module

public import BoltzmannSoft.Characteristics.Envelope

/-!
# The interval of continuation

In Theorem 1 (`theo:main`) the interval is the entire future for
γ > −2 and a prescribed compact interval otherwise. In the unbounded
case we pass from compact subintervals to the half-line in the
uniform estimate (2.1), `eq:line`, by exhaustion.

Main declarations `solutionTimes` and `solutionTimes_integral_of_Icc`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannSoft

/-- The future time interval used in the construction. -/
def solutionTimes (k : Kernel) : Set ℝ := {s | 0 ≤ s ∧ inTime k s}

/-- The interval is the entire future for the less singular potentials. -/
theorem solutionTimes_eq_Ici {k : Kernel} (h : -2 < k.γ) :
    solutionTimes k = Ici 0 := by
  ext s
  simp [solutionTimes, inTime, h]

/-- For the more singular potentials the chosen finite endpoint applies. -/
theorem solutionTimes_eq_Icc {k : Kernel} (h : k.γ ≤ -2) :
    solutionTimes k = Icc 0 k.T := by
  ext s
  simp [solutionTimes, inTime, not_lt.mpr h]

/-- The continuation interval is measurable. -/
theorem solutionTimes_measurable (k : Kernel) : MeasurableSet (solutionTimes k) := by
  rcases lt_or_ge (-2) k.γ with h | h
  · rw [solutionTimes_eq_Ici h]
    exact measurableSet_Ici
  · rw [solutionTimes_eq_Icc h]
    exact measurableSet_Icc

/-- Every compact interval through an admissible endpoint is included. -/
theorem inTime.subset {k : Kernel} {t : ℝ} (ht : inTime k t) :
    Icc 0 t ⊆ solutionTimes k :=
  fun _ hs => ⟨hs.1,ht.mono hs.2⟩

/-- The initial time belongs to each continuation interval. -/
theorem zero_mem_solutionTimes (k : Kernel) : (0 : ℝ) ∈ solutionTimes k :=
  ⟨le_rfl, (inTime_one k).mono zero_le_one⟩

/-- Uniform estimates for nonnegative integrands on compact subintervals
extend to the full interval, including the unbounded case. -/
theorem solutionTimes_integral_of_Icc (k : Kernel) {F : ℝ → ℝ} {C : ℝ}
    (hn : ∀ s, 0 ≤ F s)
    (h : ∀ T : ℝ, inTime k T → IntegrableOn F (Icc 0 T) ∧ (∫ s in Icc 0 T, F s) ≤ C) :
    IntegrableOn F (solutionTimes k) ∧ (∫ s in solutionTimes k, F s) ≤ C := by
  rcases le_or_gt k.γ (-2) with hk | hk
  · rw [solutionTimes_eq_Icc hk]
    exact h k.T (Or.inr le_rfl)
  rw [solutionTimes_eq_Ici hk]
  exact line_integral_Ici_of_Icc hn (fun T _ => h T (Or.inl hk))

end BoltzmannSoft
