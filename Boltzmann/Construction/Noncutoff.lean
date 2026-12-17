module

public import Boltzmann.Construction.CrossOrder
public import Boltzmann.Angular.Reversal
public import Boltzmann.Fast.Bootstrap

/-!
# The noncutoff uniform estimates

Section 4, Proposition 3 (`prop:uniform`). At every order, the same dissipation
which occurs in the principal energy inequality controls the increments from the
cross terms. Thus the comparison can be closed with a single amplitude threshold.

Main declaration
* `Noncutoff.uniform`
-/

@[expose] public section
namespace Boltzmann

/-- Uniform control for all phase words and regularised noncutoff laws. -/
theorem Noncutoff.uniform {p γ s : ℝ} (hp : Parameters p γ s true)
    (A : AngularLaw s true) (U : WordConstants) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ UniformEstimates p γ s A U ε₀ :=
  uniform_noncutoff hp A U (noncutoff_reversed hp A) (noncutoff_remainder hp A)

end Boltzmann
