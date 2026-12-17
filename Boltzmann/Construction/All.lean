module

public import Boltzmann.Construction.Family
public import Boltzmann.Construction.Noncutoff

/-!
# Uniform estimates for either angular law

This is the joint cutoff and noncutoff estimate of Section 4, Proposition 3
(`prop:uniform`). Its consequences include full-slab existence for every positive
regularisation index (`UniformEstimates.regularized`) and bounds for simultaneous
families (`UniformEstimates.sequence`).

Main declaration
* `uniform_estimates`
-/

@[expose] public section
namespace Boltzmann

/-- A single positive amplitude threshold for the whole hierarchy,
independent of the regularisation index and differentiation order. -/
theorem uniform_estimates {p γ s : ℝ} {N : Bool} (hp : Parameters p γ s N)
    (A : AngularLaw s N) (U : WordConstants) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ UniformEstimates p γ s A U ε₀ := by
  cases N
  · exact Cutoff.uniform hp A U
  · exact Noncutoff.uniform hp A U

end Boltzmann
