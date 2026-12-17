module

public import Landau.Numeric.Norm
public import Landau.Numeric.Weights

/-!
# Explicit smallness constant for the initial datum

Section 1.2, Theorem 1 (`theo:main`), equation (1.2) (`eq:data`).
The derivative bound, spatial shear and radial integrals yield a
single numerical constant in both the Cᵦ² and H² estimates.
-/

@[expose] public section
noncomputable section

namespace Landau.Numeric

/-- A numerical H² and Cᵦ² bound, valid for every positive amplitude. -/
theorem smallDatum_holds : ∀ ε : ℝ, 0 < ε → SmallDatum ε ((10 : ℝ) ^ 10) := by
  intro ε hε
  have h := smallDatum_of_bound (by positivity : 0 ≤ (10 : ℝ) ^ 6)
    (fun hn q => P_deriv_norm_bound_numeric hn q) ε hε
  exact h.mono hε.le (by norm_num)

end Landau.Numeric
