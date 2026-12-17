module

public import Landau.Numeric.Comparison
public import Landau.Numeric.Coefficient
public import Landau.Numeric.CS
public import Landau.Numeric.Weights

/-!
# A numerical amplitude threshold for Bernstein's method

An explicit version of the low-order estimate in (3.1) (`eq:norm`).
The numerical constants apply to all sufficiently large approximation
indices. The first admissible index need not be computed, since it
has no effect on the estimates inherited by the limit solution. In
particular, `explicit_base` fixes the amplitude and the order-two norm
before choosing that index.
-/

@[expose] public section
noncomputable section

open Filter
namespace Landau.Numeric

/-- All numerical bounds used at order two hold simultaneously on a tail
of cutoff indices, independently of the time slab and the solution. -/
theorem eventually_lowOrder : ∀ᶠ n : ℕ in atTop, LowOrder n := by
  filter_upwards [cutoff_mixed_bound 2, cut_coefficient_rate 2 le_rfl,
    cut_coefficient_cs] with n hcut hcoeff hcs
  exact ⟨normBound_P_numeric, weight_Y_bound_numeric, hcut, hcoeff, hcs⟩

/-- Explicit rational amplitude threshold 10⁻³⁰⁰, with a closeness
coefficient 10³⁰⁰ for the two bootstrap orders of (3.1). -/
theorem explicit_base : ∃ m : ℕ, BaseFrom ((10 : ℝ) ^ 300)⁻¹ (10 ^ 300) m := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp eventually_lowOrder
  exact ⟨m, baseFrom_of_lowOrder hm⟩

end Landau.Numeric
