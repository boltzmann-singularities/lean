module

public import BoltzmannBlowup.Collision.Geometry
public import BoltzmannBlowup.Data.Analytic

/-!
# Phase differences and Gaussian decay

For the regular gas in §2 (`sec:regular`), `diff` records mixed phase
increments and `radius` describes the bounded sets used to dominate
collision integrals. The estimate `poly_exp` absorbs polynomial factors
in the Maxwellian and in the Gaussian pulse of (3.4) (`eq:pulse`).
-/

@[expose] public section
noncomputable section

namespace BoltzmannBlowup.Regular

/-- The initial position and the velocity of a free characteristic. -/
abbrev Phase := Vel × Vel

/-- A field in characteristic coordinates. -/
abbrev Field := ℝ → Phase → ℝ

/-- Mixed forward differences with arbitrary phase increments. -/
def diff (F : Phase → ℝ) : List Phase → Phase → ℝ
  | [], z => F z
  | h :: l, z => diff F l (z + h) - diff F l z

/-- Position after a unit free flight, used in the phase radius. -/
def Y (z : Phase) : Vel := z.1 + z.2

/-- A polynomial radius comparable with `V + |Y|`. -/
def radius (z : Phase) : ℝ := 1 + ‖z.2‖ + ‖Y z‖

/-- Continuity of the phase radius. -/
theorem continuous_radius : Continuous radius := by
  unfold radius Y
  fun_prop

/-- Absorb arbitrary polynomial losses in a Gaussian of arbitrarily small rate. -/
theorem poly_exp (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
      (1 + x) ^ n ≤ C * Real.exp (δ * x ^ 2) := by
  refine ⟨Real.exp ((n : ℝ) ^ 2 / (4 * δ)), Real.exp_pos _, fun x hx => ?_⟩
  have h : 1 + x ≤ Real.exp x := by simpa only [add_comm] using Real.add_one_le_exp x
  refine (pow_le_pow_left₀ (by linarith) h n).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have h₁ : 0 < 4 * δ := by positivity
  rw [← sub_le_iff_le_add, le_div_iff₀ h₁]
  nlinarith only [sq_nonneg ((n : ℝ) - 2 * δ * x)]

end BoltzmannBlowup.Regular
