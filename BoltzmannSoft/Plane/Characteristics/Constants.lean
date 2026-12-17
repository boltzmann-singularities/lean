module

public import BoltzmannSoft.Plane.Conventions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring

/-!
# Constants in the planar characteristic estimate

In §2.1, `eq:line` (2.1), `lineBound` gives a constant independent of
the angular kernel. The proof at and below the threshold γ = −1 uses a single
power bound for the minimum of the two time estimates, avoiding a dyadic
sum. Above the threshold only the whole-line bound is needed.
This is the two-dimensional case in Remark 4 (Dimension two).
-/

@[expose] public section
noncomputable section

namespace BoltzmannSoft.Plane

/-- The gain in the relative-speed exponent obtained by integration in time.
For the global estimate this is one, for a finite horizon it may be smaller. -/
def lineExponent (γ κ : ℝ) : ℝ := if -1 < γ then 1 else κ

/-- Cost of the radial integral with powers a−2 at zero and −b−2 at infinity. -/
def radialCost (a b : ℝ) : ℝ := 2 * Real.pi * (1 / a + 1 / b)

/-- Uniform cost of a translated profile, with δ gained from the time integral. -/
def shiftCost (p δ : ℝ) : ℝ := 8 * radialCost (p - δ) δ + 16 * radialCost (2 - p) δ

/-- Constant from the one-dimensional Gaussian estimate on the allowed interval. -/
def lineTimeCost (γ T : ℝ) : ℝ :=
  if -1 < γ then Real.sqrt Real.pi else T + Real.sqrt Real.pi

/-- A common bound in (2.1) for each of the two terms separately.
It only involves γ, T and the desired decay κ. -/
def lineBound (γ T κ : ℝ) : ℝ :=
  32 * lineTimeCost γ T * shiftCost (2 + γ) (lineExponent γ κ)

/-- The radial exponent lies strictly between zero and p. -/
theorem lineExponent_bounds (k : Kernel) {κ : ℝ} (_hκ : 0 < κ)
    (hu : κ < min 1 (degree k)) :
    κ ≤ lineExponent k.γ κ ∧ lineExponent k.γ κ ≤ 1 ∧ lineExponent k.γ κ < degree k := by
  have h := lt_min_iff.mp hu
  unfold lineExponent
  split
  · exact ⟨h.1.le, le_rfl, by unfold degree; linarith⟩
  · exact ⟨le_rfl, h.1.le, h.2⟩

/-- Positivity of the radial integration constant. -/
theorem radialCost_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < radialCost a b := by
  unfold radialCost
  positivity

/-- Positivity of the translated profile bound. -/
theorem shiftCost_pos {p δ : ℝ} (hp : p < 2) (hδ : 0 < δ) (hd : δ < p) :
    0 < shiftCost p δ := by
  have h := radialCost_pos (sub_pos.mpr hd) hδ
  have h' := radialCost_pos (sub_pos.mpr hp) hδ
  unfold shiftCost
  positivity

/-- The time constant is positive for every admissible kernel. -/
theorem lineTimeCost_pos (k : Kernel) : 0 < lineTimeCost k.γ k.T := by
  have h : 0 < k.T := by linarith only [k.two_le]
  unfold lineTimeCost
  split <;> positivity

/-- The line estimate gives a positive constant with the manuscript's fixed κ. -/
theorem lineBound_pos (k : Kernel) : 0 < lineBound k.γ k.T (kappa k) := by
  have hκ := kappa_pos k
  have hu := kappa_lt k
  obtain ⟨hl, _, hh⟩ := lineExponent_bounds k hκ hu
  have hs := shiftCost_pos (show degree k < 2 by unfold degree; linarith only [k.neg])
    (hκ.trans_le hl) hh
  exact mul_pos (mul_pos (by norm_num) (lineTimeCost_pos k)) hs

end BoltzmannSoft.Plane
