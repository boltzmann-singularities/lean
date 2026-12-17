module

public import BoltzmannSoft.Characteristics.Uniform.ShellShift
public import BoltzmannSoft.Plane.Characteristics.Ball

/-!
# Translated profile averages on planar annuli

For §2.1, `eq:shift` (2.3), `shell_shift` is the uniform volume
average over R ≤ |u| < 2R. It applies at every positive scale R
and even to shift fractions greater than one. The two cases are
separated according to whether the shell can approach the translated
origin.
This is the two-dimensional case in Remark 4 (Dimension two).
The common proof is `Uniform.shell_shift_integral`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Filter Set

namespace BoltzmannSoft.Plane.LineEstimate

/-- Half-open shell in the variable u = v−w. -/
def shell (R : ℝ) : Set Vel := {u | ‖u‖ ∈ Ico R (2 * R)}

/-- Borel measurability of a shell. -/
theorem shell_measurable (R : ℝ) : MeasurableSet (shell R) :=
  Uniform.shell_measurable 2 R

/-- Finite volume of a velocity shell. -/
theorem shell_finite (R : ℝ) : volume (shell R) ≠ ⊤ :=
  Uniform.shell_finite 2 R

private theorem ball_volume {R : ℝ} (hR : 0 < R) :
    volume.real (ball (0 : Vel) R) = R ^ 2 * (Real.pi) := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
    ENNReal.toReal_ofReal (show 0 ≤ Real.pi by positivity)]

/-- The shell normalisation equals 2π ∫ r dr between R and 2R. -/
theorem shell_volume {R : ℝ} (hR : 0 < R) : volume.real (shell R) = 3 * Real.pi * R ^ 2 := by
  have hs : shell R = ball (0 : Vel) (2 * R) \ ball (0 : Vel) R := by
    ext y
    simp only [shell, mem_ofPred, mem_Ico, Set.mem_sdiff, mem_ball, dist_zero_right, not_lt]
    exact and_comm
  have h : ball (0 : Vel) R ⊆ ball 0 (2 * R) := ball_subset_ball (by linarith)
  rw [hs, measureReal_sdiff h measurableSet_ball measure_ball_lt_top.ne,
    ball_volume (by positivity), ball_volume hR]
  ring

/-- A shell with positive radius can be used for normalised averaging. -/
theorem shell_volume_pos {R : ℝ} (hR : 0 < R) : 0 < volume.real (shell R) := by
  rw [shell_volume hR]
  positivity

/-- Average with the uniform radial volume law of the manuscript. -/
def shellMean (R : ℝ) (f : Vel → ℝ) : ℝ :=
  (∫ u in shell R, f u) / volume.real (shell R)

/-- A uniform constant for (2.3), depending only on p. -/
def shellShiftCost (p : ℝ) : ℝ := 256 + 100 * ballCost p / (3 * Real.pi)

/-- The shell constant is positive for every soft potential. -/
theorem shellShiftCost_pos (k : Kernel) : 0 < shellShiftCost (degree k) := by
  have h := ballCost_pos k
  unfold shellShiftCost
  positivity

/-- Unnormalised form of (2.3) on the shell. -/
theorem shell_shift_integral (k : Kernel) (v : Vel) {R c : ℝ} (hR : 0 < R) (hc : 0 ≤ c) :
    IntegrableOn (fun u : Vel => profile k (v - c • u)) (shell R) ∧
    (∫ u in shell R, profile k (v - c • u)) ≤ shellShiftCost (degree k) *
      scalarProfile k (bracket v + c * R) * volume.real (shell R) := by
  have hh := Uniform.shell_shift_integral (uniformParameters k) v hR
    (by positivity : 0 < 3 * Real.pi) (shell_volume hR) hc
  simp only [Uniform.ballCost, Uniform.radialCost, Uniform.area_two,
    show (10 : ℝ) ^ 2 = 100 by norm_num] at hh
  exact hh

/-- Equation (2.3), for every positive shell radius and every c ≥ 0. -/
theorem shell_shift (k : Kernel) (v : Vel) {R c : ℝ} (hR : 0 < R) (hc : 0 ≤ c) :
    IntegrableOn (fun u : Vel => profile k (v - c • u)) (shell R) ∧
    shellMean R (fun u => profile k (v - c • u)) ≤
      shellShiftCost (degree k) * scalarProfile k (bracket v + c * R) := by
  obtain ⟨hi,h⟩ := shell_shift_integral k v hR hc
  exact ⟨hi, (div_le_iff₀ (shell_volume_pos hR)).mpr h⟩

end BoltzmannSoft.Plane.LineEstimate
