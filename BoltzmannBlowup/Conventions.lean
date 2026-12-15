module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp

/-!
# Data and frequency

Throughout §1, `eq:boltzmann` (1.1) and `eq:datum` (1.2), position and
velocity range over `Vel`. A phase point is a pair of these vectors.
`Gas` takes time, position and velocity as separate arguments. Statements
specify a time interval even though the functions have domain ℝ.

* `Kernel` packages γ and its bounds. `degree` is p, `widthExponent` is a,
  and the amplitude d is the paper's ε. Real powers give the constant
  collision kernel at γ = 0, including at zero relative velocity.
* `bracket v` is V. With L(R) = log(e + R), `profile k v` is B(V) and
  `width k v` is D(V), the reciprocal concentration length. The numerical
  powers q = 9/10 and β = 1/24 appear directly in their definitions.
* `datum` denotes the initial density, `free` its free transport and
  `density` its velocity integral. The general loss frequency is `loss`.
  At the origin it is `frequency`. For (1.3) the real Bochner integral is
  used at earlier times with integrability proved separately. Divergence
  at focus is expressed by non-integrability of the nonnegative slice.
* In later modules `focusY` is Y, `envelope` is W and `Regular.moving`
  follows the free characteristics. The Fourier norms use the Mathlib
  convention with 2π in the character. `sobolevIndex` is sγ.
* In Remark 3 (`rem:schwartz`), `solutionFor k g` is the representative
  f_g. Its definition specialises to `focused k d` for the analytic datum.
  `spaceSup` and `futureSup` take pointwise suprema, and `supMoment` is
  the V^γ integral in (1.5) with values in the extended nonnegative reals.
  `truncatedDatum k d R` is g_R in (1.6).
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace BoltzmannBlowup

/-- Three-dimensional position and velocity space with the Euclidean norm. -/
abbrev Vel := EuclideanSpace ℝ (Fin 3)

/-- Time, position and velocity are separate arguments. -/
abbrev Gas := ℝ → Vel → Vel → ℝ

/-- The admissible interval of hard potentials in `theo:main`. -/
structure Kernel where
  /-- Relative speed exponent. -/
  γ : ℝ
  /-- Constant kernel at the lower endpoint. -/
  nonneg : 0 ≤ γ
  /-- Hard spheres at the upper endpoint. -/
  le_one : γ ≤ 1

/-- Hard spheres. -/
def Kernel.hard : Kernel := ⟨1, zero_le_one, le_rfl⟩

/-- Constant kernel. -/
def Kernel.constant : Kernel := ⟨0, le_rfl, zero_le_one⟩

/-- Exponent p of the critical tail. -/
def degree (k : Kernel) : ℝ := 3 + k.γ

/-- Exponent a of D in the revised manuscript. -/
def widthExponent (k : Kernel) : ℝ := (2 - k.γ) / 3

/-- At zero incoming velocity the speed factor is exactly the moment weight.
Real powers use the constant-kernel convention also at w = 0. -/
def speed (k : Kernel) (w : Vel) : ℝ := ‖w‖ ^ k.γ

/-- Measurability of the speed multiplier for fixed γ. -/
theorem speed_measurable (k : Kernel) : Measurable (speed k) := by
  exact ((Real.continuous_rpow_const k.nonneg).comp (continuous_norm : Continuous (fun x : Vel => ‖x‖))).measurable

/-- Japanese bracket U. -/
def bracket (w : Vel) : ℝ := Real.sqrt (1 + ‖w‖ ^ 2)

/-- The critical tail B(U), including the logarithmic correction. -/
def profile (k : Kernel) (w : Vel) : ℝ :=
  1 / (bracket w ^ degree k * Real.log (Real.exp 1 + bracket w) ^ (9/10 : ℝ))

/-- Concentration factor D(U). -/
def width (k : Kernel) (w : Vel) : ℝ :=
  bracket w ^ widthExponent k * Real.log (Real.exp 1 + bracket w) ^ (1/24 : ℝ)

/-- Initial datum `eq:datum`. -/
def datum (k : Kernel) (d : ℝ) (x v : Vel) : ℝ :=
  d * profile k v * Real.exp (-((1 + width k v ^ 2) * ‖x + v‖ ^ 2))

/-- Free solution evaluated on the characteristic ending at (t,x,v). -/
def free (k : Kernel) (d : ℝ) (t : ℝ) (x v : Vel) : ℝ :=
  datum k d (x - t • v) v

/-- Frequency in `eq:boltzmann` at x = v = 0. -/
def frequency (k : Kernel) (f : Gas) (t : ℝ) : ℝ :=
  ∫ w : Vel, speed k w * f t 0 w

/-- The density of a velocity slice. -/
def density (f : Gas) (t : ℝ) (x : Vel) : ℝ := ∫ w : Vel, f t x w

/-- For hard spheres this frequency is the first absolute moment. -/
theorem hard_frequency (f : Gas) (t : ℝ) :
    frequency .hard f t = ∫ w : Vel, ‖w‖ * f t 0 w := by
  simp [frequency, speed, Kernel.hard]

/-- For the constant kernel this frequency is the mass density. -/
theorem constant_frequency (f : Gas) (t : ℝ) :
    frequency .constant f t = density f t 0 := by
  simp [frequency, speed, density, Kernel.constant]

/-- The profile is strictly positive, even at zero velocity. -/
theorem profile_pos (k : Kernel) (w : Vel) : 0 < profile k w := by
  have hb : 0 < bracket w := by unfold bracket; positivity
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hl : 0 < Real.log (Real.exp 1 + bracket w) := Real.log_pos (by linarith)
  unfold profile
  positivity

/-- Strict positivity in `eq:datum`. -/
theorem datum_pos {d : ℝ} (hd : 0 < d) (k : Kernel) (x v : Vel) :
    0 < datum k d x v :=
  mul_pos (mul_pos hd (profile_pos k v)) (Real.exp_pos _)

/-- The lower barrier on the stationary trajectory never decays. -/
theorem free_zero (k : Kernel) (d t : ℝ) :
    free k d t 0 0 = d * profile k 0 := by
  simp [free, datum]

/-- Each fixed incoming velocity focuses as t tends to 1.
No estimate uniform over the entire velocity space is used here. -/
theorem free_at_one (k : Kernel) (d : ℝ) (w : Vel) :
    free k d 1 0 w = d * profile k w := by
  simp [free, datum]

end BoltzmannBlowup
