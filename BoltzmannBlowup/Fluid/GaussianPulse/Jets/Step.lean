module

public import BoltzmannBlowup.Fluid.GaussianPulse.Jets.Model

/-!
# The local phase increment in a Gaussian shell

For `eq:pulse` (3.4) write $Y=ry$ in the packet variables $(y,z)$.
Use increments of $y$ at scale $1/(1+|Y|)$ and of $z$ at scale
$r/(1+|Y|)$. The velocity scale guarantees that the varying direction
times the unbounded position remains uniformly controlled.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.GaussianPulse.Jets

open Pulse Lift

/-- Length used for the position increments. -/
def width (n : ℕ) (p : Phase) : ℝ := (1+‖radius n • p.1‖)⁻¹

/-- Length used for the velocity increments. -/
def step (n : ℕ) (p : Phase) : ℝ := radius n * width n p

/-- The linear part of the local phase change. -/
def increment (n : ℕ) (p : Phase) : Phase →L[ℝ] Phase where
  toFun q := (width n p • q.1,step n p • q.2)
  map_add' _ _ := by simp [smul_add,Prod.mk_add_mk]
  map_smul' r q := by
    apply Prod.ext <;> simp [smul_comm _ r]
  cont := by fun_prop

/-- Local perturbation in packet coordinates. -/
def vary (n : ℕ) (p q : Phase) := p + increment n p q

/-- The local perturbation is smooth in its increment. -/
theorem vary_smooth (n : ℕ) (p : Phase) : ContDiff ℝ ∞ (vary n p) :=
  contDiff_const.add (increment n p).contDiff

/-- Explicit coordinates of the perturbation. -/
theorem vary_eq (n : ℕ) (p q : Phase) : vary n p q =
    (p.1 + width n p • q.1,p.2 + step n p • q.2) := rfl

/-- Positivity of the position increment. -/
theorem width_pos (n : ℕ) (p : Phase) : 0 < width n p := by unfold width; positivity

/-- The position change is contractive. -/
theorem width_le (n : ℕ) (p : Phase) : width n p ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg (radius n • p.1)))

/-- Positivity of the velocity increment. -/
theorem step_pos (n : ℕ) (p : Phase) : 0 < step n p :=
  mul_pos (radius_pos _) (width_pos _ _)

/-- The velocity change is contractive. -/
theorem step_le (n : ℕ) (p : Phase) : step n p ≤ 1 :=
  (mul_le_of_le_one_right (radius_pos _).le (width_le n p)).trans (radius_le_one _)

/-- A changing direction multiplied by the position stays bounded. -/
theorem step_mul_norm (n : ℕ) (p : Phase) : step n p * ‖p.1‖ ≤ 1 := by
  rw [step,mul_comm (radius n),mul_assoc,← norm_smul_of_nonneg (radius_pos n).le,width,
    inv_mul_le_iff₀ (by positivity),mul_one]
  exact le_add_of_nonneg_left zero_le_one

/-- Operator norm of the phase increment. -/
theorem increment_le (n : ℕ) (p : Phase) : ‖increment n p‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => ?_
  change ‖(width n p • q.1,step n p • q.2)‖ ≤ _
  rw [Prod.norm_def,one_mul,norm_smul_of_nonneg (width_pos n p).le,
    norm_smul_of_nonneg (step_pos n p).le]
  exact max_le ((mul_le_of_le_one_left (norm_nonneg _) (width_le n p)).trans (norm_fst_le _))
    ((mul_le_of_le_one_left (norm_nonneg _) (step_le n p)).trans (norm_snd_le _))

/-- The normalised velocity direction at the initial point. -/
def unit (p : Phase) := ‖p.2‖⁻¹ • p.2

/-- Directional increment measured in units of the speed at the initial point. -/
def turn (n : ℕ) (p : Phase) := ‖p.2‖⁻¹ * step n p

/-- Normalised velocity after taking the local increment. -/
def shifted (n : ℕ) (p q : Phase) := unit p + turn n p • q.2

/-- Normalisation by a fixed length commutes with the velocity increment. -/
theorem shifted_eq (n : ℕ) (p q : Phase) : shifted n p q = ‖p.2‖⁻¹ • (vary n p q).2 := by
  simp only [shifted,turn,unit,vary_eq,smul_add,smul_smul]

variable {n : ℕ} {p : Phase}

/-- Lower bound on the speed throughout the support of the cutoff. -/
theorem velocity_lower (h : speed n / 2 ≤ ‖p.2‖) : 1/2 ≤ ‖p.2‖ :=
  (div_le_div_of_nonneg_right (one_le_speed n) (by norm_num : (0:ℝ) ≤ 2)).trans h

/-- The initial velocity has a well-defined direction on the annulus. -/
theorem velocity_ne (h : speed n / 2 ≤ ‖p.2‖) : 0 < ‖p.2‖ := (half_pos (speed_pos n)).trans_le h

/-- The normalised direction has length one. -/
theorem unit_norm (h : speed n / 2 ≤ ‖p.2‖) : ‖unit p‖ = 1 := by
  rw [unit,norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ (velocity_ne h).ne']

/-- The reciprocal of the velocity is uniformly bounded on the annulus. -/
theorem velocity_inverse (h : speed n / 2 ≤ ‖p.2‖) : ‖p.2‖⁻¹ ≤ 2 := by
  have hh := inv_anti₀ (by norm_num : (0:ℝ) < 1/2) (velocity_lower h)
  norm_num at hh
  exact hh

/-- The turn is bounded uniformly on the annulus. -/
theorem turn_le (h : speed n / 2 ≤ ‖p.2‖) : ‖turn n p‖ ≤ 2 := by
  have hs := step_pos n p
  rw [turn,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) (step_le n p)).trans (velocity_inverse h)

/-- Even the turn times the unbounded position is a bounded parameter. -/
theorem turn_mul_le (h : speed n / 2 ≤ ‖p.2‖) : ‖turn n p • p.1‖ ≤ 2 := by
  have hs := step_pos n p
  rw [turn,norm_smul_of_nonneg (by positivity),mul_assoc]
  exact (mul_le_of_le_one_right (by positivity) (step_mul_norm n p)).trans (velocity_inverse h)

end BoltzmannBlowup.Fluid.GaussianPulse.Jets
