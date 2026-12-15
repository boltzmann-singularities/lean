module

public import BoltzmannBlowup.Fluid.GaussianPulse.Joint.Model

/-!
# Normalising simultaneous motions in a packet

Initial commuting derivatives in §5 (`eq:control`) use a similarity
on both position and velocity and a translation of velocity at fixed
free-flight coordinate. The parameter models below keep a compact
set of coefficients even for unbounded initial positions.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Joint

open Pulse Lift
open BoltzmannBlowup.Fluid.Classical (Motion)

/-- Packet variables under an initial similarity motion. -/
def move (ε : ℝ) (n : ℕ) (p : Phase) (a : Motion) (q : Phase) : Phase :=
  (a.A q p.1, a.A q p.2 + radius n • ε⁻¹ • a.b q)

/-- The base point of the motion is the unperturbed phase point. -/
theorem move_zero (ε : ℝ) (n : ℕ) (p : Phase) (a : Motion) : move ε n p a 0 = p := by
  simp [move, a.A_zero, a.b_zero]

/-- Smooth motion of packet coordinates. -/
theorem move_smooth (ε : ℝ) (n : ℕ) (p : Phase) (a : Motion) :
    ContDiff ℝ ∞ (move ε n p a) :=
  (a.smoothA.clm_apply contDiff_const).prodMk ((a.smoothA.clm_apply contDiff_const).add
    ((a.smoothb.const_smul _).const_smul _))

/-- The initial-slice change of variables induces exactly this packet motion. -/
theorem move_chart (ε T : ℝ) (n : ℕ) (x v : Vel) (a : Motion) (q : Phase) :
    chart ε T n 0 (x + (a.coordinates q).1 x - (T/ε) • (a.coordinates q).2)
      (v + (a.coordinates q).1 v + (a.coordinates q).2) =
      move ε n (chart ε T n 0 x v) a q := by
  rw [chart_joint, shift_joint]
  have he : jointPull ε (a.coordinates q) =
      (a.A q - ContinuousLinearMap.id ℝ Vel, ε⁻¹ • a.b q) := rfl
  simp only [he, sub_apply, ContinuousLinearMap.id_apply, add_sub_cancel, move, radius]

/-- Square of the inhomogeneous physical position, for scaling all increments. -/
def cost (n : ℕ) (p : Phase) : ℝ := (1 + ‖radius n • p.1‖)^2

/-- The scaling only enlarges the parameter estimate. -/
theorem one_le_cost (n : ℕ) (p : Phase) : 1 ≤ cost n p :=
  one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))

/-- The small parameter is the square of the step for ordinary derivatives. -/
theorem cost_inv (n : ℕ) (p : Phase) :
    (cost n p)⁻¹ = Jets.width n p ^ 2 := by rw [cost, Jets.width, inv_pow]

/-- Linear transformation in normalised parameters. -/
def act (l : ℝ) (u : Param) (x : Vel) := x + l • u.1 x

/-- After undoing the normalisation this is the actual linear map. -/
theorem act_parameter (ε D : ℝ) (hD : 1 ≤ D) (a : Motion) (q : Phase) (x : Vel) :
    act D⁻¹ (parameter ε D a q) x = a.A q x := by
  have he : parameter ε D a q =
      (D • (a.A q - ContinuousLinearMap.id ℝ Vel), D • ε⁻¹ • a.b q) := rfl
  rw [act, he, smul_apply, inv_smul_smul₀ (zero_lt_one.trans_le hD).ne',
    sub_apply, ContinuousLinearMap.id_apply, add_sub_cancel]

/-- A unit vector and the two bounded coefficients of the moving direction. -/
abbrev Direction := Vel × ℝ × ℝ

/-- Velocity change divided by the initial speed. -/
def drift (n : ℕ) (p : Phase) := ‖p.2‖⁻¹ * radius n * (cost n p)⁻¹

/-- Parameters of the normalised velocity. -/
def data (n : ℕ) (p : Phase) : Direction :=
  (Jets.unit p, (cost n p)⁻¹, drift n p)

/-- Vary the normalised velocity by the full linear perturbation and translation. -/
def direction (d : Direction) (u : Param) : Vel :=
  act d.2.1 u d.1 + d.2.2 • u.2

/-- Joint smoothness of the linear increment. -/
theorem act_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : E → ℝ} {u : E → Param} {x : E → Vel}
    (hl : ContDiff ℝ ∞ l) (hu : ContDiff ℝ ∞ u) (hx : ContDiff ℝ ∞ x) :
    ContDiff ℝ ∞ (fun p => act (l p) (u p) (x p)) :=
  hx.add (hl.smul (hu.fst.clm_apply hx))

/-- Joint smoothness of the model direction. -/
theorem direction_smooth : ContDiff ℝ ∞ (Function.uncurry direction) :=
  (act_smooth contDiff_fst.snd.fst contDiff_snd contDiff_fst.fst).add
    (contDiff_fst.snd.snd.smul contDiff_snd.snd)

/-- The velocity model is the true transformed velocity divided by the
length of the original velocity. -/
theorem direction_eq (ε : ℝ) (n : ℕ) (p : Phase) (a : Motion) (q : Phase) :
    direction (data n p) (parameter ε (cost n p) a q) =
      ‖p.2‖⁻¹ • (move ε n p a q).2 := by
  have hd := zero_lt_one.trans_le (one_le_cost n p)
  rw [direction, data, act_parameter _ _ (one_le_cost n p), Jets.unit, map_smul]
  change _ + drift n p • (cost n p • ε⁻¹ • a.b q) =
    ‖p.2‖⁻¹ • (a.A q p.2 + radius n • ε⁻¹ • a.b q)
  rw [smul_add, drift, smul_smul, mul_assoc, inv_mul_cancel₀ hd.ne', mul_one, smul_smul ‖p.2‖⁻¹]

end BoltzmannBlowup.Fluid.GaussianPulse.Joint
