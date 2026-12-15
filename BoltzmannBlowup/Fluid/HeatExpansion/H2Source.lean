module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Local Lipschitz bounds for the Boltzmann fluctuation

For §2 (`sec:regular`, `eq:approx`), `source` is the right hand side
after separating transport. `vector` is the corresponding time-dependent
vector field in free coordinates. The Lipschitz constants on every
bounded ball are uniform in time, with explicit ε dependence.
-/

@[expose] public section
noncomputable section

open Set Filter Metric
open scoped NNReal Topology

namespace BoltzmannBlowup.Fluid.H2

/-- A strongly continuous isometric group and the two bounded collision
maps. This separates the Banach-space ODE argument from the choice of
Sobolev representatives. -/
structure Dynamics (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Collision with the background in one velocity slot. -/
  background : E →L[ℝ] E
  /-- Polarised collision. -/
  gamma : E →L[ℝ] E →L[ℝ] E
  /-- Free transport in the chosen coordinates. -/
  shift : ℝ → E →ₗᵢ[ℝ] E
  /-- The action is jointly continuous. -/
  shift_continuous : Continuous (fun z : ℝ × E => shift z.1 z.2)
  /-- Translation by zero is the identity. -/
  shift_zero : ∀ x, shift 0 x = x
  /-- Composition adds the transport parameters. -/
  shift_add : ∀ a b x, shift a (shift b x) = shift (a+b) x

namespace Dynamics

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : Dynamics E)

/-- The scaled linear and quadratic collision source in H². -/
def source (ε : ℝ) (x : E) : E :=
  (2 / ε^2) • D.background x + ε⁻¹ • D.gamma x x

/-- The source is continuous in the Hilbert norm. -/
theorem source_continuous (ε : ℝ) : Continuous (D.source ε) :=
  (D.background.continuous.const_smul _).add
    ((D.gamma.continuous.clm_apply continuous_id).const_smul _)

/-- A Lipschitz constant on the closed ball of radius R. -/
def lip (ε : ℝ) (R : ℝ≥0) : ℝ≥0 :=
  ‖(2 / ε^2 : ℝ)‖₊ * ‖D.background‖₊ + ‖ε⁻¹‖₊ * (2 * ‖D.gamma‖₊ * R)

/-- Lipschitz continuity of the scaled collision source on bounded balls. -/
theorem source_lipschitz (ε : ℝ) (R : ℝ≥0) :
    LipschitzOnWith (D.lip ε R) (D.source ε) (closedBall 0 R) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hx' : ‖x‖ ≤ R := by simpa using hx
  have hy' : ‖y‖ ≤ R := by simpa using hy
  have he : D.gamma x x - D.gamma y y = D.gamma (x-y) x + D.gamma y (x-y) := by
    rw [map_sub,sub_apply,map_sub]
    abel
  have hq : ‖D.gamma x x - D.gamma y y‖ ≤ 2 * ‖D.gamma‖ * R * ‖x-y‖ := by
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add (D.gamma.le_opNorm₂ _ _)
      (D.gamma.le_opNorm₂ _ _)).trans ?_)
    have a := mul_le_mul_of_nonneg_left hx' (by positivity : 0 ≤ ‖D.gamma‖ * ‖x-y‖)
    have b := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hy' (norm_nonneg D.gamma)) (norm_nonneg (x-y))
    exact (add_le_add a b).trans_eq (by ring)
  rw [dist_eq_norm,dist_eq_norm,source,source,add_sub_add_comm,
    ← smul_sub,← smul_sub,← map_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (D.background.le_opNorm _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hq (norm_nonneg _))).trans_eq ?_
  simp only [lip,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat,coe_nnNorm]
  ring

/-- Collision vector field after pulling back along free transport. -/
def vector (ε t : ℝ) (x : E) : E :=
  D.shift (t/ε) (D.source ε (D.shift (-(t/ε)) x))

/-- Joint continuity of the vector field in free coordinates. -/
theorem vector_continuous (ε : ℝ) :
    Continuous (fun z : ℝ × E => D.vector ε z.1 z.2) := by
  have h : Continuous (fun z : ℝ × E => z.1 / ε) := continuous_fst.div_const _
  exact D.shift_continuous.comp
    (h.prodMk ((D.source_continuous ε).comp
      (D.shift_continuous.comp (h.neg.prodMk continuous_snd))))

/-- The vector field vanishes at the origin. -/
theorem vector_zero (ε t : ℝ) : D.vector ε t 0 = 0 := by simp [vector,source]

/-- The Lipschitz constant for the source also works after transport,
uniformly in the time variable. -/
theorem vector_lipschitz (ε t : ℝ) (R : ℝ≥0) :
    LipschitzOnWith (D.lip ε R) (D.vector ε t) (closedBall 0 R) := by
  have hmem (x : E) (hx : x ∈ closedBall 0 (R:ℝ)) :
      D.shift (-(t/ε)) x ∈ closedBall 0 (R:ℝ) := by simpa using hx
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simpa only [vector,(D.shift _).isometry.dist_eq] using
    (D.source_lipschitz ε R).dist_le_mul _ (hmem x hx) _ (hmem y hy)

/-- Uniform vector-field bound on bounded balls. -/
theorem vector_bound (ε t : ℝ) (R : ℝ≥0) {x : E} (hx : x ∈ closedBall 0 (R:ℝ)) :
    ‖D.vector ε t x‖ ≤ (D.lip ε R * R : ℝ≥0) := by
  have h := (D.vector_lipschitz ε t R).dist_le_mul x hx 0
    (mem_closedBall_self (NNReal.coe_nonneg _))
  simp only [vector_zero,dist_zero_right] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by simpa using hx) (NNReal.coe_nonneg _))

end Dynamics

end BoltzmannBlowup.Fluid.H2
