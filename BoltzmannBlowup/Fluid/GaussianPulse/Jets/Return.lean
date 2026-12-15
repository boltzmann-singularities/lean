module

public import BoltzmannBlowup.Fluid.GaussianPulse.Jets.Bound

/-!
# Returning from the local increment to phase derivatives

After `eq:data` (3.6), undoing the phase change costs at most one factor
$1+|Y|$ per derivative. The inequality `absorb` trades this power for
half the Gaussian. The estimate `Bound.pullback` applies to both
physical derivatives and packet spatial derivatives.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.GaussianPulse.Jets

open Pulse Lift

/-- Reciprocal length of the position increment. -/
def size (n : ℕ) (p : Phase) := 1+‖radius n • p.1‖

/-- The size is positive. -/
theorem size_pos (n : ℕ) (p : Phase) : 0 < size n p := by unfold size; positivity

/-- The length cancels the cost of undoing the increment. -/
theorem width_mul_size (n : ℕ) (p : Phase) : width n p * size n p = 1 :=
  inv_mul_cancel₀ (size_pos n p).ne'

/-- Absorb the polynomial in the Gaussian with an order-dependent constant. -/
theorem absorb (j : ℕ) (n : ℕ) (p : Phase) :
    gaussian n p.1 * size n p ^ j ≤
      Real.exp ((j:ℝ)^2/2) * Real.exp (-‖radius n • p.1‖^2/2) := by
  have h : size n p ≤ Real.exp ‖radius n • p.1‖ := by
    rw [size,add_comm]
    exact Real.add_one_le_exp _
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (size_pos n p).le h j)
    (show 0 ≤ gaussian n p.1 from (Real.exp_pos _).le)).trans ?_
  rw [gaussian,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  nlinarith only [sq_nonneg ((j:ℝ)-‖radius n • p.1‖)]

/-- The weaker angular weight with exponent twelve is sufficient for
the physical bound. -/
theorem shape_le (n : ℕ) (p : Phase) : shape n p.1 p.2 ≤ profile12 n p.1 p.2 := by
  have h (t : ℝ) : ((1+t^2)^12)⁻¹ ≤ ((1+t^2)^6)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (le_add_of_nonneg_right
      (sq_nonneg t)) (by decide))
  exact mul_le_mul (h _) (h _) (by positivity) (by positivity)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pull back a local estimate along any linear increment. -/
theorem Bound.pullback {j n : ℕ} {p : Phase} {g : Phase → ℝ} {C A D : ℝ}
    (h : Bound j g (C * gaussian n p.1 * A)) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hD : 0 ≤ D) (L : E →L[ℝ] Phase) (hL : ‖L‖ ≤ D * size n p) :
    ‖iteratedFDeriv ℝ j (fun a => g (L a)) 0‖ ≤
      C * D^j * Real.exp ((j:ℝ)^2/2) * Real.exp (-‖radius n • p.1‖^2/2) * A := by
  obtain ⟨u,he,hu,hb⟩ := h
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  have he' := he.comp_tendsto ht
  have hi := jet_linear hu L 0 j
  rw [map_zero] at hi
  change ‖iteratedFDeriv ℝ j (g ∘ L) 0‖ ≤ _
  rw [(he'.iteratedFDeriv ℝ j).eq_of_nhds]
  refine hi.trans ?_
  have hp : 0 < gaussian n p.1 := Real.exp_pos _
  refine (mul_le_mul (hb j le_rfl) (pow_le_pow_left₀ (norm_nonneg _) hL j)
    (by positivity) (by positivity)).trans ?_
  rw [mul_pow]
  have hh := mul_le_mul_of_nonneg_left (absorb j n p) (by positivity : 0 ≤ C * D^j * A)
  exact le_trans (le_of_eq (by ring : C * gaussian n p.1 * A * (D^j * size n p ^ j) =
    (C * D^j * A) * (gaussian n p.1 * size n p ^ j))) (hh.trans_eq (by ring))

/-- The increment recovering ordinary changes in position. -/
def spatial (n : ℕ) (p : Phase) : Vel →L[ℝ] Phase :=
  size n p • ContinuousLinearMap.inl ℝ Vel Vel

/-- Exact recovery of the position increment. -/
theorem vary_spatial (n : ℕ) (p : Phase) (a : Vel) :
    vary n p (spatial n p a) = (p.1+a,p.2) := by
  apply Prod.ext <;> simp [vary_eq,spatial,smul_smul,width_mul_size]

/-- The position change costs precisely the reciprocal width. -/
theorem spatial_le (n : ℕ) (p : Phase) : ‖spatial n p‖ ≤ 1 * size n p := by
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (size_pos _ _).le fun a => ?_
  change ‖size n p • (a,(0:Vel))‖ ≤ _
  rw [norm_smul_of_nonneg (size_pos n p).le,Prod.norm_def,norm_zero,
    max_eq_left (norm_nonneg a)]

end BoltzmannBlowup.Fluid.GaussianPulse.Jets
