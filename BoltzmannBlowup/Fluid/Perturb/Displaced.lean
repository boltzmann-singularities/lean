module

public import BoltzmannBlowup.Fluid.Perturb.Kernel

/-!
# Propagation of finite spatial increments

Because spatial translation commutes with free transport, the same
exponential comparison works for every displacement. We use the
estimate uniformly up to the focus as required by `eq:control`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid.Perturb

open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

open Mild

variable {ε T U B c δ D C t : ℝ} {G H F S : Gas} {d : Bool}

/-- Difference from the value displaced by z. -/
def inc (z : Vel) (F : Gas) : Gas := fun t x v => F t x v - F t (x+z) v

/-- The sum of the two transported weights. -/
def pair (ε T : ℝ) (z : Vel) : Gas :=
  fun t x v => weight ε T t x v + weight ε T t (x+z) v

/-- Spatial shifts commute with characteristics. -/
theorem shift_line (ε s : ℝ) (y z v : Vel) :
    freeX ε s y v + z = freeX ε s (y+z) v := add_right_comm _ _ _

/-- Both derivative weights are constant on free flights. -/
theorem pair_flight (ε T U : ℝ) (z : Vel) : FlightWeight ε U 1 (pair ε T z) where
  const_pos := zero_lt_one
  nonneg _ _ _ _ := add_nonneg (weight_pos _ _ _ _ _).le (weight_pos _ _ _ _ _).le
  compare t _ s _ x v := by rw [pair, shift_line, weight_flight, weight_flight, one_mul, pair]

/-- A mild identity with its source, before imposing a weight on increments. -/
structure Evolution (ε U : ℝ) (F S : Gas) : Prop where
  /-- Integrability along trajectories. -/
  integrable : ∀ y v, IntegrableOn (fun s => S s (freeX ε s y v) v) (Icc 0 U)
  /-- Equation along trajectories. -/
  mild : ∀ t ∈ Icc 0 U, ∀ y v,
    F t (freeX ε t y v) v = F 0 y v + ∫ s in Icc 0 t, S s (freeX ε s y v) v

/-- Take the difference of two translated equations. -/
theorem Evolution.shift (h : Evolution ε U F S) (z : Vel) :
    Evolution ε U (inc z F) (inc z S) := by
  constructor
  · intro y v
    simp only [inc, shift_line]
    exact (h.integrable y v).sub (h.integrable (y+z) v)
  · intro t ht y v
    have hsub : Icc 0 t ⊆ Icc 0 U := Icc_subset_Icc_right ht.2
    simp only [inc, shift_line]
    rw [h.mild t ht, h.mild t ht,
      integral_sub ((h.integrable y v).mono_set hsub) ((h.integrable (y+z) v).mono_set hsub)]
    ring

/-- The signed right-hand side in the incompressible scaling. -/
def signed (ε : ℝ) (F : Gas) : Gas :=
  fun t x v => (ε^2)⁻¹ * Q (F t x) (F t x) v

/-- A nonnegative solution fulfils the velocity slice assumptions. -/
theorem solution_slice (h : Perturbation ε T U B c δ d G H F)
    (ht : t ∈ Icc 0 U) (x : Vel) : Slice ε T t B x (F t x) :=
  ⟨h.toSolution.weighted.joint.measurable ht x, fun v => (h.positive _ ht x v).le,
    fun v => (le_abs_self _).trans (h.bound _ ht x v)⟩

private theorem displaced (h : Perturbation ε T U B c δ d G H F)
    (hk : Kernel ε T U C) (hB : 0 ≤ B) (hD : B ≤ D)
    (hi : ∀ x y v, |F 0 x v - F 0 y v| ≤ D * ‖y-x‖ * (weight ε T 0 x v + weight ε T 0 y v))
    (z : Vel) :
    Comparison ε T U (D*‖z‖) (changeRate ε B C) (pair ε T z) (inc z F) (inc z (signed ε F)) := by
  have he : Evolution ε U F (signed ε F) := ⟨h.integrable, h.mild⟩
  refine ⟨(he.shift z).integrable, (he.shift z).mild, fun x v => ?_, ?_⟩
  · simpa only [inc,pair,add_sub_cancel_left] using hi x (x+z) v
  intro t ht x a ha hdiff
  exact hk.source ht ⟨hB, by rw [add_sub_cancel_left]; exact
    (mul_le_mul_of_nonneg_right hD (norm_nonneg _)).trans ha,
    solution_slice h ht.1 _, solution_slice h ht.1 _, hdiff⟩

/-- The derivative scale controls all finite differences, including at the endpoint. -/
theorem solution_increments (h : Perturbation ε T U B c δ d G H F)
    (hk : Kernel ε T U C) (hT : 0 ≤ T) (hB : 0 ≤ B) (hD : B ≤ D)
    (hi : ∀ x y v, |F 0 x v - F 0 y v| ≤ D * ‖y-x‖ * (weight ε T 0 x v + weight ε T 0 y v)) :
    ∃ A ≥ B, ∀ t ∈ Icc 0 U, ∀ x y, Increment ε T t B (A * ‖y-x‖) x y (F t x) (F t y) := by
  let K := changeRate ε B C
  have hc := hk.pos
  have hK : 0 ≤ K := by unfold K changeRate; positivity
  have hd := hB.trans hD
  have ha : B ≤ 2 * D * clock T (2*K) U :=
    hD.trans ((by linarith : D ≤ 2*D).trans
      (le_mul_of_one_le_right (by positivity) (clock_one (by positivity) _ _)))
  refine ⟨_, ha, fun t ht x y => ⟨hB, mul_le_mul_of_nonneg_right ha (norm_nonneg _),
    solution_slice h ht x, solution_slice h ht y, fun v => ?_⟩⟩
  let z := y-x
  have hcontrol : Control U (pair ε T z) (inc z F) B := by
    intro r hr w u
    rw [inc,pair,mul_add]
    exact (abs_sub _ _).trans (add_le_add
      ((h.bound _ hr _ _).trans (mul_le_mul_of_nonneg_left (envelope_le_weight _ _ _ _ _) hB))
      ((h.bound _ hr _ _).trans (mul_le_mul_of_nonneg_left (envelope_le_weight _ _ _ _ _) hB)))
  have H' := (displaced h hk hB hD hi z).bound hT (by positivity) hK
    (pair_flight _ _ _ _) ⟨B,hB,hcontrol⟩ t ht x v
  rw [inc, pair, show x + z = y by unfold z; abel] at H'
  exact H'.trans_eq (by unfold z K; ring)

end BoltzmannBlowup.Fluid.Perturb
