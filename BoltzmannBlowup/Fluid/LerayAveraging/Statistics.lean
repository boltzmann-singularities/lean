module

public import BoltzmannBlowup.Fluid.LerayAveraging.Velocity
public import BoltzmannBlowup.Fluid.LerayFlight.Pairing

/-!
# Pairing the spatial and temporal tests

For Remark 4 of `sec:conclude`, we test each velocity component
against a weakly null time function. Conversely the discrepancy of a
fixed spatial measurement is itself weakly null in time. The duality
between these two operations follows by Fubini on an L² product.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Averaging Energy LerayEntropy LerayFlight

variable {U A B C : ℝ} {u : ℕ → Field} {v : Field}
  {f : ST → ℝ} {φ : Vel → ℝ} {a : ℝ → ℝ} {g : ℕ → ℝ → ℝ}

/-- Integrate the field against a fixed spatial test at each time. -/
def observation (φ : Vel → ℝ) (f : ST → ℝ) (t : ℝ) :=
  ∫ x, f (t,x) * φ x

/-- Integrate the field against a scalar function of time. -/
def profile (U : ℝ) (a : ℝ → ℝ) (f : ST → ℝ) (x : Vel) :=
  ∫ t, a t * f (t,x) ∂times U

/-- A squared estimate for spatial measurements. -/
theorem observation_bound (hf : SquareBound volume f C) (U : ℝ) (hB : 0 < B)
    (hφ : SquareBound volume φ B) :
    SquareBound (times U) (observation φ f) (B*C) := by
  unfold observation
  simp_rw [mul_comm _ (φ _)]
  exact project_bound hB hφ (reduce hf (slab_le U))

/-- The measured spatial profile belongs to L² with a common bound. -/
theorem profile_bound (hf : SquareBound volume f C) (hA : 0 < A)
    (ha : SquareBound (times U) a A) : SquareBound volume (profile U a f) (A*C) :=
  project_bound hA ha ((reduce hf (slab_le U)).comp Measure.measurePreserving_swap)

/-- Interchanging spatial and temporal measurements. -/
theorem tensor_pairing (hf : MemLp f 2 (slab U)) (ha : MemLp a 2 (times U))
    (hφ : MemLp φ 2 volume) :
    (∫ z, f z * (a z.1 * φ z.2) ∂slab U) =
      ∫ t, a t * observation φ f t ∂times U := by
  have hi : Integrable (fun z => f z * (a z.1 * φ z.2)) (slab U) :=
    hf.integrable_mul (phase_tensor ha hφ)
  rw [integral_prod _ hi]
  exact integral_congr_ae (.of_forall fun t => by
    dsimp only
    rw [observation, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by ring))

/-- Interchanging spatial and temporal measurements in the opposite direction. -/
theorem profile_pairing (hf : MemLp f 2 (slab U)) (ha : MemLp a 2 (times U))
    (hφ : MemLp φ 2 volume) :
    (∫ x, profile U a f x * φ x) = ∫ t, a t * observation φ f t ∂times U := by
  have hi : Integrable (fun z => f z * (a z.1 * φ z.2)) (slab U) :=
    hf.integrable_mul (phase_tensor ha hφ)
  rw [← tensor_pairing hf ha hφ, integral_prod_symm _ hi]
  exact integral_congr_ae (.of_forall fun x => by
    dsimp only
    rw [profile, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun t => by ring))

/-- Any fixed smooth compact spatial measurement of the velocity discrepancy
is weakly null in time. -/
theorem VelocityData.null (h : VelocityData U u v) (i : Fin 3) (hφ : Good φ) :
    WeakNull U (fun n => observation φ (discrepancy U (u n) v i)) := by
  obtain ⟨C,hC,hc⟩ := h.difference i
  let B := (∫ x, φ x ^ 2) + 1
  have hB : 0 < B := by unfold B; positivity
  have hb := hφ.sq.widen (le_add_of_nonneg_right zero_le_one)
  refine ⟨⟨B*C, by positivity, fun n => observation_bound (hc n) U hB hb⟩, ?_⟩
  intro a ha
  have hn := h.weak_difference i
  have ht := hn.test _ (phase_tensor ha hφ.sq.memLp)
  simp only [Pi.zero_apply, zero_mul, integral_zero] at ht
  refine ht.congr fun n => ?_
  rw [tensor_pairing (hn.seq n) ha hφ.sq.memLp]
  exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)

end BoltzmannBlowup.Fluid.LerayAveraging
