module

public import BoltzmannBlowup.Fluid.LerayFlight.Acoustic
public import BoltzmannBlowup.Fluid.LerayAveraging.Bounds

/-!
# Spatial pairing estimates for the acoustic system

The uniform energy estimate in Remark 4 (`sec:conclude`) controls
pairings against static tests, both pointwise in time and in square
integral. No assumptions on negative times enter the argument.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

open Energy LerayAveraging

variable {e : ℕ → ℝ} {p : ℕ → Scalar} {u : ℕ → Field} {U C : ℝ}
  {φ : Potential} {W : Probe}

/-- A partial derivative is a good test. -/
theorem Good.coord (h : Good φ) (i : Fin 3) : Good (Pressure.D i φ) :=
  ⟨Pressure.smooth_D h.1 i,h.2.fderiv_apply ℝ (axis i)⟩

/-- Each component of the pressure test in the acoustic generator
is admissible. -/
theorem Good.drive (h : Good φ) (i : Fin 3) : Good (drive φ i) :=
  ⟨(h.coord i).1.const_smul (5/3:ℝ),(h.coord i).2.smul_left (f := fun _ => (5/3:ℝ))⟩

/-- The divergence of a vector test is admissible. -/
theorem divergence_good (h : ∀ i, Good (W i)) : Good (divergence W) := by
  refine ⟨Pressure.smooth_sum (fun i => ((h i).coord i).1),?_⟩
  rw [divergence,Fin.sum_univ_three]
  exact (((h 0).coord 0).2.add ((h 1).coord 1).2).add ((h 2).coord 2).2

/-- Spatial square integrability of an admissible test. -/
theorem Good.sq (h : Good φ) :
    SquareBound volume φ (∫ x, φ x ^ 2) := by
  apply SquareBound.of_int h.1.continuous.measurable
  exact (h.1.continuous.pow 2).integrable_of_hasCompactSupport (by
    simp only [_root_.sq]
    exact h.2.mul_right)

/-- Integrate a scalar square-integrable field against a test. -/
theorem Good.mul_int {f : Potential} (h : Good φ) (hf : SquareBound volume f C) :
    Integrable (fun x => f x * φ x) := hf.mul h.sq

/-- A convenient uniform bound on scalar pairings. -/
theorem Good.mul_bound {f : Potential} (h : Good φ) (hf : SquareBound volume f C) :
    |∫ x, f x * φ x| ≤ C + ∫ x, φ x ^ 2 := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (hf.integral_norm_mul h.sq)

namespace Acoustic

/-- Uniform control of any fixed pairing on all nonnegative times. -/
theorem pairing_bound (h : Acoustic e p u) (hφ : Good φ) (hw : ∀ i, Good (W i)) :
    ∃ B > (0:ℝ), ∀ n t, 0 ≤ t → |pairing (p n) (u n) t φ W| ≤ B := by
  obtain ⟨C,hC,hc⟩ := h.energy
  let B := C + (∫ x, φ x ^ 2) + ∑ i, (C + ∫ x, W i x ^ 2)
  refine ⟨max B 1,lt_max_of_lt_right zero_lt_one,fun n t ht => ?_⟩
  obtain ⟨hp,hu⟩ := hc n t ht
  refine le_trans ?_ (le_max_left _ _)
  exact (abs_add_le _ _).trans (add_le_add (hφ.mul_bound hp)
    ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => (hw i).mul_bound (hu i))))

/-- Joint measurability of the unknowns implies time measurability
of every spatial pairing. -/
theorem pairing_meas (h : Acoustic e p u) (hU : 0 ≤ U) (hφ : Good φ) (hw : ∀ i, Good (W i))
    (n : ℕ) : AEStronglyMeasurable (fun t => pairing (p n) (u n) t φ W)
      (volume.restrict (Icc 0 U)) := by
  have hp := ((h.pressure_meas n U hU).mul
    (hφ.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable).integral_prod_right'
  have hu (i : Fin 3) := ((h.velocity_meas n i U hU).mul
    ((hw i).1.continuous.measurable.comp measurable_snd).aestronglyMeasurable).integral_prod_right'
  simp only [pairing,Fin.sum_univ_three]
  exact hp.add (((hu 0).add (hu 1)).add (hu 2))

/-- Every pairing is integrable on bounded time intervals. -/
theorem pairing_int (h : Acoustic e p u) (hU : 0 ≤ U) (hφ : Good φ) (hw : ∀ i, Good (W i))
    (n : ℕ) : IntegrableOn (fun t => pairing (p n) (u n) t φ W) (Icc 0 U) := by
  obtain ⟨B,_,hb⟩ := h.pairing_bound hφ hw
  refine Integrable.of_bound (h.pairing_meas hU hφ hw n) B ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs]
  exact hb n t ht.1

/-- Products of two pairings are integrable in time. -/
theorem pairing_product {ψ : Potential} {V : Probe} (h : Acoustic e p u) (hU : 0 ≤ U)
    (hφ : Good φ) (hw : ∀ i, Good (W i)) (hψ : Good ψ) (hv : ∀ i, Good (V i))
    (n : ℕ) : IntegrableOn
      (fun t => pairing (p n) (u n) t φ W * pairing (p n) (u n) t ψ V) (Icc 0 U) := by
  obtain ⟨B,_,hb⟩ := h.pairing_bound hψ hv
  refine (h.pairing_int hU hφ hw n).integrable.mul_bdd
    (c := B) (h.pairing_meas hU hψ hv n) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs]
  exact hb n t ht.1

/-- Each pair of scalar and vector tests defines an L² observation in time. -/
theorem pairing_sq (h : Acoustic e p u) (hU : 0 ≤ U) (hφ : Good φ) (hw : ∀ i, Good (W i))
    (n : ℕ) : IntegrableOn (fun t => pairing (p n) (u n) t φ W ^ 2) (Icc 0 U) := by
  simp_rw [sq]
  exact h.pairing_product hU hφ hw hφ hw n

end Acoustic


end BoltzmannBlowup.Fluid.LerayFlight
