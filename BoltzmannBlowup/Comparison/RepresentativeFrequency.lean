module

public import BoltzmannBlowup.Comparison.RepresentativeCollision
public import Mathlib.MeasureTheory.Integral.SetToL1.DominatedConvergence

/-!
# The collision frequency is finite on almost every line

The comparison in Theorem 1 (`theo:main`, §2.4) needs the frequency
integral to exist at almost every time on almost every characteristic.
For a Borel representative, `frequency_on_lines` deduces this from
conservation of mass and energy alone. The gain and loss integrability
conditions in time are separate requirements in the mild equation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set

namespace BoltzmannBlowup.Comparison

variable {k : Kernel} {d T : ℝ} {f : Gas}

private theorem speed_le_moments (k : Kernel) (v w : Vel) :
    ‖v - w‖ ^ k.γ ≤ 2 + ‖v‖ + ‖w‖ ^ 2 := by
  have h₁ : 1 ≤ 1 + ‖v - w‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h₂ : ‖v - w‖ ≤ 1 + ‖v - w‖ := le_add_of_nonneg_left zero_le_one
  refine (Real.rpow_le_rpow (norm_nonneg _) h₂ k.nonneg).trans
    ((Real.rpow_le_rpow_of_exponent_le h₁ k.le_one).trans ?_)
  rw [Real.rpow_one]
  nlinarith only [norm_sub_le v w, sq_nonneg (‖w‖ - 1), norm_nonneg w]

private theorem frequency_slice {t : ℝ} (hb : BorelGas f)
    (hn : ∀ x v, 0 ≤ f t x v) (hc : Conserved k d f t) :
    ∀ᵐ z : Vel × Vel ∂volume.prod volume,
      Integrable (fun w : Vel => ‖z.2 - w‖ ^ k.γ * f t z.1 w) := by
  have hm : Integrable (fun z : Vel × Vel => f t z.1 z.2) (volume.prod volume) := by
    simpa only [one_mul] using hc.1.1
  have hs := hm.prod_right_ae.and hc.2.2.1.prod_right_ae
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Vel))).ae hs]
    with z hz
  have hi : Integrable
      (fun w : Vel => (2 + ‖z.2‖) * f t z.1 w + ‖w‖ ^ 2 * f t z.1 w) :=
    (hz.1.const_mul _).add hz.2
  have hmeas : Measurable (f t z.1) :=
    hb.comp (show Measurable (fun w : Vel => (t,z.1,w)) by fun_prop)
  have hmeas' : Measurable (fun w : Vel => ‖z.2 - w‖ ^ k.γ * f t z.1 w) := by fun_prop
  refine hi.mono' hmeas'.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hn _ _)),
    ← add_mul]
  exact mul_le_mul_of_nonneg_right (speed_le_moments k _ _) (hn _ _)

/-- Mass and energy imply finiteness of the velocity integral defining
the frequency for almost every time on almost every characteristic. -/
theorem frequency_on_lines (hb : BorelGas f) (hn : ∀ t x v, 0 ≤ f t x v)
    (hc : ∀ t ∈ Icc 0 T, Conserved k d f t) :
    ∀ᵐ z : Vel × Vel ∂volume.prod volume, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      Integrable (fun w : Vel => ‖z.2 - w‖ ^ k.γ * f t (z.1 + t • z.2) w) := by
  let L := fun (p : (Vel × Vel) × ℝ) (w : Vel) =>
    ‖p.1.2 - w‖ ^ k.γ * f p.2 (p.1.1 + p.2 • p.1.2) w
  have hL : Measurable (Function.uncurry L) := by
    refine Measurable.mul (show Measurable (fun p : ((Vel × Vel) × ℝ) × Vel =>
      ‖p.1.1.2 - p.2‖ ^ k.γ) by fun_prop) ?_
    exact hb.comp (show Measurable (fun p : ((Vel × Vel) × ℝ) × Vel =>
      (p.1.2,p.1.1.1 + p.1.2 • p.1.1.2,p.2)) by fun_prop)
  have hm : MeasurableSet {p | Integrable (L p) volume} :=
    measurableSet_integrable hL.stronglyMeasurable
  refine (Measure.ae_ae_comm hm).mpr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (measurePreserving_flight_shear t).quasiMeasurePreserving.ae
    (frequency_slice hb (hn t) (hc t ht))

end BoltzmannBlowup.Comparison
