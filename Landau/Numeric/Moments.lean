module

public import Landau.Numeric.Integrals
public import Landau.Conservation.Main

/-!
# Explicit mass and energy bounds

Section 4.1 of Theorem 1 (`theo:main`). The unit-amplitude
mass-plus-energy integral is invariant under free shear and is at most
768. Conservation propagates this bound to any solution slice and to
the focusing trace. The same bound also controls each conserved scalar
moment separately.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Landau.Numeric

open Conservation

variable {ε : ℝ} {F : Phase → ℝ}

private theorem initial_test_integrable (hε : 0 < ε) (p : Invariant) :
    Integrable (fun z : Phase => p.test z.2 * datum ε z.1 z.2) (volume.prod volume) := by
  have hi : Integrable (tested ε p (fun q => P q.1 q.2)) (volume.prod volume) :=
    (integrable_energyWeight.const_mul (ε * 1)).mono'
      (measurable_tested continuous_P.measurable _ _).aestronglyMeasurable
      (.of_forall fun q => norm_tested_le hε.le
        (by simp only [abs_of_pos (P_pos q.1 q.2), one_mul, le_refl]) p)
  simpa only [Function.comp_def, tested, one_smul, datum] using
    (measurePreserving_flight_shear 1).integrable_comp_of_integrable hi

/-- All five moments of the datum converge absolutely. -/
theorem initial_conserves (hε : 0 < ε) :
    ConservationLaws ε (fun z => datum ε z.1 z.2) :=
  ⟨⟨initial_test_integrable hε .mass, rfl⟩,
    fun i => ⟨initial_test_integrable hε (.coordinate i), rfl⟩,
    ⟨initial_test_integrable hε .energy, rfl⟩⟩

/-- The initial mass plus energy is at most 768 times the amplitude. -/
theorem initial_energy_le (hε : 0 < ε) :
    (∫ z : Phase, (1 + ‖z.2‖ ^ 2) * datum ε z.1 z.2 ∂volume.prod volume) ≤ 768 * ε := by
  rw [mul_comm 768]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left integral_energyWeight_le hε.le)
  rw [← integral_const_mul, ← integral_flight_shear 1 (fun q => ε * energyWeight q)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [datum, energyWeight, one_smul, bracket_sq, mul_left_comm]

/-- The mass-plus-energy estimate applies before focusing and at the trace. -/
theorem energy_le (hε : 0 < ε) (hc : ConservationLaws ε F) :
    (∫ z : Phase, (1 + ‖z.2‖ ^ 2) * F z ∂volume.prod volume) ≤ 768 * ε := by
  have h₀ := initial_conserves hε
  refine le_trans (le_of_eq ?_) (initial_energy_le hε)
  simp only [add_mul]
  rw [integral_add hc.1.1 hc.2.2.1, integral_add h₀.1.1 h₀.2.2.1, hc.1.2, hc.2.2.2]

/-- A uniform bound for each of the five scalar integrals. -/
theorem conserved_moment_le (hε : 0 < ε) (hc : ConservationLaws ε F) (p : Invariant) :
    |∫ z : Phase, p.test z.2 * F z ∂volume.prod volume| ≤ 768 * ε := by
  rw [(hc.for_test p).2, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (initial_conserves hε).integrable_weight
    (.of_forall fun z => ?_)).trans (initial_energy_le hε)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (datum_pos hε _ _), ← bracket_sq]
  exact mul_le_mul_of_nonneg_right (p.abs_test_le z.2) (datum_pos hε _ _).le

end Landau.Numeric
