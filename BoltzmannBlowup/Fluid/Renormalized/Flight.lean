module

public import BoltzmannBlowup.Fluid.Renormalized.Balance
public import BoltzmannBlowup.Fluid.Mild.Transport
public import BoltzmannBlowup.Conservation.Transport

/-!
# From the characteristic chain rule to a weak balance

The kinetic and mass equations in Remark 4, `sec:conclude`,
both follow from the same integration along free flights. Theorem
`Balance.of_flight` only uses regular derivatives away from a single
exceptional time and keeps both endpoint terms.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Renormalized

variable {ε T U : ℝ} {R W : ℝ → Phase → ℝ}

/-- Free flight on phase space. -/
def flight (ε t : ℝ) (z : Phase) : Phase := (freeX ε t z.1 z.2,z.2)

/-- The time-dependent free flight preserves spacetime measure. -/
theorem flight_preserving (ε S U : ℝ) :
    MeasurePreserving (fun p : ℝ × Phase => (p.1, flight ε p.1 p.2))
      (slab S U) (slab S U) :=
  (MeasurePreserving.id (volume.restrict (Icc S U))).skew_product (g := flight ε)
    (by unfold Function.uncurry flight freeX; fun_prop)
    (ae_of_all _ fun t => (measurePreserving_flight_shear (t / ε)).map_eq)

/-- Integrate the characteristic identity in the initial position and velocity. -/
theorem Balance.of_flight (hT : 0 ≤ T) (hU : 0 ≤ U)
    (hr : ∀ t ∈ Icc 0 U, Integrable (R t) (volume.prod volume))
    (hw : Integrable (Function.uncurry W) (slab 0 U))
    (hc : ∀ z, ContinuousOn (fun t => R t (flight ε t z)) (Icc 0 U))
    (hi : ∀ z, IntegrableOn (fun t => W t (flight ε t z)) (Icc 0 U))
    (hd : ∀ z, ∀ t ∈ Mild.regularTimes T U,
      HasDerivWithinAt (fun s => R s (flight ε s z)) (W t (flight ε t z)) (Icc 0 U) t) :
    Balance 0 U R W := by
  refine of_start hr hw (fun t ht => ?_)
  let w (p : ℝ × Phase) := W p.1 (flight ε p.1 p.2)
  have hw' : Integrable w (slab 0 t) :=
    (flight_preserving ε 0 t).integrable_comp_of_integrable
      (hw.mono_measure (Measure.prod_mono
        (Measure.restrict_mono_set _ (Icc_subset_Icc le_rfl ht.2)) le_rfl))
  have he (z : Phase) : R t (flight ε t z) = R 0 z + ∫ s in Icc 0 t, w (s,z) := by
    have h := Mild.recover_integral hT (hc z) (hi z) (hd z) t ht
    have he' : flight ε 0 z = z := by simp [flight, Mild.freeX_zero]
    rwa [he'] at h
  have hp (s : ℝ) : (∫ z, w (s,z) ∂volume.prod volume) = ∫ z, W s z ∂volume.prod volume :=
    integral_flight_shear (s/ε) (W s)
  have hs : (∫ z, R t z ∂volume.prod volume) = ∫ z, R t (flight ε t z) ∂volume.prod volume :=
    (integral_flight_shear (t/ε) (R t)).symm
  rw [hs, integral_congr_ae (ae_of_all _ he),
    integral_add (hr 0 ⟨le_rfl,hU⟩) hw'.integral_prod_right, add_sub_cancel_left,
    ← integral_prod_symm _ hw', integral_prod _ hw']
  exact integral_congr_ae (ae_of_all _ hp)

end BoltzmannBlowup.Fluid.Renormalized
