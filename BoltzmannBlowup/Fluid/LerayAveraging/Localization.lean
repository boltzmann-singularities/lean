module

public import BoltzmannBlowup.Fluid.LerayAveraging.Bounds

/-!
# Localization of L² velocity averages

For Remark 4 (`sec:conclude`), first work with bounded velocity tests
supported on a finite ball. In the space variables the fluctuation is
globally square integrable, so only a cutoff in time is needed in
order to pair against the space-time adjoint.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Energy Averaging

variable {U R e E s V B C D : ℝ} {G : Gas} {ψ : Vel → ℝ}

/-- A phase box is contained in full space-time-velocity space. -/
theorem phaseBox_le (U V : ℝ) : phaseBox U V ≤ volume := by
  rw [phaseBox_eq]
  exact Measure.restrict_le_self

/-- A cylinder is also a restriction of space-time-velocity volume. -/
theorem cylinder_eq (U R : ℝ) :
    cylinder U R = volume.restrict (region U R ×ˢ (univ : Set Vel)) := by
  rw [cylinder, box_eq, Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod ST Vel]

/-- The zero extension agrees with the density at times in the physical slab. -/
theorem restrictTime_eq (G : Gas) {p : ST × Vel} (ht : p.1.1 ∈ Icc 0 U) :
    restrictTime U G p = G p.1.1 p.1.2 p.2 :=
  indicator_of_mem (s := {q : ST × Vel | q.1.1 ∈ Icc 0 U}) ht (field G)

/-- Weight a time-localized density by a velocity test. -/
def cap (U : ℝ) (ψ : Vel → ℝ) (G : Gas) (p : ST × Vel) :=
  ψ p.2 * restrictTime U G p

/-- Common L² bound for the localized densities. -/
theorem cap_bound (hψ : Window ψ V D) (hG : SquareBound volume (restrictTime U G) C) :
    SquareBound (volume.prod (BV V)) (cap U ψ G) (D ^ 2 * C) := by
  refine reduce (weighted hG (hψ.measurable.comp measurable_snd) (fun _ => hψ.bound _)) ?_
  rw [Measure.volume_eq_prod ST Vel]
  exact Measure.prod_mono le_rfl Measure.restrict_le_self

/-- Integrating the localized weighted density recovers the full velocity moment
on the physical slab. -/
theorem project_cap (hψ : Window ψ V D) {z : ST} (ht : z.1 ∈ Icc 0 U) :
    project V (cap U ψ G) z = average ψ G z := by
  rw [Averaging.project, Averaging.average, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := closedBall (0 : Vel) V) (f := fun v => ψ v * G z.1 z.2 v)
    (fun v hv => by rw [hψ.support v (by simpa using hv), zero_mul])]
  exact integral_congr_ae (.of_forall fun v => congrArg (ψ v * ·)
    (restrictTime_eq (p := (z,v)) G ht))

/-- The difference of two zero extensions matches the flight change on the box. -/
theorem restrict_move (he : e ∈ Icc 0 E) (hs : s ∈ Icc 0 1) (G : Gas) (U V : ℝ) :
    (fun p => restrictTime (U + E) G (move e s p) - restrictTime (U + E) G p)
      =ᵐ[phaseBox U V] change e s G := by
  rw [phaseBox_eq]
  filter_upwards [ae_restrict_mem (domain_compact U V).measurableSet] with p hp
  have ht := (mem_region.mp hp.1).1
  have hv : ‖p.2‖ ≤ V := by simpa using hp.2
  have ht' : (move e s p).1.1 ∈ Icc 0 (U + E) :=
    (mem_region.mp (travel_mem he hs hp.1 hv)).1
  rw [restrictTime_eq G ht', restrictTime_eq G
    (Icc_subset_Icc_right (le_add_of_nonneg_right (he.1.trans he.2)) ht)]
  rfl

/-- The transport error is square integrable without any pointwise bounds. -/
theorem change_integrable (he : e ∈ Icc 0 E) (hs : s ∈ Icc 0 1)
    (hG : SquareBound volume (restrictTime (U + E) G) C) (V : ℝ) :
    Integrable (fun p => change e s G p ^ 2) (phaseBox U V) := by
  have hb := (hG.comp (move_preserving e s)).sub hG
  exact (reduce hb (phaseBox_le U V)).int.congr
    ((restrict_move he hs G U V).mono fun _ h => congrArg (· ^ 2) h)

/-- The localized density inherits the L² control over short flights. -/
theorem cap_error (he : e ∈ Icc 0 E) (hs : s ∈ Icc 0 1)
    (hψ : Window ψ V D) (hG : SquareBound volume (restrictTime (U + E) G) C)
    (h : (∫ p, change e s G p ^ 2 ∂phaseBox U V) ≤ B) :
    let f := cap (U + E) ψ G
    SquareBound (phaseBox U V) (fun p => f (move e s p) - f p) (D ^ 2 * B) := by
  let r := fun p => restrictTime (U + E) G (move e s p) - restrictTime (U + E) G p
  have hr := reduce ((hG.comp (move_preserving e s)).sub hG) (phaseBox_le U V)
  have hb : SquareBound (phaseBox U V) r B := by
    refine ⟨hr.meas, hr.int, le_trans (le_of_eq ?_) h⟩
    exact integral_congr_ae ((restrict_move he hs G U V).mono fun _ h => congrArg (· ^ 2) h)
  convert weighted hb (hψ.measurable.comp measurable_snd) (fun _ => hψ.bound _) using 1
  funext p
  change ψ p.2 * restrictTime (U + E) G (move e s p) - ψ p.2 * restrictTime (U + E) G p = _
  rw [← mul_sub]
  rfl

end BoltzmannBlowup.Fluid.LerayAveraging
