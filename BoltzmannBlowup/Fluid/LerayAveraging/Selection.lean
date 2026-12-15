module

public import BoltzmannBlowup.Fluid.LerayAveraging.Correlation

/-!
# The short-flight selection principle for L² densities

In the velocity averaging estimate for Remark 4 (`sec:conclude`), the
adjoint estimate controls the time integral of a linear pairing. A
short flight realizes this control. All bounds on the test function
and on the density in the selection statement are integral bounds.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Energy Averaging

variable {w : ST → ℝ} {f : ST × Vel → ℝ} {B C R : ℝ}

/-- The flight map also preserves volume restricted to a velocity ball. -/
theorem move_ball (e s R : ℝ) :
    MeasurePreserving (move e s) (volume.prod (BV R)) (volume.prod (BV R)) := by
  have h := (MeasurePreserving.id (BV R)).skew_product
    (μc := (volume : Measure ST)) (μd := volume)
    (g := fun v z => z + travel e s v) (by unfold Function.uncurry travel; fun_prop)
    (.of_forall fun v => (measurePreserving_add_right volume (travel e s v)).map_eq)
  exact Measure.measurePreserving_swap.comp (h.comp Measure.measurePreserving_swap)

/-- The sample at a fixed flight length is absolutely integrable. -/
theorem sample_integrable (hw : SquareBound volume w B)
    (hf : SquareBound (volume.prod (BV R)) f C) (e s : ℝ) :
    Integrable (fun p : ST × Vel => w p.1 * f (p.1 + travel e s p.2, p.2))
      (volume.prod (BV R)) :=
  (lift hw (BV R)).mul (hf.comp (move_ball e s R))

private theorem sample_translate (e s R : ℝ) (w : ST → ℝ) (f : ST × Vel → ℝ) :
    sample e R w f s =
      ∫ p : ST × Vel, w (p.1 - travel e s p.2) * f p ∂volume.prod (BV R) := by
  rw [← (move_ball e s R).integral_comp' (fun p => w (p.1 - travel e s p.2) * f p)]
  change _ = ∫ p : ST × Vel,
    w (p.1 + travel e s p.2 - travel e s p.2) * f (p.1 + travel e s p.2, p.2)
      ∂volume.prod (BV R)
  simp only [sample, add_sub_cancel_right]

private theorem sample_integral (hw : Packet volume B w)
    (hf : SquareBound (volume.prod (BV R)) f C) (e h : ℝ) :
    Integrable (sample e R w f) (times h) ∧
    (∫ s, sample e R w f s ∂times h) =
      ∫ p, f p * adjoint e h w p ∂volume.prod (BV R) := by
  have hh := hw.flights e h R
  have hi := (lift hf (times h)).mul (.of_int hh.measurable hh.square)
  have he : sample e R w f = fun s => ∫ p : ST × Vel,
      f p * w (p.1 - travel e s p.2) ∂volume.prod (BV R) := by
    funext s
    rw [sample_translate]
    exact integral_congr_ae (.of_forall fun p => mul_comm _ _)
  rw [he]
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← integral_prod_symm _ hi, integral_prod _ hi]
  exact integral_congr_ae (.of_forall fun p => integral_const_mul (f p)
    (fun s => w (p.1 - travel e s p.2)) (μ := times h))

/-- Select a flight with a small pairing, uniformly in the scaling of time. -/
theorem select_flight {h : ℝ} (hh : 0 < h) (R : ℝ) {M C δ : ℝ}
    (hM : 0 < M) (hC : 0 < C) (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝 (0 : ST), ∀ e : ℝ, ∀ w : ST → ℝ, ∀ B, Packet volume B w →
      SquareBound volume w M → ∀ f : ST × Vel → ℝ, SquareBound (volume.prod (BV R)) f C →
      ∃ s ∈ Icc 0 h, sample e R (testDiff e a w) f s ≤ δ := by
  let η := h * δ / 2
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [small_adjoint h R hM
    (by positivity : 0 < η ^ 2 / C)] with a ha e w B hw hm f hf
  have hu := (hw.diff e a).adjoint e h R
  have hi := sample_integral (hw.diff e a) hf e h
  have hs := small_pair hC hη hf ⟨hu.measurable, hu.square, ha e w B hw hm⟩
  rw [← hi.2] at hs
  by_contra! hlt
  have hl := integral_mono_ae (integrable_const δ) hi.1
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs => (hlt s hs).le)
  rw [integral_const, smul_eq_mul, times, Measure.real_def, Measure.restrict_apply_univ,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hh.le), sub_zero] at hl
  exact (not_lt_of_ge (hl.trans hs)) (half_lt_self (mul_pos hh hδ))

end BoltzmannBlowup.Fluid.LerayAveraging
