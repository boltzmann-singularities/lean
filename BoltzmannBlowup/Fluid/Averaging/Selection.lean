module

public import BoltzmannBlowup.Fluid.Averaging.Pairing
public import BoltzmannBlowup.Fluid.Energy.Squares

/-!
# Selecting a short flight for a translated test

For the compactness step in Remark 4 (`sec:conclude`), pairing the
adjoint with an L²-bounded density gives a small integral over all
flight lengths in a prescribed short interval. It suffices to extract
one such length for each test and density.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Averaging

variable {w : ST → ℝ} {f : ST × Vel → ℝ} {B D : ℝ}

/-- Pair a space-time test with a density evaluated after one flight. -/
def sample (e R : ℝ) (w : ST → ℝ) (f : ST × Vel → ℝ) (s : ℝ) : ℝ :=
  ∫ p : ST × Vel, w p.1 * f (p.1 + travel e s p.2, p.2) ∂volume.prod (BV R)

/-- Test functions can be regarded as functions on space-time and a velocity ball. -/
theorem Packet.lift (hw : Packet volume B w) (R : ℝ) :
    Packet (volume.prod (BV R)) B (fun p : ST × Vel => w p.1) := by
  simpa only [sub_zero] using hw.shifts (BV R) (d := fun _ => (0 : ST)) measurable_const

/-- Integrability of the pairing at a fixed flight length. -/
theorem Packet.sample_integrable (hw : Packet volume B w) (hf : Measurable f)
    (hb : ∀ p, |f p| ≤ D) (e R s : ℝ) :
    Integrable (fun p : ST × Vel => w p.1 * f (p.1 + travel e s p.2, p.2))
      (volume.prod (BV R)) :=
  ((hw.lift R).mul (f := fun p => f (p.1 + travel e s p.2, p.2))
    (hf.comp (by unfold travel; fun_prop)) (fun _ => hb _)).integrable

private theorem sample_translate (hw : Packet volume B w) (hf : Measurable f)
    (hb : ∀ p, |f p| ≤ D) (e R s : ℝ) :
    sample e R w f s = ∫ p : ST × Vel, w (p.1 - travel e s p.2) * f p ∂volume.prod (BV R) := by
  have hi := ((hw.shifts (BV R) (d := travel e s) (by unfold travel; fun_prop)).mul hf hb).integrable
  rw [sample, integral_prod_symm _ (hw.sample_integrable hf hb e R s), integral_prod_symm _ hi]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simpa only [add_sub_cancel_right] using integral_add_right_eq_self
    (fun z => w (z - travel e s v) * f (z,v)) (travel e s v) (μ := volume)

/-- The integrated pairing equals the adjoint pairing, and both sides are integrable. -/
theorem Packet.sample_integral (hw : Packet volume B w) (hf : Measurable f)
    (hb : ∀ p, |f p| ≤ D) (e R h : ℝ) :
    Integrable (sample e R w f) (times h) ∧
    (∫ s, sample e R w f s ∂times h) =
      ∫ p, Averaging.adjoint e h w p * f p ∂volume.prod (BV R) := by
  have hi := ((hw.flights e h R).mul (f := fun p => f p.1)
    (hf.comp measurable_fst) (fun _ => hb _)).integrable
  have he : sample e R w f = fun s => ∫ p : ST × Vel,
      w (p.1 - travel e s p.2) * f p ∂volume.prod (BV R) := funext (sample_translate hw hf hb e R)
  rw [he]
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← integral_prod_symm _ hi, integral_prod _ hi]
  exact integral_congr_ae (.of_forall fun p => integral_mul_const (f p)
    (fun s => w (p.1 - travel e s p.2)) (μ := times h))

private theorem small_product {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {C η : ℝ} {u g : X → ℝ} (hc : 0 < C) (hη : 0 < η)
    (hu : Energy.SquareBound μ u (η ^ 2 / C)) (hg : Energy.SquareBound μ g C) :
    (∫ x, u x * g x ∂μ) ≤ η := by
  have h := (hu.scale C).pair (hg.scale η)
  simp_rw [show ∀ x, C * u x * (η * g x) = C * η * (u x * g x) from fun x => by ring,
    integral_const_mul] at h
  rw [show C ^ 2 * (η ^ 2 / C) = C * η ^ 2 by field_simp] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (C * η) by positivity)
  linarith only [h]

/-- For small test translations there is a short flight with a small pairing.
The choice of translation neighbourhood depends only on the common bounds. -/
theorem select_flight {h : ℝ} (hh : 0 < h) (R : ℝ) {M C δ : ℝ}
    (hM : 0 < M) (hC : 0 < C) (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝 (0 : ST), ∀ e : ℝ, ∀ w : ST → ℝ, Packet volume 1 w →
      (∫ z, |w z|) ≤ M → ∀ f : ST × Vel → ℝ, Energy.SquareBound (volume.prod (BV R)) f C →
      (∃ D, ∀ p, |f p| ≤ D) → ∃ s ∈ Icc 0 h, sample e R (testDiff e a w) f s ≤ δ := by
  let η := h * δ / 2
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [small_adjoint h R hM
    (by positivity : 0 < η ^ 2 / C)] with a ha e w hw hm f hf hb
  obtain ⟨D, hd⟩ := hb
  have hu := (hw.diff e a).adjoint e h R
  have hi := (hw.diff e a).sample_integral hf.meas hd e R h
  have hs := small_product hC hη ⟨hu.measurable, hu.square, ha e w hw hm⟩ hf
  rw [← hi.2] at hs
  by_contra! hlt
  have hl := integral_mono_ae (integrable_const δ) hi.1
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs => (hlt s hs).le)
  rw [integral_const, smul_eq_mul, times, Measure.real_def, Measure.restrict_apply_univ,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hh.le), sub_zero] at hl
  exact (not_lt_of_ge (hl.trans hs)) (half_lt_self (mul_pos hh hδ))

end BoltzmannBlowup.Fluid.Averaging
