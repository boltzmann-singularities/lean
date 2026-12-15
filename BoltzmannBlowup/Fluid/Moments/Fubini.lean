module

public import BoltzmannBlowup.Fluid.Moments.Algebra

/-!
# Integrating moment estimates

These Fubini lemmas assemble velocity bounds into phase bounds and
phase bounds into time integrals. They are used for the global
moment estimate of §5, `eq:integrated`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Moments

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

/-- Integrate a family of nonnegative estimates, requiring the bounds
only almost everywhere. -/
theorem integrate_bounds [SFinite μ] [SFinite ν] {u : α × β → ℝ} {M : α → ℝ}
    (hm : AEStronglyMeasurable u (μ.prod ν)) (hn : ∀ z, 0 ≤ u z)
    (hi : Integrable M μ)
    (h : ∀ᵐ a ∂μ, Integrable (fun b => u (a,b)) ν ∧ (∫ b, u (a,b) ∂ν) ≤ M a) :
    Integrable u (μ.prod ν) ∧ (∫ z, u z ∂μ.prod ν) ≤ ∫ a, M a ∂μ := by
  have hu : Integrable u (μ.prod ν) := by
    refine (integrable_prod_iff hm).mpr ⟨h.mono fun _ ha => ha.1, ?_⟩
    apply hi.mono' hm.norm.integral_prod_right'
    filter_upwards [h] with a ha
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn _),
      abs_of_nonneg (show 0 ≤ ∫ b, u (a,b) ∂ν from integral_nonneg fun b => hn (a,b))]
    exact ha.2
  refine ⟨hu, ?_⟩
  rw [integral_prod _ hu]
  exact integral_mono_ae hu.integral_prod_left hi (h.mono fun _ ha => ha.2)

/-- Integrability and estimate of the spacetime moment. -/
theorem phase_bounds [SFinite μ] {j : ℝ} {F : α → Vel → Vel → ℝ} {M : α → ℝ}
    (hm : AEStronglyMeasurable (fun p : α × Phase => F p.1 p.2.1 p.2.2)
      (μ.prod (volume.prod volume)))
    (hi : Integrable M μ) (h : ∀ᵐ a ∂μ, Bound j (F a) (M a)) :
    Integrable (fun p : α × Phase => phaseWeight j (F p.1) p.2) (μ.prod (volume.prod volume)) ∧
    (∫ p : α × Phase, phaseWeight j (F p.1) p.2 ∂μ.prod (volume.prod volume)) ≤
      ∫ a, M a ∂μ := by
  have hmeas : Measurable (fun p : α × Phase => bracket p.2.2 ^ j) := by
    unfold bracket
    fun_prop
  exact integrate_bounds (hmeas.aestronglyMeasurable.mul hm.norm)
    (fun _ => phaseWeight_nonneg _ _ _) hi (h.mono fun _ ha => ⟨ha.integrable, ha.le⟩)

/-- The norm of an average is at most the average of the norms. -/
theorem Bound.average [SFinite μ] {j : ℝ} {F : α → Vel → Vel → ℝ} {M : α → ℝ}
    (hm : Measurable (fun p : α × Phase => F p.1 p.2.1 p.2.2))
    (hi : Integrable M μ) (h : ∀ᵐ a ∂μ, Bound j (F a) (M a)) :
    Bound j (fun x v => ∫ a, F a x v ∂μ) (∫ a, M a ∂μ) := by
  obtain ⟨hu, he⟩ := phase_bounds hm.aestronglyMeasurable hi h
  rw [integral_prod_symm _ hu] at he
  refine of_le hm.stronglyMeasurable.integral_prod_left'.measurable hu.integral_prod_right
    (ae_of_all _ fun z => ?_) he
  simp only [phaseWeight, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm (μ := μ) (fun a => F a z.1 z.2)) (weight_pos _ _).le

/-- Weighted absolute value on a single spatial slice. -/
def vWeight (j : ℝ) (f : Vel → ℝ) (v : Vel) := bracket v ^ j * |f v|

/-- A local absolute velocity moment. -/
def moment (j : ℝ) (f : Vel → ℝ) := ∫ v, vWeight j f v

/-- The weights in the velocity integral are nonnegative. -/
theorem vWeight_nonneg (j : ℝ) (f : Vel → ℝ) (v : Vel) : 0 ≤ vWeight j f v :=
  mul_nonneg (weight_pos _ _).le (abs_nonneg _)

/-- Velocity moments are nonnegative. -/
theorem moment_nonneg (j : ℝ) (f : Vel → ℝ) : 0 ≤ moment j f :=
  integral_nonneg (vWeight_nonneg _ _)

/-- A quantitative local bound with the corresponding integrability. -/
structure VBound (j : ℝ) (f : Vel → ℝ) (C : ℝ) : Prop where
  /-- Measurability on velocity space. -/
  measurable : Measurable f
  /-- Finiteness of the integral. -/
  integrable : Integrable (vWeight j f)
  /-- Bound for the moment. -/
  le : moment j f ≤ C

namespace VBound

variable {j k A B : ℝ} {f g : Vel → ℝ}

/-- The upper bound is nonnegative. -/
theorem nonneg (h : VBound j f A) : 0 ≤ A := (moment_nonneg j f).trans h.le

/-- Increase the upper bound. -/
theorem widen (h : VBound j f A) (hab : A ≤ B) : VBound j f B :=
  ⟨h.measurable, h.integrable, h.le.trans hab⟩

/-- Use the exact moment as a bound. -/
theorem exact_norm (h : VBound j f A) : VBound j f (moment j f) :=
  ⟨h.measurable, h.integrable, le_rfl⟩

/-- Recover the velocity estimate from a majorant. -/
theorem of_le {u : Vel → ℝ} (hm : Measurable f) (hi : Integrable u)
    (hd : ∀ᵐ v, vWeight j f v ≤ u v) (hA : (∫ v, u v) ≤ A) : VBound j f A := by
  have hwm : Measurable (vWeight j f) :=
    (show Measurable (fun v : Vel => bracket v ^ j) by unfold bracket; fun_prop).mul hm.norm
  have h : Integrable (vWeight j f) := by
    refine hi.mono' hwm.aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs, abs_of_nonneg (vWeight_nonneg j f _)] using hd
  exact ⟨hm, h, (integral_mono_ae h hi hd).trans hA⟩

/-- Comparison of velocity moments and decrease of moment order. -/
theorem mono (h : VBound j f A) (hm : Measurable g) (hkj : k ≤ j)
    (hd : ∀ v, |g v| ≤ |f v|) : VBound k g A := by
  refine of_le hm h.integrable (ae_of_all _ fun v => ?_) h.le
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (bracket_one _) hkj)
    (hd _) (abs_nonneg _) (weight_pos _ _).le

/-- Decrease the moment order. -/
theorem lower (h : VBound j f A) (hkj : k ≤ j) : VBound k f A :=
  h.mono h.measurable hkj (fun _ => le_rfl)

/-- Integrability of a velocity function with nonnegative moment order. -/
theorem int (h : VBound j f A) (hj : 0 ≤ j) : Integrable f := by
  apply h.integrable.mono' h.measurable.aestronglyMeasurable
  exact ae_of_all _ fun v =>
    le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_rpow (bracket_one v) hj)

/-- Absolute mass bound from a nonnegative moment order. -/
theorem mass_abs (h : VBound j f A) (hj : 0 ≤ j) : (∫ v, |f v|) ≤ A := by
  simpa only [moment, vWeight, Real.rpow_zero, one_mul] using (h.lower hj).le

/-- Signed mass bound from a nonnegative moment order. -/
theorem mass_le (h : VBound j f A) (hj : 0 ≤ j) : |mass f| ≤ A :=
  (norm_integral_le_integral_norm f).trans (h.mass_abs hj)

/-- A zero-order bound from the ordinary velocity integral. -/
theorem zero (hm : Measurable f) (hi : Integrable f) (h : (∫ v, |f v|) ≤ A) :
    VBound 0 f A := by
  refine ⟨hm, ?_, ?_⟩
  · unfold vWeight
    simpa only [Real.rpow_zero, one_mul] using hi.abs
  · simpa only [moment, vWeight, Real.rpow_zero, one_mul] using h

/-- Scaling by a real constant. -/
theorem scale (h : VBound j f A) (c : ℝ) :
    VBound j (fun v => c * f v) (|c| * A) := by
  refine of_le (h.measurable.const_mul c) (h.integrable.const_mul |c|)
    (ae_of_all _ fun v => ?_) ?_
  · simp only [vWeight, abs_mul]
    rw [mul_left_comm]
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h.le (abs_nonneg _)

/-- Triangle estimate for a sum. -/
theorem add (hf : VBound j f A) (hg : VBound j g B) : VBound j (f + g) (A + B) := by
  refine of_le (hf.measurable.add hg.measurable) (hf.integrable.add hg.integrable)
    (ae_of_all _ fun v => ?_) ?_
  · simp only [Pi.add_apply, vWeight, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (weight_pos _ _).le
  · simp only [Pi.add_apply]
    rw [integral_add hf.integrable hg.integrable]
    exact add_le_add hf.le hg.le

end VBound

namespace Bound

variable {j A : ℝ} {f : Vel → Vel → ℝ}

/-- A phase estimate yields velocity integrability for almost every position. -/
theorem slices (h : Bound j f A) : ∀ᵐ x, VBound j (f x) (moment j (f x)) :=
  h.integrable.prod_right_ae.mono fun x hx => ⟨slice_meas h.measurable x, hx, le_rfl⟩

/-- The local moment is integrable in space. -/
theorem moment_int (h : Bound j f A) : Integrable (fun x => moment j (f x)) :=
  h.integrable.integral_prod_left

/-- The phase norm is the spatial integral of the local moment. -/
theorem phase_eq (h : Bound j f A) : phaseNorm j f = ∫ x, moment j (f x) :=
  integral_prod _ h.integrable

/-- Assemble a phase estimate from an integrable family of velocity estimates. -/
theorem of_slices {M : Vel → ℝ} (hm : Measurable (Function.uncurry f))
    (hi : Integrable M) (h : ∀ᵐ x, VBound j (f x) (M x))
    (hA : (∫ x, M x) ≤ A) : Bound j f A := by
  obtain ⟨h₁,h₂⟩ := integrate_bounds (phaseWeight_meas j hm).aestronglyMeasurable
    (phaseWeight_nonneg _ _) hi (h.mono fun _ hx => ⟨hx.integrable, hx.le⟩)
  exact ⟨hm, h₁, h₂.trans hA⟩

end Bound

end BoltzmannBlowup.Fluid.Moments
