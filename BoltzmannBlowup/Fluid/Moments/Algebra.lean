module

public import BoltzmannBlowup.Fluid.Moments.Basic
public import BoltzmannBlowup.Fluid.Gain.Integral

/-!
# Weighted phase estimates

For `eq:integrated` we need actual integrable representatives, not
only the real-valued norm. In particular, the bound passes to a
pointwise limit by Fatou's lemma, as used below for the Picard
approximations and the first spatial difference quotients.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Fluid.Moments

variable {f g : Vel → Vel → ℝ} {A B C j k : ℝ}

/-- The Japanese bracket is bounded below by one. -/
theorem bracket_one (v : Vel) : 1 ≤ bracket v := by
  nlinarith [bracket_sq v, bracket_pos v, sq_nonneg ‖v‖]

/-- The bracket weight is positive for every real power. -/
theorem weight_pos (j : ℝ) (v : Vel) : 0 < bracket v ^ j :=
  Real.rpow_pos_of_pos (bracket_pos v) _

/-- The integrand in the phase norm is nonnegative. -/
theorem phaseWeight_nonneg (j : ℝ) (f : Vel → Vel → ℝ) (z : Phase) :
    0 ≤ phaseWeight j f z :=
  mul_nonneg (weight_pos _ _).le (abs_nonneg _)

/-- The phase norm is nonnegative. -/
theorem phaseNorm_nonneg (j : ℝ) (f : Vel → Vel → ℝ) : 0 ≤ phaseNorm j f :=
  integral_nonneg (phaseWeight_nonneg j f)

/-- A measurability criterion for weighted representatives. -/
theorem phaseWeight_meas (j : ℝ) (hf : Measurable (Function.uncurry f)) :
    Measurable (phaseWeight j f) :=
  (show Measurable (fun z : Phase => bracket z.2 ^ j) by unfold bracket; fun_prop).mul hf.norm

/-- A measurable phase function is measurable on each velocity slice. -/
theorem slice_meas (hf : Measurable (Function.uncurry f)) (x : Vel) : Measurable (f x) :=
  hf.comp (show Measurable (fun v : Vel => (x,v)) by fun_prop)

namespace Bound

/-- Increase an upper bound. -/
theorem widen (h : Bound j f A) (hab : A ≤ B) : Bound j f B :=
  ⟨h.measurable, h.integrable, h.le.trans hab⟩

/-- The upper bound is necessarily nonnegative. -/
theorem nonneg (h : Bound j f A) : 0 ≤ A := (phaseNorm_nonneg j f).trans h.le

/-- Replace the bound by the exact norm. -/
theorem exact_norm (h : Bound j f A) : Bound j f (phaseNorm j f) :=
  ⟨h.measurable, h.integrable, le_rfl⟩

/-- The zero density has zero norm. -/
theorem zero (j : ℝ) : Bound j (fun _ _ => 0) 0 := by
  refine ⟨measurable_const, ?_, ?_⟩
  · unfold phaseWeight
    simp
  · simp [phaseNorm]

/-- A majorant with known integral gives a moment estimate. -/
theorem of_le {u : Phase → ℝ} (hm : Measurable (Function.uncurry f))
    (hi : Integrable u (volume.prod volume))
    (hu : ∀ᵐ z ∂volume.prod volume, phaseWeight j f z ≤ u z)
    (hA : (∫ z, u z ∂volume.prod volume) ≤ A) : Bound j f A := by
  have h : Integrable (phaseWeight j f) (volume.prod volume) := by
    apply hi.mono' (phaseWeight_meas j hm).aestronglyMeasurable
    simpa only [Real.norm_eq_abs, abs_of_nonneg (phaseWeight_nonneg j f _)] using hu
  exact ⟨hm, h, (integral_mono_ae h hi hu).trans hA⟩

/-- Comparison of phase functions, with a possible decrease of moment order. -/
theorem mono (h : Bound j f A) (hm : Measurable (Function.uncurry g))
    (hkj : k ≤ j) (hd : ∀ x v, |g x v| ≤ |f x v|) : Bound k g A := by
  refine of_le hm h.integrable (ae_of_all _ fun z => ?_) h.le
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (bracket_one _) hkj)
    (hd _ _) (abs_nonneg _) (weight_pos _ _).le

/-- Decrease the moment order. -/
theorem lower (h : Bound j f A) (hkj : k ≤ j) : Bound k f A :=
  h.mono h.measurable hkj (fun _ _ => le_rfl)

/-- Constant multiples scale the norm by the absolute value. -/
theorem scale (h : Bound j f A) (c : ℝ) :
    Bound j (fun x v => c * f x v) (|c| * A) := by
  refine of_le (h.measurable.const_mul c) (h.integrable.const_mul |c|)
    (ae_of_all _ fun z => ?_) ?_
  · simp only [phaseWeight, abs_mul]
    rw [mul_left_comm]
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h.le (abs_nonneg _)

/-- The triangle inequality, in a form allowing comparison with a sum. -/
theorem add_of_le {u : Vel → Vel → ℝ} (hf : Bound j f A) (hg : Bound j g B)
    (hm : Measurable (Function.uncurry u))
    (hd : ∀ x v, |u x v| ≤ |f x v| + |g x v|) : Bound j u (A + B) := by
  refine of_le hm (hf.integrable.add hg.integrable) (ae_of_all _ fun z => ?_) ?_
  · simp only [Pi.add_apply, phaseWeight, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hd _ _) (weight_pos _ _).le
  · simp only [Pi.add_apply]
    rw [integral_add hf.integrable hg.integrable]
    exact add_le_add hf.le hg.le

/-- Sum of weighted phase estimates. -/
theorem add (hf : Bound j f A) (hg : Bound j g B) : Bound j (f + g) (A + B) :=
  hf.add_of_le hg (hf.measurable.add hg.measurable) (fun _ _ => abs_add_le _ _)

/-- Difference of weighted phase estimates. -/
theorem sub (hf : Bound j f A) (hg : Bound j g B) : Bound j (f - g) (A + B) :=
  hf.add_of_le hg (hf.measurable.sub hg.measurable) (fun _ _ => abs_sub _ _)

/-- Restatement in terms of the extended integral. -/
theorem integralBound (hf : Bound j f A) :
    Gain.IntegralBound (volume.prod volume) (phaseWeight j f) A :=
  Gain.IntegralBound.of_nonneg (phaseWeight_nonneg j f) hf.integrable hf.le

/-- Recover the phase estimate from its extended integral form. -/
theorem of_integralBound (hm : Measurable (Function.uncurry f))
    (h : Gain.IntegralBound (volume.prod volume) (phaseWeight j f) A) : Bound j f A := by
  refine ⟨hm, h.integrable (phaseWeight_meas j hm), ?_⟩
  exact (le_abs_self _).trans h.abs_le

/-- Pull back along a shear or spatial translation preserving phase volume. -/
theorem pull (hf : Bound j f A) {p : Phase → Vel}
    (hp : MeasurePreserving (fun z : Phase => (p z, z.2)) (volume.prod volume)
      (volume.prod volume)) : Bound j (fun x v => f (p (x,v)) v) A :=
  of_integralBound (hf.measurable.comp hp.measurable)
    (hf.integralBound.comp hp (phaseWeight_meas j hf.measurable))

/-- Spatial translations preserve weighted bounds. -/
theorem translate (hf : Bound j f A) (a : Vel) :
    Bound j (fun x v => f (x + a) v) A :=
  hf.pull (p := fun z => z.1 + a)
    ((measurePreserving_add_right volume a).prod (MeasurePreserving.id volume))

/-- The bound passes to the pointwise limit by Fatou. -/
theorem limit {u : ℕ → Vel → Vel → ℝ} (h : ∀ n, Bound j (u n) A)
    (ht : ∀ x v, Tendsto (fun n => u n x v) atTop (𝓝 (f x v))) : Bound j f A := by
  have hm : Measurable (Function.uncurry f) :=
    measurable_of_tendsto_metrizable (f := fun n => Function.uncurry (u n))
      (fun n => (h n).measurable) (tendsto_pi_nhds.mpr fun z => ht z.1 z.2)
  refine of_integralBound hm ⟨(h 0).nonneg, ?_⟩
  let F (n : ℕ) (z : Phase) := ENNReal.ofReal |phaseWeight j (u n) z|
  have hlim (z : Phase) :
      ENNReal.ofReal |phaseWeight j f z| = liminf (fun n => F n z) atTop :=
    (ENNReal.tendsto_ofReal (((ht z.1 z.2).abs.const_mul (bracket z.2 ^ j)).abs)).liminf_eq.symm
  have hm' (n : ℕ) : Measurable (F n) :=
    (phaseWeight_meas j (h n).measurable).norm.ennreal_ofReal
  simp_rw [hlim]
  exact (lintegral_liminf_le hm').trans
    ((liminf_le_liminf (u := fun _ => ENNReal.ofReal A)
      (Eventually.of_forall fun n => (h n).integralBound.le)).trans_eq (liminf_const _))

end Bound

end BoltzmannBlowup.Fluid.Moments
