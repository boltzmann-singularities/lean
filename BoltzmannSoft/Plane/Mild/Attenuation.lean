module

public import BoltzmannSoft.Plane.Mild.Measurable
public import BoltzmannSoft.Plane.Mild.SmallData
public import BoltzmannSoft.Plane.Characteristics.Envelope

/-!
# Damping and signed frequency estimates

In §2.2, `eq:map` (2.4), integrability is local in time. The uniform
constants for the estimates only apply up to the prescribed horizon.
For the approximation in `eq:approx` (2.5) we keep the velocity
decay from `eq:line` (2.1) in `integrated_abs_loss_decay`.

This is the two-dimensional case of Remark 4, at the end of §2.6.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannSoft.Plane

/-- A larger finite endpoint leaves the collision law and envelope unchanged.
This allows purely local integrability statements on arbitrary finite slabs. -/
def longerInterval (k : Kernel) (T : ℝ) : Kernel :=
  { k with T := max k.T T, two_le := k.two_le.trans (le_max_left _ _) }

/-- The enlarged interval contains the requested time. -/
theorem longerInterval_time (k : Kernel) (T : ℝ) : inTime (longerInterval k T) T :=
  Or.inr (le_max_right ..)

/-- The decaying factor in (2.1) can be suppressed for the contraction. -/
theorem line_decay_le_one (k : Kernel) (v : Vel) : bracket v ^ (-kappa k) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket v) (neg_nonpos.mpr (kappa_pos k).le)

/-- Almost every velocity integral along a fixed characteristic is
genuine. The estimate holds for signed gases on any finite time slab. -/
theorem weighted_loss_ae_on (T : ℝ) (k : Kernel) {f : Gas} {D : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hb : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |f s y w| ≤ D * envelope k s y w)
    (t : ℝ) (x v : Vel) :
    ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
      Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * f s (flight t s x v) w) ∧
      |loss k f s (flight t s x v) v| ≤ D * loss k (envelope k) s (flight t s x v) v := by
  have h := (envelope_loss_on_line_on T (longerInterval k T) t x v (longerInterval_time k T)).1.prod_left_ae
  filter_upwards [h, ae_restrict_mem measurableSet_Icc] with s hs hst
  let y := flight t s x v
  let F := fun w : Vel => ‖v - w‖ ^ k.γ * f s y w
  have hm : Measurable F :=
    Measurable.mul (show Measurable (fun w : Vel => ‖v - w‖ ^ k.γ) by fun_prop)
      (hf.comp (show Measurable (fun w : Vel => (s,y,w)) by fun_prop))
  have hdom : ∀ᵐ w : Vel, ‖F w‖ ≤ D * lineLoss k t x v (w,s) := by
    refine Eventually.of_forall fun w => ?_
    have hp := Real.rpow_nonneg (norm_nonneg (v - w)) k.γ
    unfold F lineLoss
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp, mul_left_comm D]
    exact mul_le_mul_of_nonneg_left (hb s hst y w) hp
  have hi := (hs.const_mul D).mono' hm.aestronglyMeasurable hdom
  have he := norm_integral_le_of_norm_le (hs.const_mul D) hdom
  rw [Real.norm_eq_abs, integral_const_mul] at he
  exact ⟨hi,he⟩

/-- Specialisation of `weighted_loss_ae_on` to `[0,2]`. -/
theorem weighted_loss_ae (k : Kernel) {f : Gas} {D : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hb : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |f s y w| ≤ D * envelope k s y w)
    (t : ℝ) (x v : Vel) :
    ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 2),
      Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * f s (flight t s x v) w) ∧
      |loss k f s (flight t s x v) v| ≤ D * loss k (envelope k) s (flight t s x v) v :=
  weighted_loss_ae_on 2 k hf hb t x v

/-- Integrability in time along an arbitrary free characteristic. -/
theorem weighted_loss_integrable_on (T : ℝ) (k : Kernel) {f : Gas} {D : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hb : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |f s y w| ≤ D * envelope k s y w)
    (t : ℝ) (x v : Vel) :
    IntegrableOn (fun s => loss k f s (flight t s x v) v) (Icc 0 T) := by
  have hp : Measurable (fun s : ℝ => (s,flight t s x v,v)) := by
    unfold flight
    fun_prop
  have hm := (loss_measurable k hf).comp hp
  simp only [Function.comp_def] at hm
  have hi := (envelope_loss_on_line_on T (longerInterval k T) t x v (longerInterval_time k T)).2.1.integrable.const_mul D
  refine hi.mono' hm.aestronglyMeasurable ?_
  filter_upwards [weighted_loss_ae_on T k hf hb t x v] with s hs
  rw [Real.norm_eq_abs]
  exact hs.2

/-- Specialisation of `weighted_loss_integrable_on` to `[0,2]`. -/
theorem weighted_loss_integrable (k : Kernel) {f : Gas} {D : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hb : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |f s y w| ≤ D * envelope k s y w)
    (t : ℝ) (x v : Vel) :
    IntegrableOn (fun s => loss k f s (flight t s x v) v) (Icc 0 2) :=
  weighted_loss_integrable_on 2 k hf hb t x v

/-- Weighted bound on the absolute loss integrated over any subinterval. -/
theorem integrated_abs_loss_decay (T : ℝ) (k : Kernel) {f : Gas} {D : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hb : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |f s y w| ≤ D * envelope k s y w)
    (hD : 0 ≤ D) {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ T) (x v : Vel) (hT : inTime k T) :
    (∫ s in Icc u t, |loss k f s (flight t s x v) v|) ≤ SmallData.lineConstant k * bracket v ^ (-kappa k) * D := by
  have hi := (weighted_loss_integrable_on T k hf hb t x v).integrable.abs
  obtain ⟨-, hI, hB⟩ := envelope_loss_on_line_on T k t x v hT
  have hsub : Icc u t ⊆ Icc 0 T := Icc_subset_Icc hu ht
  refine (setIntegral_mono_set hi (Eventually.of_forall fun _ => abs_nonneg _)
    (ae_of_all volume hsub)).trans ?_
  have hdom := (weighted_loss_ae_on T k hf hb t x v).mono fun _ hs => hs.2
  refine (integral_mono_ae hi (hI.integrable.const_mul D) hdom).trans ?_
  rw [integral_const_mul, mul_comm (_ * bracket v ^ (-kappa k)) D]
  exact mul_le_mul_of_nonneg_left hB hD

/-- Loss estimate with the uniform, velocity-independent constant. -/
theorem integrated_abs_loss_on (T : ℝ) (k : Kernel) {f : Gas} {D : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hb : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |f s y w| ≤ D * envelope k s y w)
    (hD : 0 ≤ D) {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ T) (x v : Vel) (hT : inTime k T) :
    (∫ s in Icc u t, |loss k f s (flight t s x v) v|) ≤ SmallData.lineConstant k * D := by
  exact (integrated_abs_loss_decay T k hf hb hD hu ht x v hT).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      (SmallData.lineConstant_pos k).le (line_decay_le_one k v)) hD)

/-- Specialisation of `integrated_abs_loss_on` to `[0,2]`. -/
theorem integrated_abs_loss (k : Kernel) {f : Gas} {D : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hb : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |f s y w| ≤ D * envelope k s y w)
    (hD : 0 ≤ D) {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ 2) (x v : Vel) :
    (∫ s in Icc u t, |loss k f s (flight t s x v) v|) ≤ SmallData.lineConstant k * D :=
  integrated_abs_loss_on 2 k hf hb hD hu ht x v (inTime_two k)

/-- Time-integrated loss depends Lipschitz continuously on the gas. -/
theorem integrated_loss_diff_on (T : ℝ) (k : Kernel) {f g : Gas} {A B D : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hg : Measurable (fun z : ℝ × Vel × Vel => g z.1 z.2.1 z.2.2))
    (hfB : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |f s y w| ≤ A * envelope k s y w)
    (hgB : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |g s y w| ≤ B * envelope k s y w)
    (hd : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |f s y w - g s y w| ≤ D * envelope k s y w)
    (hD : 0 ≤ D) {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ T) (x v : Vel) (hT : inTime k T) :
    |(∫ s in Icc u t, loss k f s (flight t s x v) v) -
      (∫ s in Icc u t, loss k g s (flight t s x v) v)| ≤ SmallData.lineConstant k * D := by
  have hsub : Icc u t ⊆ Icc 0 T := Icc_subset_Icc hu ht
  have hfi := (weighted_loss_integrable_on T k hf hfB t x v).mono_set hsub
  have hgi := (weighted_loss_integrable_on T k hg hgB t x v).mono_set hsub
  have he : (fun s => loss k f s (flight t s x v) v - loss k g s (flight t s x v) v)
      =ᵐ[volume.restrict (Icc u t)] (fun s => loss k (f-g) s (flight t s x v) v) := by
    apply ae_restrict_of_ae_restrict_of_subset hsub
    filter_upwards [weighted_loss_ae_on T k hf hfB t x v, weighted_loss_ae_on T k hg hgB t x v]
      with s hs₁ hs₂
    simp only [loss, Pi.sub_apply, mul_sub]
    exact (integral_sub hs₁.1 hs₂.1).symm
  rw [← integral_sub hfi hgi, integral_congr_ae he]
  exact abs_integral_le_integral_abs.trans
    (integrated_abs_loss_on T k (f := f-g) (hf.sub hg) hd hD hu ht x v hT)

/-- Specialisation of `integrated_loss_diff_on` to `[0,2]`. -/
theorem integrated_loss_diff (k : Kernel) {f g : Gas} {A B D : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hg : Measurable (fun z : ℝ × Vel × Vel => g z.1 z.2.1 z.2.2))
    (hfB : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |f s y w| ≤ A * envelope k s y w)
    (hgB : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |g s y w| ≤ B * envelope k s y w)
    (hd : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |f s y w - g s y w| ≤ D * envelope k s y w)
    (hD : 0 ≤ D) {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ 2) (x v : Vel) :
    |(∫ s in Icc u t, loss k f s (flight t s x v) v) -
      (∫ s in Icc u t, loss k g s (flight t s x v) v)| ≤ SmallData.lineConstant k * D :=
  integrated_loss_diff_on 2 k hf hg hfB hgB hd hD hu ht x v (inTime_two k)

/-- Positive lower bound on every attenuation in the weighted ball. -/
theorem attenuation_lower_on (T : ℝ) (k : Kernel) {f : Gas} {D : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hb : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |f s y w| ≤ D * envelope k s y w)
    (hD : 0 ≤ D) {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ T) (x v : Vel) (hT : inTime k T) :
    Real.exp (-(SmallData.lineConstant k * D)) ≤ attenuation k f u t x v := by
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  exact (le_abs_self _).trans (abs_integral_le_integral_abs.trans
    (integrated_abs_loss_on T k hf hb hD hu ht x v hT))

/-- Specialisation of `attenuation_lower_on` to `[0,2]`. -/
theorem attenuation_lower (k : Kernel) {f : Gas} {D : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hb : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |f s y w| ≤ D * envelope k s y w)
    (hD : 0 ≤ D) {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ 2) (x v : Vel) :
    Real.exp (-(SmallData.lineConstant k * D)) ≤ attenuation k f u t x v :=
  attenuation_lower_on 2 k hf hb hD hu ht x v (inTime_two k)

private theorem exp_neg_lipschitz {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  have aux (a b : ℝ) (ha : 0 ≤ a) :
      Real.exp (-a) - Real.exp (-b) ≤ |a - b| := by
    have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a - b)) (Real.exp_pos (-a)).le
    rw [← Real.exp_add, show -a + (a - b) = -b by ring] at hm
    have h₁ := mul_le_mul_of_nonneg_left (neg_le_abs (a - b)) (Real.exp_pos (-a)).le
    have h₂ := mul_le_of_le_one_left (abs_nonneg (a - b))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))
    linarith only [hm,h₁,h₂]
  have h := aux y x hy
  rw [abs_sub_comm y x] at h
  exact abs_le.mpr ⟨by linarith only [h], aux x y hx⟩

/-- Lipschitz estimate for the attenuation in (2.4), with no regularity
assumption on the gases beyond measurability and the weighted bounds. -/
theorem attenuation_lipschitz_on (T : ℝ) (k : Kernel) {f g : Gas} {A B D : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hg : Measurable (fun z : ℝ × Vel × Vel => g z.1 z.2.1 z.2.2))
    (hfN : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, 0 ≤ f s y w)
    (hgN : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, 0 ≤ g s y w)
    (hfB : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |f s y w| ≤ A * envelope k s y w)
    (hgB : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |g s y w| ≤ B * envelope k s y w)
    (hd : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |f s y w - g s y w| ≤ D * envelope k s y w)
    (hD : 0 ≤ D) {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ T) (x v : Vel) (hT : inTime k T) :
    |attenuation k f u t x v - attenuation k g u t x v| ≤ SmallData.lineConstant k * D :=
  (exp_neg_lipschitz (integrated_loss_nonneg_on T k hfN hu ht x v)
    (integrated_loss_nonneg_on T k hgN hu ht x v)).trans
      (integrated_loss_diff_on T k hf hg hfB hgB hd hD hu ht x v hT)

/-- Specialisation of `attenuation_lipschitz_on` to `[0,2]`. -/
theorem attenuation_lipschitz (k : Kernel) {f g : Gas} {A B D : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hg : Measurable (fun z : ℝ × Vel × Vel => g z.1 z.2.1 z.2.2))
    (hfN : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, 0 ≤ f s y w)
    (hgN : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, 0 ≤ g s y w)
    (hfB : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |f s y w| ≤ A * envelope k s y w)
    (hgB : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |g s y w| ≤ B * envelope k s y w)
    (hd : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |f s y w - g s y w| ≤ D * envelope k s y w)
    (hD : 0 ≤ D) {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ 2) (x v : Vel) :
    |attenuation k f u t x v - attenuation k g u t x v| ≤ SmallData.lineConstant k * D :=
  attenuation_lipschitz_on 2 k hf hg hfN hgN hfB hgB hd hD hu ht x v (inTime_two k)

end BoltzmannSoft.Plane
