module

public import BoltzmannBlowup.Characteristics.LossLine
public import BoltzmannBlowup.Mild.SmallData

/-!
# Damping factor for the mild map

In (2.5), estimates of weighted differences must apply to all free
trajectories. The integrability argument here applies to a signed gas
on each trajectory. Nonnegativity enters only for estimates on the
exponential itself. In particular the focusing time need not have a
finite velocity integral. All constants are uniform in the upper endpoint `T`.

§2.3, `eq:map` (2.5). Main declarations `attenuation_le_one_on`, `attenuation_lower_on` and
`attenuation_lipschitz_on`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter

namespace BoltzmannBlowup

/-- Attenuation on the line terminating at (t,x,v). -/
def attenuation (k : Kernel) (f : Gas) (u t : ℝ) (x v : Vel) : ℝ :=
  Real.exp (-(∫ s in Icc u t, loss k f s (flight t s x v) v))

/-- Joint measurability of the collision frequency. -/
theorem loss_measurable (k : Kernel) {f : Gas}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2)) :
    Measurable (fun z : ℝ × Vel × Vel => loss k f z.1 z.2.1 z.2.2) := by
  let F := fun z : (ℝ × Vel × Vel) × Vel =>
    ‖z.1.2.2 - z.2‖ ^ k.γ * f z.1.1 z.1.2.1 z.2
  have hm : Measurable F := by
    exact Measurable.mul (show Measurable (fun z : (ℝ × Vel × Vel) × Vel =>
      ‖z.1.2.2 - z.2‖ ^ k.γ) by fun_prop)
      (hf.comp (show Measurable (fun z : (ℝ × Vel × Vel) × Vel =>
        (z.1.1,z.1.2.1,z.2)) by fun_prop))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- A parameter-dependent integral with two measurable endpoints.
The convention is zero on reversed intervals. -/
theorem measurable_interval_integral {X : Type*} [MeasurableSpace X]
    {F : X × ℝ → ℝ} {a b : X → ℝ} (hF : Measurable F)
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => ∫ s in Icc (a x) (b x), F (x,s)) := by
  let S := {z : X × ℝ | a z.1 ≤ z.2 ∧ z.2 ≤ b z.1}
  have hs : MeasurableSet S :=
    (measurableSet_le (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hb.comp measurable_fst))
  have hm := ((hF.indicator hs).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable
  have he : (fun x => ∫ s in Icc (a x) (b x), F (x,s)) =
      (fun x => ∫ s, S.indicator F (x,s)) := by
    funext x
    exact (integral_indicator (μ := volume) (f := fun s => F (x,s))
      (show MeasurableSet (Icc (a x) (b x)) from measurableSet_Icc)).symm
  rw [he]
  exact hm

/-- Measurability jointly in both times and the two phase variables. -/
theorem attenuation_measurable (k : Kernel) {f : Gas}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2)) :
    Measurable (fun z : ℝ × ℝ × Vel × Vel =>
      attenuation k f z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  let F := fun z : (ℝ × ℝ × Vel × Vel) × ℝ =>
    loss k f z.2 (flight z.1.2.1 z.2 z.1.2.2.1 z.1.2.2.2) z.1.2.2.2
  have hm : Measurable F :=
    (loss_measurable k hf).comp (show Measurable (fun z : (ℝ × ℝ × Vel × Vel) × ℝ =>
      (z.2,flight z.1.2.1 z.2 z.1.2.2.1 z.1.2.2.2,z.1.2.2.2)) by
        unfold flight
        fun_prop)
  have h := measurable_interval_integral hm
    (show Measurable (fun z : ℝ × ℝ × Vel × Vel => z.1) from measurable_fst)
    (show Measurable (fun z : ℝ × ℝ × Vel × Vel => z.2.1) from measurable_fst.comp measurable_snd)
  exact h.neg.exp

/-- Almost every velocity integral along a fixed characteristic is
genuine. The estimate holds for signed gases on the whole time slab. -/
theorem weighted_loss_ae_on (T : ℝ) (k : Kernel) {f : Gas} {D : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hb : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |f s y w| ≤ D * envelope k s y w)
    (t : ℝ) (x v : Vel) :
    ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
      Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * f s (flight t s x v) w) ∧
      |loss k f s (flight t s x v) v| ≤ D * loss k (envelope k) s (flight t s x v) v := by
  have h := (envelope_loss_on_line_on T k t x v).1.prod_left_ae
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
  have hi := (envelope_loss_on_line_on T k t x v).2.1.integrable.const_mul D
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
theorem integrated_abs_loss_on (T : ℝ) (k : Kernel) {f : Gas} {D : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hb : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |f s y w| ≤ D * envelope k s y w)
    (hD : 0 ≤ D) {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ T) (x v : Vel) :
    (∫ s in Icc u t, |loss k f s (flight t s x v) v|) ≤ SmallData.lineConstant * D := by
  have hi := (weighted_loss_integrable_on T k hf hb t x v).integrable.abs
  obtain ⟨-, hI, hB⟩ := envelope_loss_on_line_on T k t x v
  have hbound : Real.sqrt Real.pi * (16 * Real.pi) ≤ SmallData.lineConstant := by
    refine (mul_le_mul_of_nonneg_right SmallData.gaussian_factor.2 (by positivity :
      0 ≤ 16 * Real.pi)).trans ?_
    unfold SmallData.lineConstant
    linarith only [SmallData.gaussian_factor.1]
  have hsub : Icc u t ⊆ Icc 0 T := Icc_subset_Icc hu ht
  refine (setIntegral_mono_set hi (Eventually.of_forall fun _ => abs_nonneg _)
    (ae_of_all volume hsub)).trans ?_
  have hdom := (weighted_loss_ae_on T k hf hb t x v).mono fun _ hs => hs.2
  refine (integral_mono_ae hi (hI.integrable.const_mul D) hdom).trans ?_
  rw [integral_const_mul, mul_comm SmallData.lineConstant]
  exact mul_le_mul_of_nonneg_left (hB.trans hbound) hD

/-- Specialisation of `integrated_abs_loss_on` to `[0,2]`. -/
theorem integrated_abs_loss (k : Kernel) {f : Gas} {D : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hb : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |f s y w| ≤ D * envelope k s y w)
    (hD : 0 ≤ D) {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ 2) (x v : Vel) :
    (∫ s in Icc u t, |loss k f s (flight t s x v) v|) ≤ SmallData.lineConstant * D :=
  integrated_abs_loss_on 2 k hf hb hD hu ht x v

/-- Time-integrated loss depends Lipschitz continuously on the gas. -/
theorem integrated_loss_diff_on (T : ℝ) (k : Kernel) {f g : Gas} {A B D : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hg : Measurable (fun z : ℝ × Vel × Vel => g z.1 z.2.1 z.2.2))
    (hfB : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |f s y w| ≤ A * envelope k s y w)
    (hgB : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |g s y w| ≤ B * envelope k s y w)
    (hd : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |f s y w - g s y w| ≤ D * envelope k s y w)
    (hD : 0 ≤ D) {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ T) (x v : Vel) :
    |(∫ s in Icc u t, loss k f s (flight t s x v) v) -
      (∫ s in Icc u t, loss k g s (flight t s x v) v)| ≤ SmallData.lineConstant * D := by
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
    (integrated_abs_loss_on T k (f := f-g) (hf.sub hg) hd hD hu ht x v)

/-- Specialisation of `integrated_loss_diff_on` to `[0,2]`. -/
theorem integrated_loss_diff (k : Kernel) {f g : Gas} {A B D : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hg : Measurable (fun z : ℝ × Vel × Vel => g z.1 z.2.1 z.2.2))
    (hfB : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |f s y w| ≤ A * envelope k s y w)
    (hgB : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |g s y w| ≤ B * envelope k s y w)
    (hd : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |f s y w - g s y w| ≤ D * envelope k s y w)
    (hD : 0 ≤ D) {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ 2) (x v : Vel) :
    |(∫ s in Icc u t, loss k f s (flight t s x v) v) -
      (∫ s in Icc u t, loss k g s (flight t s x v) v)| ≤ SmallData.lineConstant * D :=
  integrated_loss_diff_on 2 k hf hg hfB hgB hd hD hu ht x v

/-- The integrated loss of a nonnegative gas has the correct sign. -/
theorem integrated_loss_nonneg_on (T : ℝ) (k : Kernel) {f : Gas}
    (hn : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, 0 ≤ f s y w)
    {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ T) (x v : Vel) :
    0 ≤ ∫ s in Icc u t, loss k f s (flight t s x v) v := by
  apply setIntegral_nonneg measurableSet_Icc
  intro s hs
  exact integral_nonneg fun w =>
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hn s (Icc_subset_Icc hu ht hs) _ w)

/-- Specialisation of `integrated_loss_nonneg_on` to `[0,2]`. -/
theorem integrated_loss_nonneg (k : Kernel) {f : Gas}
    (hn : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, 0 ≤ f s y w)
    {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ 2) (x v : Vel) :
    0 ≤ ∫ s in Icc u t, loss k f s (flight t s x v) v :=
  integrated_loss_nonneg_on 2 k hn hu ht x v

/-- The damping factor is strictly positive. -/
theorem attenuation_pos (k : Kernel) (f : Gas) (u t : ℝ) (x v : Vel) :
    0 < attenuation k f u t x v := Real.exp_pos _

/-- The positive map has damping at most one. -/
theorem attenuation_le_one_on (T : ℝ) (k : Kernel) {f : Gas}
    (hn : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, 0 ≤ f s y w)
    {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ T) (x v : Vel) :
    attenuation k f u t x v ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integrated_loss_nonneg_on T k hn hu ht x v))

/-- Specialisation of `attenuation_le_one_on` to `[0,2]`. -/
theorem attenuation_le_one (k : Kernel) {f : Gas}
    (hn : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, 0 ≤ f s y w)
    {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ 2) (x v : Vel) :
    attenuation k f u t x v ≤ 1 :=
  attenuation_le_one_on 2 k hn hu ht x v

/-- Positive lower bound on every attenuation in the weighted ball. -/
theorem attenuation_lower_on (T : ℝ) (k : Kernel) {f : Gas} {D : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hb : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |f s y w| ≤ D * envelope k s y w)
    (hD : 0 ≤ D) {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ T) (x v : Vel) :
    Real.exp (-(SmallData.lineConstant * D)) ≤ attenuation k f u t x v := by
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  exact (le_abs_self _).trans (abs_integral_le_integral_abs.trans
    (integrated_abs_loss_on T k hf hb hD hu ht x v))

/-- Specialisation of `attenuation_lower_on` to `[0,2]`. -/
theorem attenuation_lower (k : Kernel) {f : Gas} {D : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hb : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |f s y w| ≤ D * envelope k s y w)
    (hD : 0 ≤ D) {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ 2) (x v : Vel) :
    Real.exp (-(SmallData.lineConstant * D)) ≤ attenuation k f u t x v :=
  attenuation_lower_on 2 k hf hb hD hu ht x v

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

/-- Lipschitz estimate for the attenuation in (2.5), with no regularity
assumption on the gases beyond measurability and the weighted bounds. -/
theorem attenuation_lipschitz_on (T : ℝ) (k : Kernel) {f g : Gas} {A B D : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hg : Measurable (fun z : ℝ × Vel × Vel => g z.1 z.2.1 z.2.2))
    (hfN : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, 0 ≤ f s y w)
    (hgN : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, 0 ≤ g s y w)
    (hfB : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |f s y w| ≤ A * envelope k s y w)
    (hgB : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |g s y w| ≤ B * envelope k s y w)
    (hd : ∀ s ∈ Icc (0 : ℝ) T, ∀ y w, |f s y w - g s y w| ≤ D * envelope k s y w)
    (hD : 0 ≤ D) {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ T) (x v : Vel) :
    |attenuation k f u t x v - attenuation k g u t x v| ≤ SmallData.lineConstant * D :=
  (exp_neg_lipschitz (integrated_loss_nonneg_on T k hfN hu ht x v)
    (integrated_loss_nonneg_on T k hgN hu ht x v)).trans
      (integrated_loss_diff_on T k hf hg hfB hgB hd hD hu ht x v)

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
    |attenuation k f u t x v - attenuation k g u t x v| ≤ SmallData.lineConstant * D :=
  attenuation_lipschitz_on 2 k hf hg hfN hgN hfB hgB hd hD hu ht x v

end BoltzmannBlowup
