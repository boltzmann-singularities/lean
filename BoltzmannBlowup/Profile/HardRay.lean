module

public import BoltzmannBlowup.Profile.HardFibre

/-!
# Dominated convergence at a fixed partner velocity

The rescaled time a belongs to (0,r], hence ‖(a/r)w‖ ≤ ‖w‖.
For a fixed w the translated Gaussian can be bounded by a constant
depending on w times exp(−a²/2). This bound is used only on the time
ray. A separate integrable estimate is used for the w integral.

§2.7, `eq:profile` (2.9). Main declaration `hardFibre_tendsto`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup

private theorem hardRay_measurable {f : Gas}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (t r : ℝ) (x ω w : Vel) : Measurable (hardRay f t r x ω w) := by
  have hm : Measurable (fun a : ℝ =>
      (1-a/r, x + ((1-t)*r) • ω - a • ω, w)) := by fun_prop
  exact (measurable_const.mul (hf.comp hm)).indicator measurableSet_Ioc

private theorem ray_geometry (y ω w : Vel) (hω : ‖ω‖ = 1) (hy : ‖y‖ ≤ 1)
    {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (har : a ≤ r) :
    Real.exp (-‖focusY (1-a/r) (y-a • ω) w‖ ^ 2) ≤
      Real.exp ((1+‖w‖)^2) * Real.exp (-(1/2:ℝ) * a ^ 2) := by
  let Y := focusY (1-a/r) (y-a • ω) w
  have hw : ‖(a/r) • w‖ ≤ ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ha hr.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hr).mpr har)
  have he : a • ω = y + (a/r) • w - Y := by
    unfold Y focusY
    rw [sub_sub_cancel]
    module
  have hp : a ≤ 1 + ‖w‖ + ‖Y‖ := by
    calc
      a = ‖a • ω‖ := by rw [norm_smul, hω, mul_one, Real.norm_eq_abs, abs_of_nonneg ha]
      _ = ‖y + (a/r) • w - Y‖ := by rw [he]
      _ ≤ ‖y + (a/r) • w‖ + ‖Y‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add ((norm_add_le _ _).trans (add_le_add hy hw)) le_rfl
  rw [← Real.exp_add, Real.exp_le_exp]
  change -(‖Y‖ ^ 2) ≤ _
  nlinarith only [pow_le_pow_left₀ ha hp 2, sq_nonneg ((1+‖w‖) - ‖Y‖)]

private theorem ray_majorant {f : Gas} {D : ℝ}
    (hb : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |f s y w| ≤ D * envelope .hard s y w)
    (hD : 0 ≤ D) {t r : ℝ} (hr : 1 ≤ r) (x ω w : Vel) (hω : ‖ω‖ = 1)
    (hy : ‖x + ((1-t)*r) • ω‖ ≤ 1) {a : ℝ} (ha : 0 < a) :
    ‖hardRay f t r x ω w a‖ ≤
      ((1+‖w‖) * (D * profile .hard w) * Real.exp ((1+‖w‖)^2)) *
        Real.exp (-(1/2:ℝ) * a ^ 2) := by
  have hp := zero_lt_one.trans_le hr
  have hB := (profile_pos .hard w).le
  unfold hardRay
  by_cases h : a ∈ Ioc ((1-t)*r) r
  · simp only [indicator_of_mem h, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (div_nonneg (norm_nonneg _) hp.le)]
    have hs : 1-a/r ∈ Icc (0 : ℝ) 2 := by
      refine ⟨sub_nonneg.mpr ((div_le_one hp).mpr h.2), ?_⟩
      linarith only [div_nonneg ha.le hp.le]
    have hv : ‖r • ω - w‖ / r ≤ 1 + ‖w‖ := by
      apply (div_le_iff₀ hp).mpr
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp, hω]
      linarith only [mul_le_mul_of_nonneg_left hr (norm_nonneg w)]
    have hF := hb _ hs (x + ((1-t)*r) • ω - a • ω) w
    refine (mul_le_mul hv hF (abs_nonneg _) (by positivity)).trans ?_
    unfold envelope
    have hG := ray_geometry _ ω w hω hy ha.le hp h.2
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hG hB) hD) (by positivity : 0 ≤ 1 + ‖w‖)).trans ?_
    exact le_of_eq (by ring)
  · rw [indicator_of_notMem h, norm_zero]
    positivity

private theorem relative_speed_limit {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r l atTop) (ω w : Vel) (hω : ‖ω‖ = 1) :
    Tendsto (fun i => ‖r i • ω - w‖ / r i) l (𝓝 1) := by
  have hw := hr.inv_tendsto_atTop.smul_const w
  have hv : Tendsto (fun i => ‖ω - (r i)⁻¹ • w‖) l (𝓝 1) := by
    simpa only [Pi.inv_apply, zero_smul, sub_zero, hω] using
      ((tendsto_const_nhds (x := ω)).sub hw).norm
  refine hv.congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
  have he : ω - (r i)⁻¹ • w = (r i)⁻¹ • (r i • ω - w) := by
    rw [smul_sub, inv_smul_smul₀ hi.ne']
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hi), div_eq_inv_mul]

/-- The fixed-w time fibre has the claimed ray limit for fixed direction ω. -/
theorem hardFibre_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : Gas} {D : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hc : ∀ x w : Vel, ContinuousAt (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) (1,x,w))
    (hb : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |f s y w| ≤ D * envelope .hard s y w)
    (hD : 0 ≤ D) {t r : ι → ℝ} {X : ι → Vel}
    (ht : ∀ᶠ i in l, t i ∈ Icc (0 : ℝ) 1) (hr : Tendsto r l atTop)
    (htr : Tendsto (fun i => (1-t i)*r i) l (𝓝 0)) (hx : Tendsto X l (𝓝 0))
    (ω w : Vel) (hω : ‖ω‖ = 1) :
    Tendsto (fun i => hardFibre f (t i) (X i) (r i • ω) w) l
      (𝓝 (∫ a in Ioi (0 : ℝ), f 1 (-(a • ω)) w)) := by
  let F := fun i => hardRay f (t i) (r i) (X i) ω w
  let C := (1+‖w‖) * (D * profile .hard w) * Real.exp ((1+‖w‖)^2)
  have hy : Tendsto (fun i => X i + ((1-t i)*r i) • ω) l (𝓝 0) := by
    simpa only [zero_smul, add_zero] using hx.add (htr.smul_const ω)
  have hm : ∀ᶠ i in l, AEStronglyMeasurable (F i) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall fun i => (hardRay_measurable hf (t i) (r i) (X i) ω w).aestronglyMeasurable
  have hbound : ∀ᶠ i in l, ∀ᵐ a ∂volume.restrict (Ioi (0 : ℝ)),
      ‖F i a‖ ≤ C * Real.exp (-(1/2:ℝ) * a ^ 2) := by
    have hnorm := hy.norm
    rw [norm_zero] at hnorm
    filter_upwards [hr.eventually (eventually_ge_atTop 1),
      hnorm.eventually (gt_mem_nhds zero_lt_one)] with i hi hi'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact ray_majorant hb hD hi (X i) ω w hω hi'.le ha
  have hlim : ∀ᵐ a ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun i => F i a) l (𝓝 (f 1 (-(a • ω)) w)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have ht' : Tendsto (fun i => 1 - a/r i) l (𝓝 1) := by
      simpa only [sub_zero] using
        ((tendsto_const_nhds (x := (1:ℝ))).sub (hr.const_div_atTop a))
    have hxy := hy.sub_const (a • ω)
    rw [zero_sub] at hxy
    have hs := (hc (-(a • ω)) w).tendsto.comp
      (ht'.prodMk_nhds (hxy.prodMk_nhds (tendsto_const_nhds (x := w))))
    have hp := (relative_speed_limit hr ω w hω).mul hs
    rw [one_mul] at hp
    refine hp.congr' ?_
    filter_upwards [htr.eventually (gt_mem_nhds (show 0 < a from ha)),
      hr.eventually (eventually_ge_atTop a)] with i h1 h2
    exact (indicator_of_mem (show a ∈ Ioc ((1-t i)*r i) (r i) from ⟨h1,h2⟩)
      (fun b => (‖r i • ω - w‖ / r i) *
        f (1-b/r i) (X i + ((1-t i)*r i) • ω - b • ω) w)).symm
  have hI := ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1/2)).const_mul C).integrableOn
    (s := Ioi (0 : ℝ))
  refine (MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    _ hm hbound hI hlim).congr' ?_
  filter_upwards [ht,hr.eventually (eventually_gt_atTop 0)] with i hi hi'
  exact (hardFibre_eq_ray f hi.1 hi.2 hi' (X i) ω w).symm

end BoltzmannBlowup
