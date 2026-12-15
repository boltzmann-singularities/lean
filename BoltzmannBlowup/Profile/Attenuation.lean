module

public import BoltzmannBlowup.Profile.FastLoss
public import BoltzmannBlowup.Profile.HardRay
public import BoltzmannBlowup.Singularity.Density
public import BoltzmannBlowup.Mild.WeightedIteration
public import BoltzmannBlowup.Profile.Radial

/-!
# Attenuation on high-speed rays

Section 2.7, before `eq:profile` (2.9). At γ = 1 the time integral at
each partner velocity is dominated by a multiple of B(U), so we can
use dominated convergence a second time in place of truncation.
`ray_attenuation_limit` gives both cases for fixed γ, including the
density integral on a half-line at γ = 1. The resulting angular
integral is finite and strictly positive.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup

/-- Continuity of the representative at the focusing time, including
at positions away from the origin. -/
def ContinuousAtFocus (f : Gas) : Prop :=
  ∀ x w : Vel, ContinuousAt (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) (1, x, w)

/-- A(ω) in §2.7 for either exponent regime. -/
def rayAttenuation (k : Kernel) (f : Gas) (ω : Ray) : ℝ :=
  if k.γ = 1 then Real.exp (-(∫ a in Ioi (0 : ℝ), density f 1 (-(a • ω.val)))) else 1

/-- Integral with respect to ordinary surface area, as in (2.9). -/
def attenuationArea (k : Kernel) (f : Gas) : ℝ :=
  ∫ ω : Ray, rayAttenuation k f ω ∂(volume : Measure Vel).toSphere

private theorem focus_ray_integrable {D : ℝ} {f : Gas} (hf : GasBall .hard D f)
    (ω : Ray) :
    Integrable (fun p : Vel × ℝ => f 1 (-(p.2 • ω.val)) p.1)
      ((volume : Measure Vel).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hm := hf.1.comp
    (show Measurable (fun p : Vel × ℝ => ((1 : ℝ), -(p.2 • ω.val), p.1)) by fun_prop)
  have hB := (hard_profile_integrable .hard (by norm_num [Kernel.hard])).const_mul D
  have hg : IntegrableOn (fun a : ℝ => Real.exp (-(a ^ 2))) (Ioi (0 : ℝ)) := by
    simpa only [neg_mul, one_mul] using
      (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)).integrableOn
        (s := Ioi (0 : ℝ))
  refine (hB.mul_prod hg).mono' hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  obtain ⟨hn, h⟩ := hf.2 1 (-(p.2 • ω.val)) p.1
  have hω : ‖ω.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using ω.property
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  simpa only [envelope, focusY, sub_self, zero_smul, add_zero, norm_neg, norm_smul,
    Real.norm_eq_abs, hω, mul_one, sq_abs, mul_assoc] using h

/-- The limiting density along a half-line has a finite integral. -/
theorem focus_density_ray_integrable {D : ℝ} {f : Gas} (hf : GasBall .hard D f)
    (ω : Ray) :
    IntegrableOn (fun a : ℝ => density f 1 (-(a • ω.val))) (Ioi (0 : ℝ)) :=
  (focus_ray_integrable hf ω).integral_prod_right

private theorem hard_ray_attenuation_limit {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {f : Gas} {D : ℝ}
    (hf : GasBall .hard D f) (hc : ContinuousAtFocus f) (hD : 0 ≤ D)
    {t r : ι → ℝ} {X : ι → Vel}
    (ht : ∀ᶠ i in l, t i ∈ Icc (0 : ℝ) 1) (hr : Tendsto r l atTop)
    (htr : Tendsto (fun i => (1 - t i) * r i) l (𝓝 0)) (hx : Tendsto X l (𝓝 0))
    (ω : Ray) :
    Tendsto (fun i => attenuation .hard f 0 (t i) (X i) (r i • ω.val)) l
      (𝓝 (Real.exp (-(∫ a in Ioi (0 : ℝ), density f 1 (-(a • ω.val)))))) := by
  have hω : ‖ω.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using ω.property
  have hb (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 2) (y w : Vel) :
      |f s y w| ≤ D * envelope .hard s y w := by
    rw [abs_of_nonneg (hf.2 s y w).1]
    exact (hf.2 s y w).2
  have hl : Tendsto (fun i => ∫ w, hardFibre f (t i) (X i) (r i • ω.val) w) l
      (𝓝 (∫ w, ∫ a in Ioi (0 : ℝ), f 1 (-(a • ω.val)) w)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun w => D * Real.sqrt Real.pi * profile .hard w) ?_ ?_
      ((hard_profile_integrable .hard (by norm_num [Kernel.hard])).const_mul _)
      (ae_of_all _ fun w => hardFibre_tendsto hf.1 hc hb hD ht hr htr hx ω.val w hω)
    · filter_upwards [ht] with i hi
      exact (hardFibre_fubini hf.1 hb (hi.2.trans (by norm_num)) (X i)
        (r i • ω.val)).1.aestronglyMeasurable
    · filter_upwards [ht] with i hi
      exact hardFibre_domination hb hD (hi.2.trans (by norm_num)) (X i) (r i • ω.val)
  have he := (integral_prod _ (focus_ray_integrable hf ω)).symm.trans
    (integral_prod_symm _ (focus_ray_integrable hf ω))
  change (∫ w, ∫ a in Ioi (0 : ℝ), f 1 (-(a • ω.val)) w) =
    ∫ a in Ioi (0 : ℝ), density f 1 (-(a • ω.val)) at he
  rw [he] at hl
  refine ((Real.continuous_exp.tendsto _).comp hl.neg).congr' ?_
  filter_upwards [ht] with i hi
  have h := (hardFibre_fubini hf.1 hb (hi.2.trans (by norm_num)) (X i) (r i • ω.val)).2
  simp only [Function.comp_apply, attenuation, h]

/-- The high-speed limit is taken for a fixed kernel. Time and position
may both depend on the radius. -/
theorem ray_attenuation_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {k : Kernel} {f : Gas} {D : ℝ} (hf : GasBall k D f) (hc : ContinuousAtFocus f)
    (hD : 0 ≤ D) {t r : ι → ℝ} {X : ι → Vel}
    (ht : ∀ᶠ i in l, t i ∈ Icc (0 : ℝ) 1) (hr : Tendsto r l atTop)
    (htr : Tendsto (fun i => (1 - t i) * r i) l (𝓝 0)) (hx : Tendsto X l (𝓝 0))
    (ω : Ray) :
    Tendsto (fun i => attenuation k f 0 (t i) (X i) (r i • ω.val)) l
      (𝓝 (rayAttenuation k f ω)) := by
  unfold rayAttenuation
  by_cases he : k.γ = 1
  · rw [ite_eq_left he]
    have hk : k = Kernel.hard := by
      cases k
      simp only [Kernel.mk.injEq, Kernel.hard]
      exact he
    subst k
    exact hard_ray_attenuation_limit hf hc hD ht hr htr hx ω
  rw [ite_eq_right he]
  refine attenuation_atTop_of_lt_one k (lt_of_le_of_ne k.le_one he) hf.1
    (fun s _ y w => (hf.2 s y w).1) ?_ hD (Eventually.of_forall fun _ => le_rfl)
    (ht.mono fun _ h => h.2.trans (by norm_num)) ?_
  · intro s _ y w
    rw [abs_of_nonneg (hf.2 s y w).1]
    exact (hf.2 s y w).2
  · have hω : ‖ω.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using ω.property
    refine hr.congr' ?_
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hi, hω, mul_one]

/-- Uniform two-sided bounds on A obtained from the integrated loss. -/
theorem ray_attenuation_bounds {k : Kernel} {f : Gas} {D : ℝ}
    (hf : GasBall k D f) (hc : ContinuousAtFocus f) (hD : 0 ≤ D) (ω : Ray) :
    Real.exp (-(SmallData.lineConstant * D)) ≤ rayAttenuation k f ω ∧
      rayAttenuation k f ω ≤ 1 := by
  have h := ray_attenuation_limit hf hc hD (l := atTop) (t := fun _ : ℝ => 1)
    (r := id) (X := fun _ => 0) (Eventually.of_forall fun _ => ⟨zero_le_one, le_rfl⟩)
    tendsto_id (by simp) tendsto_const_nhds ω
  constructor
  · refine ge_of_tendsto h (Eventually.of_forall fun r =>
      attenuation_lower k hf.1 ?_ hD le_rfl (by norm_num) 0 (r • ω.val))
    intro s _ y w
    rw [abs_of_nonneg (hf.2 s y w).1]
    exact (hf.2 s y w).2
  · exact le_of_tendsto h (Eventually.of_forall fun r => attenuation_le_one k
      (fun s _ y w => (hf.2 s y w).1) le_rfl (by norm_num) 0 (r • ω.val))

/-- Borel measurability in direction of the attenuation function. -/
theorem ray_attenuation_measurable {k : Kernel} {f : Gas} {D : ℝ} (hf : GasBall k D f) :
    Measurable (rayAttenuation k f) := by
  have hm := hf.1.comp (show Measurable (fun p : (Ray × ℝ) × Vel =>
    ((1 : ℝ), -(p.1.2 • p.1.1.val), p.2)) by fun_prop)
  have hρ := hm.stronglyMeasurable.integral_prod_right' (ν := volume)
  have hr := hρ.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
  change Measurable (fun ω => rayAttenuation k f ω)
  by_cases he : k.γ = 1
  · simp only [rayAttenuation, ite_eq_left he, density]
    exact hr.measurable.neg.exp
  · simp only [rayAttenuation, ite_eq_right he]
    exact measurable_const

/-- The integral of A over the sphere is strictly positive. -/
theorem attenuation_area_pos {k : Kernel} {f : Gas} {D : ℝ}
    (hf : GasBall k D f) (hc : ContinuousAtFocus f) (hD : 0 ≤ D) :
    0 < attenuationArea k f := by
  let μ := (volume : Measure Vel).toSphere
  let : NeZero μ := ⟨(volume : Measure Vel).toSphere_ne_zero⟩
  have h := ray_attenuation_bounds hf hc hD
  have hi : Integrable (rayAttenuation k f) μ := by
    refine (integrable_const (1:ℝ)).mono' (ray_attenuation_measurable hf).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ((Real.exp_pos _).le.trans (h ω).1)]
    exact (h ω).2
  have hpos : 0 < ∫ _ : Ray, Real.exp (-(SmallData.lineConstant * D)) ∂μ := by
    rw [integral_const, smul_eq_mul]
    exact mul_pos measureReal_univ_pos (Real.exp_pos _)
  exact hpos.trans_le (integral_mono (integrable_const _) hi fun ω => (h ω).1)

end BoltzmannBlowup
