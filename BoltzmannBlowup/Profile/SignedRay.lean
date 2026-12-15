module

public import BoltzmannBlowup.Profile.Attenuation

/-!
# Hard-sphere rays for signed inputs and a lower bound for the angular integral

In §2.7 the density integral on a half-line at time one comes from
integrating the limit of each partner velocity fibre. The envelope on
[0,2] gives absolute integrability even for signed inputs. For a
nonnegative gas continuous at the focusing slice, the integrated
loss estimate `eq:line` (2.2) gives a quantitative lower bound
for the angular factor in `eq:profile` (2.9).

Main declarations `hard_density_ray`, `attenuation_atTop_hard` and
`direction_integral_lower`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup

/-- Under the hard-sphere envelope on [0,2], the density of a signed Borel gas
at time one is integrable on each incoming half-line. The partner velocity and
ray parameter may be integrated in either order. -/
theorem hard_density_ray {f : Gas} {D : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hb : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |f s y w| ≤ D * envelope .hard s y w)
    (ω : Vel) (hω : ‖ω‖ = 1) :
    IntegrableOn (fun a : ℝ => density f 1 (-(a • ω))) (Ioi 0) ∧
    (∫ w : Vel, ∫ a in Ioi (0 : ℝ), f 1 (-(a • ω)) w) =
      ∫ a in Ioi (0 : ℝ), density f 1 (-(a • ω)) := by
  let F := fun z : Vel × ℝ => f 1 (-(z.2 • ω)) z.1
  have hm := hf.comp (show Measurable (fun z : Vel × ℝ =>
    ((1 : ℝ), -(z.2 • ω), z.1)) by fun_prop)
  have hp := (hard_profile_integrable .hard zero_lt_one).const_mul D
  have hg := (integrable_exp_neg_mul_sq zero_lt_one).integrableOn (s := Ioi (0 : ℝ))
  have hi : Integrable F ((volume : Measure Vel).prod (volume.restrict (Ioi 0))) := by
    refine (hp.mul_prod hg.integrable).mono' hm.aestronglyMeasurable ?_
    refine Eventually.of_forall fun z => ?_
    have h := hb 1 (by constructor <;> norm_num) (-(z.2 • ω)) z.1
    unfold F
    rw [Real.norm_eq_abs, mul_assoc D]
    simpa only [envelope, focusY, sub_self, zero_smul, add_zero, norm_neg, norm_smul,
      hω, mul_one, Real.norm_eq_abs, sq_abs, neg_one_mul] using h
  exact ⟨hi.integral_prod_right, (integral_prod _ hi).symm.trans (integral_prod_symm _ hi)⟩

/-- For a signed hard-sphere input continuous at each point of the focusing slice,
the attenuation along a fixed unit direction tends to the exponential of the
negative density integral on the incoming half-line. The terminal time and
position may vary with the speed. -/
theorem attenuation_atTop_hard {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : Gas} {D : ℝ}
    (hf : Measurable (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2))
    (hc : ∀ x w : Vel, ContinuousAt (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) (1, x, w))
    (hb : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y w, |f s y w| ≤ D * envelope .hard s y w)
    (hD : 0 ≤ D) {t r : ι → ℝ} {X : ι → Vel}
    (ht : ∀ᶠ i in l, t i ∈ Icc (0 : ℝ) 1) (hr : Tendsto r l atTop)
    (htr : Tendsto (fun i => (1 - t i) * r i) l (𝓝 0)) (hx : Tendsto X l (𝓝 0))
    (ω : Vel) (hω : ‖ω‖ = 1) :
    Tendsto (fun i => attenuation .hard f 0 (t i) (X i) (r i • ω)) l
      (𝓝 (Real.exp (-(∫ a in Ioi (0 : ℝ), density f 1 (-(a • ω)))))) := by
  let F := fun i => hardFibre f (t i) (X i) (r i • ω)
  let J := fun w => ∫ a in Ioi (0 : ℝ), f 1 (-(a • ω)) w
  have ht₂ := ht.mono fun _ hi => hi.2.trans (by norm_num : (1 : ℝ) ≤ 2)
  have hm : ∀ᶠ i in l, AEStronglyMeasurable (F i) volume :=
    ht₂.mono fun i hi => (hardFibre_fubini hf hb hi (X i) (r i • ω)).1.aestronglyMeasurable
  have hdom : ∀ᶠ i in l, ∀ᵐ w : Vel, ‖F i w‖ ≤
      D * Real.sqrt Real.pi * profile .hard w :=
    ht₂.mono fun i hi => hardFibre_domination hb hD hi (X i) (r i • ω)
  have hlim : ∀ᵐ w : Vel, Tendsto (fun i => F i w) l (𝓝 (J w)) :=
    Eventually.of_forall fun w => hardFibre_tendsto hf hc hb hD ht hr htr hx ω w hω
  have hk := (hard_profile_integrable .hard zero_lt_one).const_mul (D * Real.sqrt Real.pi)
  have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence _ hm hdom hk hlim
  unfold J at h
  rw [(hard_density_ray hf hb ω hω).2] at h
  refine ((Real.continuous_exp.tendsto _).comp h.neg).congr' ?_
  filter_upwards [ht₂] with i hi
  change Real.exp (-(∫ w, hardFibre f (t i) (X i) (r i • ω) w)) = _
  unfold attenuation
  rw [(hardFibre_fubini hf hb hi (X i) (r i • ω)).2]

/-- The angular integral in (2.9) is at least the ordinary area of the unit
sphere times the lower bound for the attenuation of a nonnegative gas in the
ball of radius `2 * d`. This estimate holds for every admissible kernel. -/
theorem direction_integral_lower {k : Kernel} {f : Gas} {d : ℝ}
    (hd : 0 < d) (hf : GasBall k (2 * d) f) (hc : ContinuousAtFocus f) :
    (volume : Measure Vel).toSphere.real univ * Real.exp (-(SmallData.lineConstant * (2 * d))) ≤
      attenuationArea k f := by
  let μ := (volume : Measure Vel).toSphere
  let c := Real.exp (-(SmallData.lineConstant * (2 * d)))
  have h := ray_attenuation_bounds hf hc (by positivity)
  have hi : Integrable (rayAttenuation k f) μ := by
    refine (integrable_const (1 : ℝ)).mono' (ray_attenuation_measurable hf).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ((Real.exp_pos _).le.trans (h ω).1)]
    exact (h ω).2
  refine le_trans ?_ (integral_mono (integrable_const c) hi (fun ω => (h ω).1))
  rw [integral_const, smul_eq_mul]

end BoltzmannBlowup
