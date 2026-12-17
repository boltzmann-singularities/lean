module

public import BoltzmannSoft.Data.RadialLimits
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The two radial integral tests after the datum

Section 1.2 after (1.2), `eq:datum`. Substitution by the logarithm
gives the exact model criterion `radial_model_iff` and the value
`radial_model_integral` in the convergent case. Applied to the two
leading coefficients in `Data.RadialLimits`, the same criterion gives
`free_frequency_ray_diverges` and `datum_energy_ray_integrable`
for each unit direction. Both start at the displayed radius 2.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Real

namespace BoltzmannSoft

private theorem radial_model_change {R : ℝ} (hR : 1 < R) (q : ℝ) :
    EqOn (fun u => exp u • (1 / (exp u * log (exp u) ^ q)))
      (fun u : ℝ => u ^ (-q)) (Ioi (log R)) := by
  intro u hu
  have hu' : 0 < u := (Real.log_pos hR).trans hu
  dsimp only
  rw [Real.log_exp,smul_eq_mul,Real.rpow_neg hu'.le,one_div,mul_inv,
    mul_inv_cancel_left₀ (Real.exp_pos u).ne']

/-- The radial model 1/(r (log r)^q) is integrable at infinity
exactly for exponents strictly greater than one. -/
theorem radial_model_iff {R : ℝ} (hR : 1 < R) (q : ℝ) :
    IntegrableOn (fun r => 1 / (r * log r ^ q)) (Ioi R) ↔ 1 < q := by
  have he := integrableOn_comp_exp_Ioi (fun r => 1 / (r * log r ^ q)) (log R)
  rw [Real.exp_log (zero_lt_one.trans hR)] at he
  rw [← he,integrableOn_congr_fun (radial_model_change hR q) measurableSet_Ioi,
    integrableOn_Ioi_rpow_iff (Real.log_pos hR)]
  exact neg_lt_neg_iff

/-- Exact integral of the convergent model. -/
theorem radial_model_integral {R q : ℝ} (hR : 1 < R) (hq : 1 < q) :
    (∫ r in Ioi R, 1 / (r * log r ^ q)) = (log R) ^ (1-q) / (q-1) := by
  have he := integral_comp_exp_Ioi (fun r => 1 / (r * log r ^ q)) (log R)
  rw [Real.exp_log (zero_lt_one.trans hR)] at he
  rw [← he,setIntegral_congr_fun measurableSet_Ioi (radial_model_change hR q),
    integral_Ioi_rpow_of_lt (neg_lt_neg hq) (Real.log_pos hR),
    show -q + 1 = 1 - q by ring,show q-1 = -(1-q) by ring,div_neg,neg_div]

/-- The contrasting exponents in the two displayed model integrals of §1.2. -/
theorem radial_model_tests :
    ¬ IntegrableOn (fun r => 1 / (r * log r ^ (9/10 : ℝ))) (Ioi 2) ∧
    IntegrableOn (fun r => 1 / (r * log r ^ ((9/10 : ℝ) + 3 * (1/24)))) (Ioi 2) := by
  rw [radial_model_iff (by norm_num : (1:ℝ) < 2),radial_model_iff (by norm_num : (1:ℝ) < 2)]
  norm_num

/-- A nonzero positive leading coefficient transfers the exact
integrability criterion from the model to the given radial integrand. -/
theorem radial_integrable_iff {f : ℝ → ℝ} {q c : ℝ} (hc : 0 < c)
    (hf : ContinuousOn f (Ici 2))
    (h : Tendsto (fun r => f r * (r * log r ^ q)) atTop (𝓝 c)) :
    IntegrableOn f (Ioi 2) ↔ 1 < q := by
  let H := fun r => 1 / (r * log r ^ q)
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((eventually_ge_atTop (2:ℝ)).and
    (h.eventually (Ioo_mem_nhds (by linarith : c/2 < c) (by linarith : c < 2*c))))
  have h₂ : 2 ≤ M := (hM M le_rfl).1
  have hr (r : ℝ) (hr : M < r) : 0 < r * log r ^ q := by
    have hu : 1 < r := by linarith
    exact mul_pos (zero_lt_one.trans hu) (Real.rpow_pos_of_pos (Real.log_pos hu) _)
  have hl (r : ℝ) (hr' : M < r) : H r ≤ (2/c) * f r := by
    rw [show H r = 1 / (r * log r ^ q) from rfl,div_le_iff₀ (hr r hr'),mul_assoc,
      div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith only [(hM r hr'.le).2.1]
  have hu (r : ℝ) (hr' : M < r) : f r ≤ 2*c * H r := by
    rw [show H r = 1 / (r * log r ^ q) from rfl,← mul_div_assoc,mul_one,
      le_div_iff₀ (hr r hr')]
    exact (hM r hr'.le).2.2.le
  have hHm : Measurable H := by unfold H; fun_prop
  have hsub : Ioi M ⊆ Ici (2:ℝ) := fun _ hr => h₂.trans (mem_Ioi.mp hr).le
  rw [← radial_model_iff (by linarith : 1 < M) q]
  constructor
  · intro hi
    refine (((hi.mono_set (Ioi_subset_Ioi h₂)).integrable).const_mul (2/c)).mono'
      hHm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr'
    exact (Real.norm_of_nonneg (one_div_pos.mpr (hr _ hr')).le).le.trans (hl _ hr')
  · intro hi
    have ht : IntegrableOn f (Ioi M) := by
      refine (hi.integrable.const_mul (2*c)).mono'
        ((hf.mono hsub).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr'
      have hp : 0 ≤ f r := nonneg_of_mul_nonneg_left
        (le_trans (by positivity : 0 ≤ c/2) (hM r (mem_Ioi.mp hr').le).2.1.le) (hr _ hr')
      exact (Real.norm_of_nonneg hp).le.trans (hu _ hr')
    have hb : IntegrableOn f (Icc 2 M) := (hf.mono Icc_subset_Ici_self).integrableOn_Icc
    apply (hb.union ht).mono_set
    intro r hr'
    exact (le_or_gt r M).imp (fun h => ⟨(mem_Ioi.mp hr').le,h⟩) (fun h => h)

/-- On each unit ray, the free frequency at the focus has divergent
radial integral, including the radial Jacobian. -/
theorem free_frequency_ray_diverges (k : Kernel) {d : ℝ} (hd : 0 < d)
    {ω : Vel} (hω : ‖ω‖ = 1) :
    ¬ IntegrableOn (fun r : ℝ => r ^ 2 * r ^ k.γ * free k d 1 0 (r • ω)) (Ioi 2) := by
  have hc : ContinuousOn (fun r : ℝ => r ^ 2 * r ^ k.γ * free k d 1 0 (r • ω)) (Ici 2) := by
    simp_rw [free_at_one]
    have hp := (profile_contDiff k).continuous
    have hw : ContinuousOn (fun r : ℝ => r ^ k.γ) (Ici 2) :=
      continuousOn_id.rpow_const (fun r hr => Or.inl (show r ≠ 0 by linarith [mem_Ici.mp hr]))
    exact ((continuousOn_id.pow 2).mul hw).mul
      (continuousOn_const.mul (hp.comp (show Continuous (fun r : ℝ => r • ω) by fun_prop)).continuousOn)
  rw [radial_integrable_iff hd hc (free_frequency_radial_limit k d ω hω)]
  norm_num

/-- On each unit ray, the analogous kinetic energy integrand has
a finite integral at infinity. -/
theorem datum_energy_ray_integrable (k : Kernel) {d : ℝ} (hd : 0 < d)
    {ω : Vel} (hω : ‖ω‖ = 1) :
    IntegrableOn (fun r : ℝ => r ^ 2 * r ^ 2 * (∫ x, datum k d x (r • ω))) (Ioi 2) := by
  have hc : Continuous (fun r : ℝ => r ^ 2 * r ^ 2 * (∫ x, datum k d x (r • ω))) := by
    simp_rw [datum_spatial_integral]
    have hp := (profile_contDiff k).continuous
    have hw := (width_contDiff k).continuous
    fun_prop (disch := first | intro x; positivity | positivity)
  rw [radial_integrable_iff (by positivity : 0 < d * π ^ (3 / 2 : ℝ))
    hc.continuousOn (datum_energy_radial_limit k d ω hω)]
  norm_num

end BoltzmannSoft
