module

public import BoltzmannBlowup.Criterion.Consequences
public import BoltzmannBlowup.Data.Entropy
public import BoltzmannBlowup.Mild.FiniteMoment

/-!
# Examples and finite limits in Remark 3

For `rem:schwartz`, §1.2 and §2.9, the weighted bound (1.5),
`eq:moment`, gives finite limits of both quantities in (1.3),
`eq:sing`, for data with any extra power of velocity decay.
The profiles `logTailDatum` have the prescribed spatial maximum.
They realise every compatible logarithmic exponent, including the
endpoint one and the regimes on both sides of it.

Main declarations `AdmissibleDatum.origin_limits_of_extra_power`,
`exists_admissible_logTail_iff`, `logTailDatum_criterion` and
`logTailDatum_origin_limits`. The complementary conclusion
`logTailDatum_breakdown_iff` includes the derivative limit at the endpoint.
The comparison in `narrowing_spaceSup` and `narrowing_energy` explains
how the narrowing in (1.2), `eq:datum`, restores finite kinetic energy
while leaving the divergent supremum moment unchanged.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set Real
open scoped ENNReal

namespace BoltzmannBlowup

variable {k : Kernel} {d b : ℝ} {g : Vel → Vel → ℝ} {f : Gas}

/-- Finite left limits of both quantities in (1.3), with absolute convergence
of the collision integrals and the ordinary derivative at the focus. -/
structure FiniteOriginLimits (k : Kernel) (f : Gas) : Prop where
  /-- Absolute convergence of the gain at the origin. -/
  gain_integrable : Integrable (gainTerm k (f 1 0) (f 1 0) 0) collisionMeasure
  /-- Absolute convergence of the frequency at the origin. -/
  frequency_integrable : Integrable (fun w => speed k w * f 1 0 w)
  /-- The equation at time one on the stationary characteristic. -/
  derivative : HasDerivAt (fun t => f t 0 0) (collisionRhs k f 1 0 0) 1
  /-- The first quantity in (1.3) converges to its finite value at time one. -/
  frequency_limit : Tendsto (frequency k f) (𝓝[<] 1) (𝓝 (frequency k f 1))
  /-- The second quantity in (1.3) converges to the derivative at time one. -/
  derivative_limit : Tendsto (deriv (fun t => f t 0 0)) (𝓝[<] 1) (𝓝 (collisionRhs k f 1 0 0))

/-- Each singular limit in (1.3) is excluded individually. -/
theorem FiniteOriginLimits.not_singular (h : FiniteOriginLimits k f) :
    ¬ Tendsto (frequency k f) (𝓝[<] 1) atTop ∧
    ¬ Tendsto (deriv (fun t => f t 0 0)) (𝓝[<] (1 : ℝ)) atBot :=
  ⟨not_tendsto_atTop_of_tendsto_nhds h.frequency_limit,
    not_tendsto_atBot_of_tendsto_nhds h.derivative_limit⟩

/-- A finite right side in (1.5) gives both finite limits at the focus. -/
theorem AdmissibleDatum.origin_limits_of_supMoment (hg : AdmissibleDatum k d g)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) (hM : supMoment k (spaceSup g) < ⊤) :
    FiniteOriginLimits k (solutionFor k g) := by
  let f := solutionFor k g
  have hf := hg.solution hd hs
  have hc := hf.continuousOn hg hd hs
  have hm := future_supMoment_lt_top (hg.supMoment_le hd hs) hM
  have hν : ContinuousOn (frequency k f) (Ici 0) := by
    simpa only [loss_origin] using
      hf.1.loss_continuous_path hc hm (X := fun _ => 0) continuous_const 0
  have hQ : ContinuousOn (fun t => collisionRhs k f t 0 0) (Ici 0) := by
    simpa only [smul_zero, add_zero] using hf.1.collision_continuous_of_moment hc hm 0 0
  have he (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 2) :
      HasDerivAt (fun s => f s 0 0) (collisionRhs k f t 0 0) t := by
    have h := hf.derivWithin_of_moment hc hm (show t ∈ Icc (0 : ℝ) 2 from ⟨ht.1.le, ht.2.le⟩) 0 0
    simpa only [smul_zero, add_zero] using h.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨hf.1.gain_integrable 1 0 0, (hg.frequency_of_supMoment hd hs hM zero_le_one).1,
    he 1 ⟨zero_lt_one, one_lt_two⟩, (hν.continuousAt (Ici_mem_nhds zero_lt_one)).continuousWithinAt,
    ?_⟩
  have hlim := (hQ.continuousAt (Ici_mem_nhds zero_lt_one)).tendsto
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  exact (he t ⟨ht.1, ht.2.trans one_lt_two⟩).deriv.symm

/-- Every extra power of uniform velocity decay gives finite limits of the
frequency and of the time derivative in (1.3). -/
theorem AdmissibleDatum.origin_limits_of_extra_power (hg : AdmissibleDatum k d g)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold) {η C : ℝ} (hη : 0 < η) (hC : 0 ≤ C)
    (h : ∀ x v, g x v ≤ C / bracket v ^ (degree k + η)) :
    FiniteOriginLimits k (solutionFor k g) :=
  hg.origin_limits_of_supMoment hd hs (supMoment_lt_top_of_extra_power k hη hC h)

/-- Initial profiles with an adjustable logarithmic exponent in Remark 3. -/
def logTailDatum (k : Kernel) (d b : ℝ) (x v : Vel) : ℝ :=
  d * logTail k b v * Real.exp (-‖x + v‖ ^ 2)

/-- The value on the focusing line is exactly the prescribed tail. -/
theorem logTailDatum_peak (k : Kernel) (d b : ℝ) (v : Vel) :
    logTailDatum k d b (-v) v = d * logTail k b v := by
  simp [logTailDatum]

private theorem tail_positive (k : Kernel) (b : ℝ) (v : Vel) : 0 < logTail k b v := by
  have hv := bracket_pos v
  have hl := profile_log_pos v
  unfold logTail
  positivity

/-- At each velocity the peak occurs at the required spatial point. -/
theorem logTailDatum_max (k : Kernel) (hd : 0 ≤ d) (b : ℝ) (x v : Vel) :
    logTailDatum k d b x v ≤ logTailDatum k d b (-v) v := by
  rw [logTailDatum_peak]
  exact mul_le_of_le_one_right (mul_nonneg hd (tail_positive k b v).le)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))

/-- The logarithmic comparison holds on the full velocity space. -/
theorem logTailDatum_comparable (k : Kernel) (hd : 0 < d) (b : ℝ) :
    LogTailComparable k (logTailDatum k d b) b :=
  ⟨d, d, 0, hd, hd, fun v _ => ⟨(logTailDatum_peak k d b v).ge, (logTailDatum_peak k d b v).le⟩⟩

/-- Every logarithmic exponent at least q = 9/10 gives an admissible profile. -/
theorem admissible_logTailDatum (k : Kernel) (hd : 0 ≤ d) (hb : 9 / 10 ≤ b) :
    AdmissibleDatum k d (logTailDatum k d b) := by
  have hB : Continuous (logTail k b) :=
    continuous_const.div (powers_contDiff (degree k) b).continuous fun v =>
      (mul_pos (Real.rpow_pos_of_pos (bracket_pos v) _)
        (Real.rpow_pos_of_pos (profile_log_pos v) _)).ne'
  constructor
  · unfold logTailDatum
    fun_prop
  intro x v
  refine ⟨mul_nonneg (mul_nonneg hd (tail_positive k b v).le) (exp_pos _).le, ?_⟩
  have h₁ : 1 ≤ log (exp 1 + bracket v) := by
    simpa only [log_exp] using log_le_log (exp_pos 1)
      (le_add_of_nonneg_right (bracket_pos v).le)
  have hle : logTail k b v ≤ profile k v := by
    have hv := bracket_pos v
    have hl := profile_log_pos v
    unfold logTail profile
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h₁ hb) (by positivity))
  simp only [logTailDatum, envelope, focusY, sub_zero, one_smul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hd) (exp_pos _).le

/-- The upper envelope of Remark 3 excludes exponents below q, even if
the comparison is imposed only at large velocities on the focusing line. -/
theorem AdmissibleDatum.logTail_exponent_ge (hg : AdmissibleDatum k d g)
    (hc : LogTailComparable k g b) : 9 / 10 ≤ b := by
  obtain ⟨c, _, A, hc, _, h⟩ := hc
  by_contra! hb
  have hV : Tendsto bracket (Bornology.cobounded Vel) atTop :=
    tendsto_atTop_mono (fun _ => Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one))
      tendsto_norm_cobounded_atTop
  have he : Tendsto (fun v : Vel => exp 1 + bracket v) (Bornology.cobounded Vel) atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (exp_pos _).le) hV
  have ht : Tendsto (fun v : Vel => log (exp 1 + bracket v) ^ (9 / 10 - b))
      (Bornology.cobounded Vel) atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hb)).comp (tendsto_log_atTop.comp he)
  obtain ⟨v, hv, hlarge⟩ := ((tendsto_norm_cobounded_atTop.eventually_ge_atTop A).and
    (ht.eventually (eventually_gt_atTop (d / c)))).exists
  have hh : g (-v) v ≤ d * profile k v := by
    simpa [envelope, focusY] using (hg.bound (-v) v).2
  have hr : logTail k b v = log (exp 1 + bracket v) ^ (9 / 10 - b) * profile k v := by
    have hL := profile_log_pos v
    have hB := bracket_pos v
    rw [Real.rpow_sub hL, logTail, profile]
    field_simp
  have hle := (h v hv).1.trans hh
  rw [hr, ← mul_assoc] at hle
  have hlt := (div_lt_iff₀ hc).mp hlarge
  rw [mul_comm] at hlt
  exact hlt.not_ge ((mul_le_mul_iff_left₀ (profile_pos k v)).mp hle)

/-- The focusing comparison is nonempty exactly for b ≥ 9/10.
In particular it occurs below, at and above the threshold b = 1. -/
theorem exists_admissible_logTail_iff (k : Kernel) (hd : 0 < d) (b : ℝ) :
    (∃ g, AdmissibleDatum k d g ∧ (∀ x v, g x v ≤ g (-v) v) ∧ LogTailComparable k g b) ↔
      9 / 10 ≤ b := by
  constructor
  · rintro ⟨g, hg, _, hc⟩
    exact hg.logTail_exponent_ge hc
  · exact fun hb => ⟨logTailDatum k d b, admissible_logTailDatum k hd.le hb,
      logTailDatum_max k hd.le b, logTailDatum_comparable k hd b⟩

/-- On these examples both the initial moment and the limiting frequency
diverge precisely at and below the endpoint one. -/
theorem logTailDatum_criterion (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    (hb : 9 / 10 ≤ b) :
    (supMoment k (spaceSup (logTailDatum k d b)) = ⊤ ↔ b ≤ 1) ∧
    (Tendsto (frequency k (solutionFor k (logTailDatum k d b))) (𝓝[<] 1) atTop ↔ b ≤ 1) := by
  have hg := admissible_logTailDatum k hd.le hb
  have hmax := logTailDatum_max k hd.le b
  have h := supMoment_eq_top_iff_logTail k (g := logTailDatum k d b) hg.continuous
    (fun x v => (hg.bound x v).1) hmax (logTailDatum_comparable k hd b)
  exact ⟨h, (hg.frequency_atTop_iff_supMoment hd hs hmax).trans h⟩

/-- Above the threshold both quantities converge to finite values despite
the absence of any extra algebraic power in the velocity tail. -/
theorem logTailDatum_origin_limits (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    (hb : 1 < b) : FiniteOriginLimits k (solutionFor k (logTailDatum k d b)) := by
  have hb' : 9 / 10 ≤ b := (by norm_num : (9 : ℝ) / 10 ≤ 1).trans hb.le
  refine (admissible_logTailDatum k hd.le hb').origin_limits_of_supMoment hd hs ?_
  exact lt_top_iff_ne_top.mpr fun h => hb.not_ge ((logTailDatum_criterion k hd hs hb').1.mp h)

private theorem positive_solution_deriv_before (hf : IsPositiveSolution k d g f)
    (hc : FutureContinuous f) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => f s 0 0) (gain k f f t 0 0 - f t 0 0 * frequency k f t) t := by
  let H := fun s => collisionRhs k f s 0 0
  have hi : IntegrableOn H (Icc (0 : ℝ) 1) := by
    simpa only [H, collisionRhs, flight, smul_zero, sub_zero, Pi.sub_def] using
      (hf.1.gain_line_integrable_on 1 1 0 0).sub (hf.1.loss_product_integrable_on 1 1 0 0)
  have hm : StronglyMeasurableAtFilter H (𝓝 t) volume :=
    ⟨_, Icc_mem_nhds ht.1 ht.2, hi.aestronglyMeasurable⟩
  have hH : ContinuousAt H t := by
    have hC : ContinuousTo 1 f := (show ContinuousOn _ _ from hc).mono
      (fun _ h => ⟨h.1, mem_univ _⟩)
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hI : ∀ᶠ s in 𝓝 t, s ∈ Icc (0 : ℝ) 1 := Icc_mem_nhds ht.1 ht.2
    have h₀ : Tendsto (fun _ : ℝ => (0 : Vel)) (𝓝 t) (𝓝 0) := tendsto_const_nhds
    exact (hf.1.gain_tendsto hC ht' ht.2.ne tendsto_id hI h₀ h₀).sub
      ((hC.tendsto ht' tendsto_id hI h₀ h₀).mul
        (hf.1.loss_tendsto hC ht' ht.2.ne tendsto_id hI h₀ h₀))
  have hi' : IntervalIntegrable H volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le).mpr
      (hi.mono_set (Icc_subset_Icc le_rfl ht.2.le))
  have he : HasDerivAt (fun s => f s 0 0) (H t) t := by
    refine ((intervalIntegral.integral_hasDerivAt_right hi' hm hH).const_add
      (g 0 0)).congr_of_eventuallyEq ?_
    filter_upwards [Ici_mem_nhds ht.1] with s hs
    rw [intervalIntegral.integral_of_le hs, ← integral_Icc_eq_integral_Ioc]
    simpa only [H, collisionRhs, smul_zero, add_zero] using hf.equation_initial hs 0 0
  simpa only [H, collisionRhs, loss_origin] using he

/-- For this strictly positive family the full singularity (1.3) occurs
exactly at and below the logarithmic threshold. -/
theorem logTailDatum_breakdown_iff (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    (hb : 9 / 10 ≤ b) : PointwiseBreakdown k (solutionFor k (logTailDatum k d b)) ↔ b ≤ 1 := by
  have hν := (logTailDatum_criterion k hd hs hb).2
  refine ⟨fun h => hν.mp h.1, fun hb' => ⟨hν.mpr hb', ?_⟩⟩
  let f := solutionFor k (logTailDatum k d b)
  have hg := admissible_logTailDatum k hd.le hb
  have hf := hg.solution hd hs
  have hc := hf.continuousOn hg hd hs
  have h₀ : 0 < f 1 0 0 := by
    refine lt_of_lt_of_le ?_ (hf.bounds hg zero_le_one 0 0).1
    unfold logTailDatum
    exact mul_pos (exp_pos _) (mul_pos (mul_pos hd (tail_positive k b _)) (exp_pos _))
  have ht : Tendsto (fun t => f t 0 0) (𝓝[<] 1) (𝓝 (f 1 0 0)) :=
    ((hc.path (X := fun _ => 0) continuous_const 0).continuousAt
      (Ici_mem_nhds zero_lt_one)).continuousWithinAt
  have hloss := ht.pos_mul_atTop h₀ (hν.mpr hb')
  let C := 2 * d * (2 * d) * (12 * bracket 0 * ∫ w : Vel, 1 / bracket w ^ 4)
  refine tendsto_atBot.mpr fun M => ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hloss.eventually (eventually_ge_atTop (C - M))]
    with t htime hlarge
  rw [(positive_solution_deriv_before hf hc htime).deriv]
  exact (sub_le_sub_right (hf.1.gain_bound t 0 0) _).trans (sub_le_comm.mp hlarge)

/-- Narrowing the Gaussian as in (1.2) preserves the spatial supremum
at each velocity, so the integrands in the right side of (1.5) agree. -/
theorem narrowing_spaceSup (k : Kernel) (hd : 0 ≤ d) :
    spaceSup (datum k d) = spaceSup (logTailDatum k d (9 / 10)) := by
  funext v
  have hpeak : logTailDatum k d (9 / 10) (-v) v = d * profile k v :=
    logTailDatum_peak k d (9 / 10) v
  apply le_antisymm
  · refine iSup_le fun x => le_trans ?_ (le_spaceSup _ (-v) v)
    exact ENNReal.ofReal_le_ofReal (((datum_spatial_max k hd v).2 ⟨x, rfl⟩).trans_eq hpeak.symm)
  · obtain ⟨x, hx⟩ := (datum_spatial_max k hd v).1
    refine iSup_le fun y => le_trans ?_ (le_spaceSup _ x v)
    exact ENNReal.ofReal_le_ofReal ((logTailDatum_max k hd _ y v).trans_eq (hpeak.trans hx.symm))

/-- Both initial supremum moments are infinite, at every positive amplitude. -/
theorem narrowing_supMoment (k : Kernel) (hd : 0 < d) :
    supMoment k (spaceSup (datum k d)) = ⊤ ∧
      supMoment k (spaceSup (logTailDatum k d (9 / 10))) = ⊤ := by
  rw [narrowing_spaceSup k hd.le, and_self]
  have hg := admissible_logTailDatum k hd.le (le_refl (9 / 10 : ℝ))
  exact (supMoment_eq_top_iff_logTail k (g := logTailDatum k d (9 / 10)) hg.continuous
    (fun x v => (hg.bound x v).1) (logTailDatum_max k hd.le _)
    (logTailDatum_comparable k hd _)).mpr (by norm_num)

/-- Narrowing restores finite energy. For comparison, the broader Gaussian
with the very same peak at x = −v has infinite kinetic energy. -/
theorem narrowing_energy (k : Kernel) (hd : 0 < d) :
    Integrable (fun z : Vel × Vel => ‖z.2‖ ^ 2 * datum k d z.1 z.2) (volume.prod volume) ∧
      (∫⁻ z : Vel × Vel, ENNReal.ofReal (‖z.2‖ ^ 2 * logTailDatum k d (9 / 10) z.1 z.2)
        ∂volume.prod volume) = ⊤ := by
  let g := logTailDatum k d (9 / 10)
  have hg := admissible_logTailDatum k hd.le (le_refl (9 / 10 : ℝ))
  have hm : Continuous (fun z : Vel × Vel => ‖z.2‖ ^ 2 * g z.1 z.2) :=
    (continuous_snd.norm.pow 2).mul hg.continuous
  refine ⟨(initial_integrals k hd).2.1, ?_⟩
  by_contra h
  have hi := (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (ae_of_all _ fun z => mul_nonneg (sq_nonneg _) (hg.bound z.1 z.2).1)).mp h
  let C := d * (π / 1) ^ (Module.finrank ℝ Vel / 2 : ℝ)
  have hC : 0 < C := by unfold C; positivity
  have he (v : Vel) : (∫ x, ‖v‖ ^ 2 * g x v) = C * (‖v‖ ^ 2 * profile k v) := by
    have hG := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Vel)
      (by norm_num : (0 : ℝ) < 1)
    simp only [neg_mul, one_mul] at hG
    unfold g logTailDatum
    rw [integral_const_mul, integral_const_mul,
      integral_add_right_eq_self (fun x : Vel => exp (-‖x‖ ^ 2)) v, hG]
    change ‖v‖ ^ 2 * (d * profile k v * _) = _
    unfold C
    ring
  obtain ⟨c, hc, hl⟩ := shell_lower k
  refine not_integrable_of_shell_lower (mul_pos hC hc) ?_ hi.integral_prod_right
  intro n v hv hv'
  rw [he, mul_assoc, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((hl n v hv hv').trans
    (mul_le_mul_of_nonneg_right ?_ (profile_pos k v).le)) hC.le
  have h₁ := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hv
  simpa only [speed, Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le h₁
    (k.le_one.trans (by norm_num : (1 : ℝ) ≤ 2))

end BoltzmannBlowup
