module

public import BoltzmannBlowup.Fluid.LerayEntropy.Compact
public import BoltzmannBlowup.Fluid.Expansion.Moments

/-!
# Weak local compactness of the density fluctuations

For Remark 4, `sec:conclude`, the expansion (2.22) of GSR consists
of the weakly convergent square-root term and a quadratic error that
vanishes strongly. `Convergence.density` gives weak convergence on
bounded time intervals and compact spatial sets, with all velocities.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

variable {C ε U : ℝ} {e : ℕ → ℝ} {F : ℕ → Gas} {G h : Gas} {q : Rate}
  {K : Set Vel}

/-- The number density fluctuation with the Maxwellian weight included. -/
def deviation (ε : ℝ) (G : Gas) : Gas := fun t x v => (G t x v - M v)/ε

/-- The linear term in the weak limit of number density fluctuations. -/
def linearPart (h : Gas) : Gas := fun t x v => 2 * sqrtM v * h t x v

/-- Expansion at every point of nonnegative density. -/
theorem deviation_eq (hε : 0 < ε) {t : ℝ} {x v : Vel} (hp : 0 ≤ G t x v) :
    deviation ε G t x v = linearPart (fluct ε G) t x v + ε * fluct ε G t x v ^ 2 := by
  unfold deviation linearPart fluct
  field_simp
  linarith only [Real.sq_sqrt hp,sqrtM_sq v]

/-- Measure for weak local convergence in time and position, with
no truncation of the velocity. -/
abbrev localMeasure (U : ℝ) (K : Set Vel) : Measure (Space Vel) :=
  (volume.restrict (Icc 0 U)).prod ((volume.restrict K).prod volume)

/-- Spatial localisation is restriction by a cylinder. -/
theorem local_eq (U : ℝ) (K : Set Vel) :
    localMeasure U K = (window volume U).restrict (univ ×ˢ K ×ˢ univ) := by
  rw [window,← Measure.prod_restrict,Measure.restrict_univ,
    ← Measure.restrict_prod_eq_prod_univ]

/-- The local measure is dominated by the phase measure. -/
theorem local_le (U : ℝ) (K : Set Vel) : localMeasure U K ≤ window volume U := by
  rw [local_eq]
  exact Measure.restrict_le_self

/-- The full sequence is unweighted weakly square integrable locally. -/
theorem Convergence.local_phase (hc : Convergence e F h q) (hU : 0 ≤ U)
    (hK : IsCompact K) :
    Weak (localMeasure U K) (fun n => flatten (fluct (e n) (F n))) (flatten h) := by
  rw [local_eq]
  exact (hc.phase _ hU).restrict
    (MeasurableSet.univ.prod (hK.measurableSet.prod MeasurableSet.univ))

/-- Nonnegativity on the full spacetime window, from the slice condition. -/
theorem slab_nonneg (h : Renormalized ε 0 U G) :
    0 ≤ᵐ[window volume U] flatten G := by
  obtain ⟨H,hm,he⟩ := h.joint
  have hh : 0 ≤ᵐ[window volume U] flatten H := by
    refine (Measure.ae_prod_iff_ae_ae
      (measurableSet_le measurable_const (show Measurable (flatten H) from hm))).mpr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa only [flatten,he _ ht] using! h.nonnegative _ ht
  filter_upwards [hh, Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Icc)] with z hz ht
  simpa only [flatten,he _ ht] using hz

/-- The Maxwellian square root supplies the velocity integrability. -/
theorem sqrtM_local (hK : IsCompact K) (U : ℝ) :
    MemLp (fun z => sqrtM z.2.2) 2 (localMeasure U K) := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  exact (Expansion.memLp_sqrtM.comp_snd (volume.restrict K)).comp_snd _

/-- Local L¹ integrability of the linear term. -/
theorem linear_integrable (hK : IsCompact K)
    (hh : MemLp (flatten h) 2 (localMeasure U K)) :
    Integrable (flatten (linearPart h)) (localMeasure U K) :=
  ((sqrtM_local hK U).const_mul 2).integrable_mul hh

/-- The local difference between the full and linear fluctuations is
absolutely integrable and converges to zero in norm. -/
theorem Family.density_error (ha : Family e F C) (n : ℕ) (hU : 0 ≤ U) (K : Set Vel) :
    let d := flatten (deviation (e n) (F n)) - flatten (linearPart (fluct (e n) (F n)))
    Integrable d (localMeasure U K) ∧
    (∫ z, ‖d z‖ ∂localMeasure U K) ≤ e n * (U*C) := by
  intro d
  let u := flatten (fluct (e n) (F n))
  have hd : d =ᵐ[window volume U] fun z => e n * u z ^ 2 := by
    filter_upwards [slab_nonneg (ha.solution n U hU)] with z hz
    exact sub_eq_of_eq_add' (deviation_eq (G := F n) (t := z.1) (x := z.2.1) (v := z.2.2)
      (ha.positive n) hz)
  obtain ⟨hi,he⟩ := ha.fluct_window n hU
  have hh : Integrable d (window volume U) :=
    (hi.integrable_sq.const_mul _).congr hd.symm
  refine ⟨hh.mono_measure (local_le U K), ?_⟩
  rw [local_eq]
  refine (setIntegral_le_integral hh.norm (ae_of_all _ fun _ => norm_nonneg _)).trans ?_
  have hr : (fun z => ‖d z‖) =ᵐ[window volume U] fun z => e n * u z ^ 2 := by
    filter_upwards [hd] with z hz
    rw [hz,Real.norm_of_nonneg (mul_nonneg (ha.positive _).le (sq_nonneg _))]
  rw [integral_congr_ae hr,integral_const_mul]
  exact mul_le_mul_of_nonneg_left he (ha.positive _).le

/-- Every linear term converges against locally bounded tests. -/
theorem Convergence.linear (hc : Convergence e F h q) (hU : 0 ≤ U) (hK : IsCompact K)
    {ψ : Space Vel → ℝ} {B : ℝ} (hm : AEStronglyMeasurable ψ (localMeasure U K))
    (hb : ∀ᵐ z ∂localMeasure U K, |ψ z| ≤ B) :
    Tendsto (fun n => ∫ z, flatten (linearPart (fluct (e n) (F n))) z * ψ z
      ∂localMeasure U K) atTop (𝓝 (∫ z, flatten (linearPart h) z * ψ z ∂localMeasure U K)) := by
  let w (z : Space Vel) := 2 * sqrtM z.2.2 * ψ z
  have hi : MemLp w 2 (localMeasure U K) := by
    have hs := (sqrtM_local hK U).const_mul 2
    refine hs.of_le_mul (c := B) (hs.aestronglyMeasurable.mul hm) ?_
    filter_upwards [hb] with z hz
    unfold w
    rw [norm_mul,mul_comm B]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  have he (g : Gas) (z : Space Vel) :
      flatten (linearPart g) z * ψ z = flatten g z * w z := by
    unfold flatten linearPart w
    ring
  simp_rw [he]
  exact (hc.local_phase hU hK).test w hi

/-- Local integrability on bounded space-time sets with unrestricted velocities. -/
theorem Family.deviation_integrable (ha : Family e F C) (n : ℕ) (hU : 0 ≤ U)
    (hK : IsCompact K) : Integrable (flatten (deviation (e n) (F n))) (localMeasure U K) := by
  have hi := (ha.density_error n hU K).1.add (linear_integrable hK
    ((ha.fluct_window n hU).1.mono_measure (local_le U K)))
  rwa [sub_add_cancel] at hi

/-- GSR Proposition 2.3(c) in the weak L¹ formulation, testing in all
velocities on every bounded time interval and compact set of positions. -/
theorem Convergence.density (hc : Convergence e F h q) (ha : Family e F C)
    (hU : 0 ≤ U) (hK : IsCompact K) {ψ : Space Vel → ℝ} {B : ℝ}
    (hm : AEStronglyMeasurable ψ (localMeasure U K))
    (hb : ∀ᵐ z ∂localMeasure U K, |ψ z| ≤ B) :
    Tendsto (fun n => ∫ z, flatten (deviation (e n) (F n)) z * ψ z ∂localMeasure U K)
      atTop (𝓝 (∫ z, flatten (linearPart h) z * ψ z ∂localMeasure U K)) := by
  let d (n : ℕ) := flatten (deviation (e n) (F n)) -
    flatten (linearPart (fluct (e n) (F n)))
  have hb' : ∀ᵐ z ∂localMeasure U K, ‖ψ z‖ ≤ |B| :=
    hb.mono fun z hz => hz.trans (le_abs_self _)
  have h₁ (n : ℕ) : Integrable (fun z => d n z * ψ z) (localMeasure U K) :=
    (ha.density_error n hU K).1.mul_bdd hm hb'
  have h₂ : Tendsto (fun n => ∫ z, d n z * ψ z ∂localMeasure U K) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => e n * (U*C) * |B|) (fun n => ?_) ?_
    · obtain ⟨hi,he⟩ := ha.density_error n hU K
      refine (norm_integral_le_integral_norm _).trans
        ((integral_mono_ae (h₁ n).norm (hi.norm.mul_const |B|) ?_).trans ?_)
      · filter_upwards [hb'] with z hz
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
      · rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right he (abs_nonneg _)
    · simpa using (ha.small.mul_const (U*C)).mul_const |B|
  have h₃ := (hc.linear hU hK hm hb).add h₂
  rw [add_zero] at h₃
  refine h₃.congr' (Eventually.of_forall fun n => ?_)
  have hi := linear_integrable hK ((hc.local_phase hU hK).seq n)
  rw [← integral_add (hi.mul_bdd hm hb') (h₁ n)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [d,Pi.sub_apply]
  ring

end BoltzmannBlowup.Fluid.LerayEntropy
