module

public import Boltzmann.Angular.Regularisation
public import Boltzmann.Angular.Tail
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Angular limits and positive mass

The approximation used in §4 coincides with the limiting law away from
zero as soon as the regularisation parameter is large enough. This gives
dominated convergence for varying integrands and a fixed positive-mass
interval for the positivity argument in §5.

Section 5 (`sec:limit`). See `AngularLaw.positive_interval` and `AngularLaw.μn_lower`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.AngularLaw
open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {s : ℝ} {N : Bool} (L : AngularLaw s N)

/-- Above a fixed positive angle, damping ceases at a finite index. -/
theorem damping_eq_one {s a : ℝ} (hs : 0 ≤ s) (ha : 0 < a) {n : ℕ}
    (hn : 1 / a ≤ n) {r : ℝ} (hr : a ≤ r) : damping s n r = 1 := by
  have h := ((div_le_iff₀ ha).mp hn).trans (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg n))
  exact min_eq_left (Real.one_le_rpow h (by linarith))

/-- Every positive angle is eventually undamped. -/
theorem eventually_damping_eq_one {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, damping s n r = 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / r))]
    with n hn using damping_eq_one hs hr hn le_rfl

/-- Dominated convergence for a sequence of azimuthal averages integrated
against the regularised angular measures, also along subsequences. -/
theorem tendsto_integral_μn {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} [l.IsCountablyGenerated] {n : ι → ℕ} (hn : Tendsto n l atTop)
    {F : ι → ℝ → E} {f : ℝ → E} (b : ℝ → ℝ)
    (hmeas : ∀ᶠ i in l, AEStronglyMeasurable (F i) L.μ)
    (hb : ∀ᶠ i in l, ∀ᵐ r ∂L.μ, ‖F i r‖ ≤ b r) (hi : Integrable b L.μ)
    (hlim : ∀ᵐ r ∂L.μ, Tendsto (fun i => F i r) l (𝓝 (f r))) :
    Tendsto (fun i => ∫ r, F i r ∂L.μn (n i)) l (𝓝 (∫ r, f r ∂L.μ)) := by
  cases N with
  | false =>
    simp only [μn, ite_eq_right Bool.false_ne_true]
    exact tendsto_integral_filter_of_dominated_convergence b hmeas hb hi hlim
  | true =>
    simp only [μn, ite_true, integral_withDensity_eq_integral_toReal_smul
      (measurable_damping s _).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply tendsto_integral_filter_of_dominated_convergence b _ _ hi
    · filter_upwards [L.ae_mem, hlim] with r hr h
      apply h.congr'
      filter_upwards [hn.eventually (eventually_damping_eq_one L.s_nonneg hr.1)] with i hi'
      rw [hi', ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
    · filter_upwards [hmeas] with i hi'
      exact (measurable_damping s (n i)).ennreal_ofReal.ennreal_toReal.aestronglyMeasurable.smul hi'
    · filter_upwards [hb] with i h
      filter_upwards [L.ae_mem, h] with r hr h'
      rw [norm_smul, ENNReal.toReal_ofReal (damping_nonneg s _ hr.1.le),
        Real.norm_of_nonneg (damping_nonneg s _ hr.1.le)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)).trans h'

/-- Basic hard truncation used in the definition of the collision integral. -/
theorem tendsto_integral_restrict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hi : Integrable f L.μ) :
    Tendsto (fun h : ℝ => ∫ r in Icc h 1, f r ∂L.μ) (𝓝[>] 0) (𝓝 (∫ r, f r ∂L.μ)) := by
  simp only [← integral_indicator measurableSet_Icc]
  apply tendsto_integral_filter_of_dominated_convergence (fun r => ‖f r‖) _ _ hi.norm
  · filter_upwards [L.ae_mem] with r hr
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr.1)] with h hh
    exact (indicator_of_mem (show r ∈ Icc h 1 from ⟨le_of_lt hh, hr.2⟩) f).symm
  · exact Eventually.of_forall fun h => hi.aestronglyMeasurable.indicator measurableSet_Icc
  · exact Eventually.of_forall fun h => Eventually.of_forall fun r =>
      norm_indicator_le_norm_self _ _

/-- There is a positive-mass interval separated from the grazing pole. -/
theorem positive_interval : ∃ a ∈ Ioc (0 : ℝ) 1, 0 < L.μ (Icc a 1) := by
  obtain ⟨c, hc, h⟩ := L.tail_lower
  obtain ⟨R, hR, h'⟩ := ((eventually_gt_atTop (1 : ℝ)).and h).exists
  have hr := zero_lt_one.trans hR
  have hpos := lt_of_lt_of_le (mul_pos hc (slowWeight_pos s N hr.le)) h'
  exact ⟨1 / R, ⟨by positivity, (div_le_one hr).mpr hR.le⟩,
    ENNReal.toReal_pos_iff.mp hpos |>.1⟩

/-- On a fixed interval off zero all regularised laws starting at n = 1
keep a positive fraction of the angular mass. -/
theorem μn_lower {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (n : ℕ) (hn : 1 ≤ n) :
    ENNReal.ofReal (a ^ (1 + 2 * s)) * L.μ (Icc a 1) ≤ L.μn n (Icc a 1) := by
  have hs : 0 ≤ 1 + 2 * s := by linarith [L.s_nonneg]
  have h1 := Real.rpow_le_one ha.1.le ha.2 hs
  cases N with
  | false =>
    rw [μn, ite_eq_right Bool.false_ne_true]
    exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr h1)
  | true =>
    rw [μn, ite_eq_left rfl, withDensity_apply _ measurableSet_Icc, ← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    apply ENNReal.ofReal_le_ofReal
    refine le_min h1 (Real.rpow_le_rpow ha.1.le ?_ hs)
    exact hr.1.trans (le_mul_of_one_le_left (ha.1.le.trans hr.1) (by exact_mod_cast hn))

end Boltzmann.AngularLaw
