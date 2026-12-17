module

public import Boltzmann.Angular.Regularisation
public import Mathlib.Tactic.FieldSimp

/-!
# Rescaling the regularised angular law

For the cross term (4.8) `eq:cross` in §4, compressing a jump by a factor 0 < a ≤
1 costs at most a constant times 1/a in the dissipative integral. We compare with
the antitone density given by the minimum of a power and its regularisation
plateau. A measure inequality handles arbitrary nonnegative integrands and does
not require pointwise bounds on null sets.

Main declarations
* `AngularLaw.map_μn_rescaling`
* `AngularLaw.integral_μn_rescaling`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set MeasureTheory
open scoped ENNReal

namespace AngularLaw

variable {s : ℝ}

/-- The antitone angular density comparable with the regularised one
on a fixed neighbourhood of the pole. -/
def plateau (s : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  min (r ^ (-1 - 2 * s)) ((n : ℝ) ^ (1 + 2 * s))

/-- Damping a pure power gives exactly the plateau profile. -/
theorem damping_power (s : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    r ^ (-1 - 2 * s) * damping s n r = plateau s n r := by
  rw [damping, plateau, mul_min_of_nonneg _ _ (by positivity), mul_one,
    Real.mul_rpow (by positivity) hr.le, mul_left_comm, ← Real.rpow_add hr,
    show -1 - 2 * s + (1 + 2 * s) = 0 by ring, Real.rpow_zero, mul_one]

/-- Radially decreasing comparison density at every regularisation scale. -/
theorem plateau_antitoneOn (hs : 0 ≤ s) (n : ℕ) :
    AntitoneOn (plateau s n) (Ioi 0) := by
  intro x hx y _ hxy
  exact min_le_min (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)) le_rfl

private theorem restricted_μn_eq (A : AngularLaw s true) (n : ℕ) {D : Set ℝ}
    (hD : MeasurableSet D) (hsub : D ⊆ Ioc (0 : ℝ) 1) :
    A.μn n D = ∫⁻ r in D, ENNReal.ofReal (A.density r * damping s n r) := by
  rw [A.μn_eq, withDensity_apply _ hD, Measure.restrict_restrict_of_subset hsub]
  rfl

/-- The angular comparison holds on every measurable subset of a common
interval. Both constants are independent of the regularisation. -/
theorem μn_plateau_bounds (A : AngularLaw s true) :
    ∃ r₀ ∈ Ioc (0 : ℝ) 1, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, ∀ D : Set ℝ, MeasurableSet D → D ⊆ Ioc 0 r₀ →
        ENNReal.ofReal c * (∫⁻ r in D, ENNReal.ofReal (plateau s n r)) ≤ A.μn n D ∧
        A.μn n D ≤ ENNReal.ofReal C * (∫⁻ r in D, ENNReal.ofReal (plateau s n r)) := by
  obtain ⟨r₀, hr₀, c, C, hc, hC, h⟩ := A.density_bounds
  have hr : r₀ / 2 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩
  refine ⟨r₀ / 2, hr, c, C, hc, hC, fun n D hD hsub => ?_⟩
  have hD1 := hsub.trans (Ioc_subset_Ioc_right hr.2)
  rw [restricted_μn_eq A n hD hD1,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hb := ae_restrict_of_ae_restrict_of_subset hD1 h
  have hp : ∀ᵐ r ∂volume.restrict D,
      c * plateau s n r ≤ A.density r * damping s n r ∧
      A.density r * damping s n r ≤ C * plateau s n r := by
    filter_upwards [ae_restrict_mem hD, hb] with r hr' h'
    have hmem := hsub hr'
    have hd := damping_nonneg s n hmem.1.le
    rw [← damping_power s n hmem.1, ← mul_assoc, ← mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_right (h'.2 (by linarith [hmem.2, hr₀.1])) hd,
      mul_le_mul_of_nonneg_right h'.1 hd⟩
  constructor
  · apply lintegral_mono_ae
    filter_upwards [hp] with r hr'
    rw [← ENNReal.ofReal_mul hc.le]
    exact ENNReal.ofReal_le_ofReal hr'.1
  · apply lintegral_mono_ae
    filter_upwards [hp] with r hr'
    rw [← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal hr'.2

private theorem plateau_rescale (hs : 0 ≤ s) (n : ℕ) {d a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1)
    {D : Set ℝ} (hD : MeasurableSet D) :
    ENNReal.ofReal a *
        (∫⁻ r in (fun x => a * x) ⁻¹' D ∩ Ioc 0 d, ENNReal.ofReal (plateau s n r)) ≤
      ∫⁻ r in D ∩ Ioc 0 d, ENNReal.ofReal (plateau s n r) := by
  let f : ℝ → ℝ := fun x => a * x
  have hm : Measurable f := measurable_const.mul measurable_id
  let B := f ⁻¹' D ∩ Ioc 0 d
  have hB : MeasurableSet B := (hD.preimage hm).inter measurableSet_Ioc
  have hsub : f '' B ⊆ D ∩ Ioc 0 d := by
    rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨hx, mul_pos ha.1 hx'.1, (mul_le_of_le_one_left hx'.1.le ha.2).trans hx'.2⟩
  have hd : ∀ x ∈ B, HasDerivWithinAt f a B x :=
    fun _ _ => (hasDerivAt_const_mul a).hasDerivWithinAt
  have hmono : MonotoneOn f B := fun _ _ _ _ h => mul_le_mul_of_nonneg_left h ha.1.le
  apply le_trans _ (lintegral_mono_set hsub)
  rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hB (f' := fun _ => a) hd hmono,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hB] with r hr
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
    (plateau_antitoneOn hs n (mul_pos ha.1 hr.2.1) hr.2.1
      (mul_le_of_le_one_left hr.2.1.le ha.2))) (by exact bot_le)

/-- Compression of a jump by `a` multiplies the regularised measure by at
most `K / a` on the small-angle interval in `eq:cross`. -/
theorem map_μn_rescaling (A : AngularLaw s true) :
    ∃ r₀ ∈ Ioc (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧
      ∀ n : ℕ, ∀ d : ℝ, d ≤ r₀ → ∀ a ∈ Ioc (0 : ℝ) 1,
        Measure.map (fun x => a * x) ((A.μn n).restrict (Ioc 0 d)) ≤
          ENNReal.ofReal (K / a) • (A.μn n).restrict (Ioc 0 d) := by
  obtain ⟨r₀, hr₀, c, C, hc, hC, hbounds⟩ := A.μn_plateau_bounds
  refine ⟨r₀, hr₀, C / c, by positivity, fun n d hd a ha => Measure.le_iff.mpr ?_⟩
  intro D hD
  have hm : Measurable (fun x => a * x) := measurable_const.mul measurable_id
  rw [Measure.map_apply hm hD, Measure.restrict_apply (hD.preimage hm),
    smul_apply, smul_eq_mul, Measure.restrict_apply hD]
  have hsub : Ioc 0 d ⊆ Ioc (0 : ℝ) r₀ := Ioc_subset_Ioc_right hd
  have hub := (hbounds n _ ((hD.preimage hm).inter measurableSet_Ioc)
    (inter_subset_right.trans hsub)).2
  have hlb := (hbounds n _ (hD.inter measurableSet_Ioc) (inter_subset_right.trans hsub)).1
  have he : ENNReal.ofReal C = ENNReal.ofReal (C / c / a) * (ENNReal.ofReal c * ENNReal.ofReal a) := by
    have := ha.1
    rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  apply hub.trans
  rw [he, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (plateau_rescale A.s_nonneg n (d := d) ha hD) (by exact bot_le)).trans hlb)
    (by exact bot_le)

/-- Integral form of the substitution in the second squared factor of
`eq:cross`. The original interval may be enlarged after rescaling. -/
theorem integral_μn_rescaling (A : AngularLaw s true) :
    ∃ r₀ ∈ Ioc (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧
      ∀ n : ℕ, ∀ d D : ℝ, d ≤ D → D ≤ r₀ → ∀ a ∈ Ioc (0 : ℝ) 1,
        ∀ F : ℝ → ℝ, (∀ x, 0 ≤ F x) → IntegrableOn F (Ioc 0 D) (A.μn n) →
        (∫ r in Ioc 0 d, F (a * r) ∂A.μn n) ≤
          K / a * ∫ r in Ioc 0 D, F r ∂A.μn n := by
  obtain ⟨r₀, hr₀, K, hK, hmap⟩ := A.map_μn_rescaling
  refine ⟨r₀, hr₀, K, hK, fun n d D hd hD a ha F hF hi => ?_⟩
  have h := hmap n d (hd.trans hD) a ha
  have hsub : (A.μn n).restrict (Ioc 0 d) ≤ (A.μn n).restrict (Ioc 0 D) :=
    Measure.restrict_mono (Ioc_subset_Ioc_right hd) le_rfl
  have hin := (hi.mono_set (Ioc_subset_Ioc_right hd)).smul_measure
    (ENNReal.ofReal_ne_top (r := K / a))
  have hm := (hin.mono_measure h).aestronglyMeasurable
  have ha' := ha.1
  rw [← integral_map (show Measurable (fun r : ℝ => a * r) by fun_prop).aemeasurable hm]
  refine (integral_mono_measure h (Filter.Eventually.of_forall hF) hin).trans ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (integral_mono_measure hsub
    (Filter.Eventually.of_forall hF) hi) (by positivity)

end AngularLaw
end Boltzmann
