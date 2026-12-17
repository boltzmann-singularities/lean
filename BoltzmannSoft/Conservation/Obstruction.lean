module

public import BoltzmannSoft.Conservation.LongTime
public import BoltzmannSoft.Comparison.ExtendedData
public import BoltzmannSoft.Data.Analytic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The large-times obstruction

In the large-times remark for (1.1), `eq:be`, a ball of partner
velocities of radius 1/t gives a lower bound proportional to t^(−3−γ).
The tail integral diverges when γ ≤ −2. This rules out a finite
essential supremum of integrated frequency for a global solution
with datum (1.2), `eq:datum`. It leaves open other continuation methods.

Main declarations `loss_large_time_lower` and `large_time_obstruction`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal

namespace BoltzmannSoft

private theorem compact_pair_lower {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {F : E × E → ℝ} (hf : Continuous F) (hp : ∀ z, 0 < F z) :
    ∃ c : ℝ, 0 < c ∧ ∀ x w : E, ‖x‖ ≤ 2 → ‖w‖ ≤ 2 → c ≤ F (x,w) := by
  let K : Set E := closedBall (0 : E) 2
  have hc : IsCompact K := isCompact_closedBall _ _
  have h0 : (0 : E) ∈ K := mem_closedBall_self zero_le_two
  obtain ⟨z,_,hz⟩ := (hc.prod hc).exists_isMinOn ⟨(0,0),h0,h0⟩ hf.continuousOn
  refine ⟨F z,hp z,fun x w hx hw => hz ?_⟩
  exact ⟨mem_closedBall_iff_norm.mpr (by rwa [sub_zero]),
    mem_closedBall_iff_norm.mpr (by rwa [sub_zero])⟩

private theorem datum_compact_lower (k : Kernel) :
    ∃ c : ℝ, 0 < c ∧ ∀ {d : ℝ}, 0 < d → ∀ x w : Vel, ‖x‖ ≤ 2 → ‖w‖ ≤ 2 →
      d * c ≤ datum k d x w := by
  obtain ⟨c,hc,h⟩ := compact_pair_lower (datum_smooth k 1).continuous
    (fun z => datum_pos zero_lt_one k z.1 z.2)
  refine ⟨c,hc,?_⟩
  intro d hd x w hx hw
  refine le_trans (mul_le_mul_of_nonneg_left (h x w hx hw) hd.le) (le_of_eq ?_)
  change d * datum k 1 x w = datum k d x w
  rw [datum, datum, one_mul, ← mul_assoc]

private theorem small_partner {y v w : Vel} {t : ℝ}
    (hy : ‖y‖ ≤ 1) (hv : ‖v‖ ≤ 1) (ht : 2 ≤ t) (hw : w ∈ ball v t⁻¹) :
    ‖y + t • v - t • w‖ ≤ 2 ∧ ‖w‖ ≤ 2 := by
  have ht' : 0 < t := lt_of_lt_of_le zero_lt_two ht
  have hw' := (mem_ball_iff_norm.mp hw).le
  constructor
  · rw [show y + t • v - t • w = y + t • (v - w) by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg ht'.le, norm_sub_rev]
    have h := mul_le_mul_of_nonneg_left hw' ht'.le
    rw [mul_inv_cancel₀ ht'.ne'] at h
    linarith
  · have h := norm_add_le (w - v) v
    rw [sub_add_cancel] at h
    linarith [inv_le_one_of_one_le₀ (show 1 ≤ t by linarith)]

/-- The lower bound for the extended velocity integral. It applies
even if the frequency is infinite, since the comparison is against
a measurable function supported on a small ball. -/
theorem extendedFrequency_large_time_lower (k : Kernel) :
    ∃ a : ℝ, 0 < a ∧ ∀ {d : ℝ}, 0 < d → ∀ {C t : ℝ} {y v : Vel} {f : Gas},
      ‖y‖ ≤ 1 → ‖v‖ ≤ 1 → 2 ≤ t →
      (∀ᵐ w : Vel, Real.exp (-C) * datum k d (y + t • v - t • w) w ≤ f t (y + t • v) w) →
      ENNReal.ofReal (a * d * Real.exp (-C) * t ^ (-3 - k.γ)) ≤
        extendedFrequency k f t (y + t • v) v := by
  obtain ⟨c,hc,hc'⟩ := datum_compact_lower k
  refine ⟨Real.pi * 4 / 3 * c,by positivity,?_⟩
  intro d hd C t y v f hy hv ht hb
  have ht' : 0 < t := lt_of_lt_of_le zero_lt_two ht
  let H := fun w : Vel => ‖v - w‖ ^ k.γ * f t (y + t • v) w
  let b := (t⁻¹) ^ k.γ * (Real.exp (-C) * (d * c))
  have hs : ENNReal.ofReal (∫ w in ball v t⁻¹, b) ≤
      extendedFrequency k f t (y + t • v) v := by
    have hi : IntegrableOn (fun _ : Vel => b) (ball v t⁻¹) :=
      integrableOn_const measure_ball_lt_top.ne
    have hn : 0 ≤ b := by unfold b; positivity
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => hn)]
    refine le_trans ?_ (setLIntegral_le_lintegral (ball v t⁻¹)
      (fun w => ENNReal.ofReal (H w)))
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae hb,ae_restrict_of_ae (volume.ae_ne v)] with w hw he hw'
    obtain ⟨h1,h2⟩ := small_partner hy hv ht hw
    have hp : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw'.symm)
    have hu : ‖v - w‖ ≤ t⁻¹ := by rw [norm_sub_rev]; exact (mem_ball_iff_norm.mp hw).le
    refine ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hp hu k.nonpos)
      ((mul_le_mul_of_nonneg_left (hc' hd _ _ h1 h2) (Real.exp_pos _).le).trans he)
      (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
  refine le_trans (le_of_eq (congrArg ENNReal.ofReal ?_)) hs
  rw [setIntegral_const, smul_eq_mul, Measure.real, EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (inv_nonneg.mpr ht'.le),
    ENNReal.toReal_ofReal (by positivity), sub_eq_add_neg, Real.rpow_add ht',
    Real.rpow_neg ht'.le, Real.rpow_neg ht'.le]
  unfold b
  rw [Real.inv_rpow ht'.le]
  norm_num [Real.rpow_ofNat]
  ring

/-- The partner velocities with `‖w-v‖ < 1/t` contribute at least
a positive multiple of `d * exp(-C) * t^(-3-γ)`. The constant here
depends only on the shape of the datum. -/
theorem loss_large_time_lower (k : Kernel) :
    ∃ a : ℝ, 0 < a ∧ ∀ {d : ℝ}, 0 < d → ∀ {C t : ℝ} {y v : Vel} {f : Gas},
      ‖y‖ ≤ 1 → ‖v‖ ≤ 1 → 2 ≤ t →
      Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * f t (y + t • v) w) →
      (∀ᵐ w : Vel, Real.exp (-C) * datum k d (y + t • v - t • w) w ≤ f t (y + t • v) w) →
      a * d * Real.exp (-C) * t ^ (-3 - k.γ) ≤ loss k f t (y + t • v) v := by
  obtain ⟨a,ha,h⟩ := extendedFrequency_large_time_lower k
  refine ⟨a,ha,?_⟩
  intro d hd C t y v f hy hv ht hi hb
  let H := fun w : Vel => ‖v - w‖ ^ k.γ * f t (y + t • v) w
  have hn : 0 ≤ᵐ[volume] H := by
    filter_upwards [hb] with w hw
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      ((mul_nonneg (Real.exp_pos _).le (datum_pos hd k _ _).le).trans hw)
  have hp := h hd hy hv ht hb
  unfold extendedFrequency at hp
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hn)] at hp
  exact hp

/-- The power-law lower bound has divergent integral at infinity
precisely in the range relevant to the large-times obstruction. -/
theorem infinite_exposure_of_lower {k : Kernel} {F : ℝ → ℝ≥0∞} {a : ℝ}
    (hk : k.γ ≤ -2) (ha : 0 < a)
    (hb : ∀ᵐ t ∂volume.restrict (Ioi (2 : ℝ)),
      ENNReal.ofReal (a * t ^ (-3 - k.γ)) ≤ F t) :
    (∫⁻ t in Ici (0 : ℝ), F t) = ⊤ := by
  by_contra h
  have hsub : Ioi (2 : ℝ) ⊆ Ici 0 := fun _ ht => zero_le_two.trans (le_of_lt ht)
  let H := fun t : ℝ => a * t ^ (-3 - k.γ)
  have he : (∫⁻ t in Ioi (2 : ℝ), ENNReal.ofReal (H t)) ≤ ∫⁻ t in Ici (0 : ℝ), F t :=
    (lintegral_mono_ae hb).trans (lintegral_mono_set hsub)
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (2 : ℝ))] H := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg ha.le (Real.rpow_nonneg (hsub ht) _)
  have hi : IntegrableOn H (Ioi 2) :=
    (lintegral_ofReal_ne_top_iff_integrable (by unfold H; fun_prop) hn).mp
      (ne_top_of_le_ne_top h he)
  have hj := hi.integrable.const_mul a⁻¹
  simp only [H, inv_mul_cancel_left₀ ha.ne'] at hj
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := 2) (s := -3 - k.γ)
    (by linarith) hj

/-- A global essential upper bound is impossible if it would imply
divergence on almost every line in a product of unit balls. -/
theorem essSup_top_of_exposure {E : Vel × Vel → ℝ≥0∞}
    (hdiv : ∀ C : ℝ, 0 ≤ C → (∀ᵐ z ∂volume.prod volume, E z ≤ ENNReal.ofReal C) →
      ∀ᵐ z ∂volume.prod volume, ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 → E z = ⊤) :
    essSup E (volume.prod volume) = ⊤ := by
  by_contra h
  let C := (essSup E (volume.prod volume)).toReal
  have hb : ∀ᵐ z ∂volume.prod volume, E z ≤ ENNReal.ofReal C := by
    unfold C
    rw [ENNReal.ofReal_toReal h]
    exact ENNReal.ae_le_essSup _
  have hp := hdiv C ENNReal.toReal_nonneg hb
  let K := ball (0 : Vel) 1
  have hK : (volume.prod volume) (K ×ˢ K) ≠ 0 := by
    rw [Measure.prod_prod]
    exact mul_ne_zero (measure_ball_pos volume _ zero_lt_one).ne'
      (measure_ball_pos volume _ zero_lt_one).ne'
  obtain ⟨z,hz,hb',hp'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hK
    (ae_restrict_of_ae (hb.and hp))
  have hz' : ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1 := by
    simp only [K,mem_prod,mem_ball,dist_zero_right] at hz
    exact ⟨hz.1.le,hz.2.le⟩
  exact (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb') (hp' hz'.1 hz'.2)

/-- The obstruction in the large-times remark. No global nonnegative
mild solution with the given datum admits a finite essential supremum
of the integrated frequency for γ ≤ −2. -/
theorem large_time_obstruction {k : Kernel} {d : ℝ} {f : Gas}
    (hk : k.γ ≤ -2) (hd : 0 < d) (hf : GlobalNonnegativeMild k d f) :
    essSup (lineExposure k f) (volume.prod volume) = ⊤ := by
  refine essSup_top_of_exposure ?_
  intro C hC hb
  filter_upwards [hf.partners hC hb] with z hp hy hv
  obtain ⟨a,ha,ha'⟩ := loss_large_time_lower k
  have hsub : Ioi (2 : ℝ) ⊆ Ici 0 := fun _ ht => zero_le_two.trans (le_of_lt ht)
  refine infinite_exposure_of_lower (a := a * d * Real.exp (-C)) hk (by positivity) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hp,ae_restrict_mem measurableSet_Ioi]
    with t h' ht
  exact ENNReal.ofReal_le_ofReal (ha' hd hy hv (le_of_lt ht) h'.1 h'.2)

end BoltzmannSoft
