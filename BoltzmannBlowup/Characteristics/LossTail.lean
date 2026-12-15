module

public import BoltzmannBlowup.Singularity.Density
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Uniform tail of the translated loss kernel

Equation (2.3), `eq:tail`. The minimum of the distances from w to 0 and
to v controls both singularities. This gives two translates of one
radial majorant, with explicit integrals independent of γ and v.

Main declarations `tailRadial_nonneg`, `tailRadial_integral` and `loss_tail`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set

namespace BoltzmannBlowup

/-- Radial majorant for the high-velocity part of the integrated loss in (2.3). -/
def tailRadial (M r : ℝ) : ℝ := 1 / (r ^ 2 * max r M ^ 2)

/-- The radial majorant is nonnegative, including at the origin. -/
theorem tailRadial_nonneg (M r : ℝ) : 0 ≤ tailRadial M r :=
  div_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem tailRadial_scalar {M : ℝ} (hM : 0 < M) :
    IntegrableOn (fun r : ℝ => r ^ 2 * tailRadial M r) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), r ^ 2 * tailRadial M r) = 2 / M := by
  let F := fun r : ℝ => r ^ 2 * tailRadial M r
  have e₁ : EqOn F (fun _ => 1 / M ^ 2) (Ioc 0 M) := by
    intro r hr
    have hp : 0 < r := hr.1
    unfold F tailRadial
    rw [max_eq_right hr.2]
    field_simp
  have e₂ : EqOn F (fun r => r ^ (-2 : ℝ)) (Ioi M) := by
    intro r hr
    have hp : 0 < r := hM.trans hr
    change F r = r ^ (-2 : ℝ)
    unfold F tailRadial
    rw [max_eq_left (le_of_lt hr), Real.rpow_neg hp.le, Real.rpow_ofNat]
    field_simp
  have h₁ : IntegrableOn F (Ioc 0 M) := by
    rw [integrableOn_congr_fun e₁ measurableSet_Ioc]
    exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have h₂ : IntegrableOn F (Ioi M) := by
    rw [integrableOn_congr_fun e₂ measurableSet_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) hM
  have hd : Disjoint (Ioc 0 M) (Ioi M) :=
    Set.disjoint_left.mpr fun _ ha hb => (not_lt_of_ge ha.2) hb
  have hu : Ioi (0 : ℝ) = Ioc 0 M ∪ Ioi M := by
    ext r
    simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun h => (le_or_gt r M).imp_left (fun hr => ⟨h,hr⟩),
      fun h => h.elim And.left hM.trans⟩
  change IntegrableOn F _ ∧ (∫ r in Ioi (0 : ℝ), F r) = _
  rw [hu, integrableOn_union, setIntegral_union hd measurableSet_Ioi h₁ h₂,
    setIntegral_congr_fun measurableSet_Ioc e₁, setIntegral_congr_fun measurableSet_Ioi e₂,
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hM.le, sub_zero,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hM,
    show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  exact ⟨⟨h₁,h₂⟩, by field_simp; ring⟩

/-- Integration of the radial majorant gives the inverse first power of the cutoff. -/
theorem tailRadial_integral {M : ℝ} (hM : 0 < M) :
    Integrable (fun w : Vel => tailRadial M ‖w‖) ∧
    (∫ w : Vel, tailRadial M ‖w‖) = 8 * Real.pi / M := by
  have hd : Module.finrank ℝ Vel = 3 := by simp [Vel]
  have hv : volume.real (Metric.ball (0 : Vel) 1) = Real.pi * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
      ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity)]
    ring
  obtain ⟨hi, he⟩ := tailRadial_scalar hM
  rw [integrable_fun_norm_addHaar (volume : Measure Vel) (f := tailRadial M),
    integral_fun_norm_addHaar (volume : Measure Vel) (tailRadial M), hd, hv]
  simp only [show 3 - 1 = (2 : ℕ) by rfl, smul_eq_mul, nsmul_eq_mul, he]
  exact ⟨hi, by push_cast; ring⟩

private theorem loss_tail_dominate (k : Kernel) (v w : Vel) {M : ℝ}
    (hMw : M ≤ bracket w) (hw : w ≠ 0) (hv : w ≠ v) :
    ‖v - w‖ ^ (k.γ - 1) * profile k w ≤ tailRadial M ‖w‖ + tailRadial M ‖w - v‖ := by
  let r := min ‖w‖ ‖w - v‖
  have hr : 0 < r := lt_min (norm_pos_iff.mpr hw) (norm_pos_iff.mpr (sub_ne_zero.mpr hv))
  have h₁ : r ≤ ‖w‖ := min_le_left _ _
  have h₂ : r ≤ ‖v - w‖ := by rw [norm_sub_rev]; exact min_le_right _ _
  have hU : r ≤ bracket w := by
    refine h₁.trans ?_
    unfold bracket
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  have hu := hr.trans_le hU
  have hmax : 0 < max r M := hr.trans_le (le_max_left _ _)
  calc
    _ ≤ r ^ (k.γ - 1) * (1 / bracket w ^ degree k) :=
      mul_le_mul (Real.rpow_le_rpow_of_nonpos hr h₂ (sub_nonpos.mpr k.le_one))
        (hard_profile_le k w) (profile_pos k w).le (Real.rpow_nonneg hr.le _)
    _ = (r ^ (k.γ + 1) / bracket w ^ (k.γ + 1)) * (1 / (r ^ 2 * bracket w ^ 2)) := by
      rw [show k.γ - 1 = k.γ + 1 - 2 by ring, Real.rpow_sub hr,
        show degree k = k.γ + 1 + 2 by unfold degree; ring, Real.rpow_add hu (k.γ + 1) 2,
        Real.rpow_ofNat, Real.rpow_ofNat]
      field_simp
    _ ≤ 1 / (r ^ 2 * bracket w ^ 2) := by
      refine mul_le_of_le_one_left (by positivity) ((div_le_one (Real.rpow_pos_of_pos hu _)).2 ?_)
      exact Real.rpow_le_rpow hr.le hU (add_nonneg k.nonneg zero_le_one)
    _ ≤ tailRadial M r :=
      one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos hr) (sq_pos_of_pos hmax))
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hmax.le (max_le hU hMw) 2) (sq_nonneg r))
    _ ≤ _ := by
      unfold r
      rcases le_total ‖w‖ ‖w - v‖ with h | h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (tailRadial_nonneg _ _)
      · rw [min_eq_right h]
        exact le_add_of_nonneg_left (tailRadial_nonneg _ _)

/-- The translated loss tail bound (2.3), uniform in both v and γ. -/
theorem loss_tail (k : Kernel) (v : Vel) {M : ℝ} (hM : 0 < M) :
    IntegrableOn (fun w : Vel => ‖v - w‖ ^ (k.γ - 1) * profile k w) {w | M ≤ bracket w} ∧
    (∫ w in {w : Vel | M ≤ bracket w}, ‖v - w‖ ^ (k.γ - 1) * profile k w) ≤
      16 * Real.pi / M := by
  let s := {w : Vel | M ≤ bracket w}
  let F := fun w : Vel => ‖v - w‖ ^ (k.γ - 1) * profile k w
  let G := fun w : Vel => tailRadial M ‖w‖
  let H := fun w : Vel => G w + G (w - v)
  have hs : MeasurableSet s := by
    unfold s bracket
    exact measurableSet_le measurable_const (by fun_prop)
  have hm : Measurable F := by unfold F profile bracket; fun_prop
  have hF (w : Vel) : 0 ≤ F w :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (profile_pos k w).le
  have hH (w : Vel) : 0 ≤ H w := add_nonneg (tailRadial_nonneg _ _) (tailRadial_nonneg _ _)
  have hdom : F ≤ᵐ[volume.restrict s] H := by
    rw [EventuallyLE, ae_restrict_iff' hs]
    filter_upwards [volume.ae_ne (0 : Vel), volume.ae_ne v] with w hw hv
    exact fun h => loss_tail_dominate k v w h hw hv
  obtain ⟨hi, he⟩ := tailRadial_integral hM
  have hI : Integrable H := hi.add (hi.comp_sub_right v)
  have him : Integrable H (volume.restrict s) := hI.integrableOn
  have hiF : IntegrableOn F s := by
    refine him.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hdom] with w hw
    rwa [Real.norm_eq_abs, abs_of_nonneg (hF w)]
  refine ⟨hiF, (integral_mono_ae hiF him hdom).trans ?_⟩
  refine (setIntegral_le_integral hI (Eventually.of_forall hH)).trans ?_
  unfold H
  rw [integral_add hi (hi.comp_sub_right v), integral_sub_right_eq_self G v]
  unfold G
  rw [he]
  exact le_of_eq (by ring)

end BoltzmannBlowup
