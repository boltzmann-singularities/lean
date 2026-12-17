module

public import Landau.Threshold.Datum
public import Landau.Diffusion.Geometry

/-!
# Velocity weights and the divergent free coefficient

Section 1.3 observes that no velocity power strictly larger than two
is bounded on the initial family. We prove this for the essential
supremum, including the converse for all powers at most two. The
argument applies to arbitrary data with a divergent free tail, by
integrating the explicit power bound. We also express the divergence
in §1.1 directly as the integral of the trace of the Coulomb kernel
against free transport at the focusing point.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Real
open scoped ENNReal
namespace Landau.Threshold

/-- The essential supremum of the velocity-weighted density on the full
phase space, allowing the value infinity. -/
def velocitySup (m : ℝ) (F : Phase → ℝ) : ℝ≥0∞ :=
  essSup (fun q : Phase => ENNReal.ofReal (bracket q.2 ^ m) * ‖F q‖ₑ) volume

variable {ε m : ℝ}

/-- A velocity weight of order m controls the section norms for almost
all exterior velocities. -/
theorem velocitySup_bound (hm : 0 ≤ m) (F : Phase → ℝ) :
    ∀ᵐ v ∂volume.restrict (exterior 1),
      sectionSup F v ≤ ENNReal.ofReal (‖v‖ ^ (-m)) * velocitySup m F := by
  have h : ∀ᵐ q : Phase, ENNReal.ofReal (bracket q.1 ^ m) * ‖F q.swap‖ₑ ≤ velocitySup m F :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (ENNReal.ae_le_essSup (fun q : Phase => ENNReal.ofReal (bracket q.2 ^ m) * ‖F q‖ₑ))
  filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod h),
    self_mem_ae_restrict (measurableSet_exterior 1)] with v hv hv'
  have hp : 0 < ‖v‖ := zero_lt_one.trans hv'
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [hv] with x hx
  have hw : ENNReal.ofReal (‖v‖ ^ m) * ‖F (x, v)‖ₑ ≤ velocitySup m F :=
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow hp.le (norm_le_bracket v) hm)) _).trans hx
  have hu := mul_le_mul_right hw (ENNReal.ofReal (‖v‖ ^ (-m)))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hu
  exact hu

/-- Integrate the velocity power. The factor 4π/(m−2) displays the
critical exponent of the Coulomb weight. -/
theorem freeTail_velocitySup (hm : 2 < m) (F : Phase → ℝ) :
    freeTail F ≤ ENNReal.ofReal (4 * π / (m - 2)) * velocitySup m F := by
  obtain ⟨hi, he⟩ := exterior_rpow (show -1 - m < -3 by linarith) zero_lt_one
  rw [show -(-1 - m) - 3 = m - 2 by ring, Real.one_rpow, mul_one] at he
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi.integrable
    (ae_of_all _ fun v => Real.rpow_nonneg (norm_nonneg v) _),
    ← lintegral_mul_const _ (measurable_norm.pow_const _).ennreal_ofReal]
  refine lintegral_mono_ae ?_
  filter_upwards [velocitySup_bound (by linarith : 0 ≤ m) F,
    self_mem_ae_restrict (measurableSet_exterior 1)] with v hv hv'
  have hp : 0 < ‖v‖ := zero_lt_one.trans hv'
  have h := mul_le_mul_right hv (ENNReal.ofReal (‖v‖⁻¹))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_neg_one,
    ← Real.rpow_add hp, ← sub_eq_add_neg] at h
  simpa only [Real.rpow_neg_one] using h

/-- Every exponent at most two admits a pointwise bound on the initial data. -/
theorem weighted_input_le (hε : 0 < ε) (hm : m ≤ 2) (x v : Vel) :
    bracket v ^ m * datum ε x v ≤ ε := by
  have hb := bracket_pos v
  have hd := one_le_L hb.le
  have hu : bracket v ^ m ≤ bracket v ^ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (one_le_bracket v) hm).trans_eq (Real.rpow_two _)
  have hp := (datum_spatial_max hε.le v).2 (show datum ε x v ∈
    range (fun x : Vel => datum ε x v) from ⟨x, rfl⟩)
  refine (mul_le_mul hu hp (datum_pos hε x v).le (sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  refine mul_le_of_le_one_right hε.le ?_
  rw [B, ← mul_div_assoc, mul_one, div_le_iff₀ (by have := L_pos hb.le; positivity), one_mul]
  exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow hd (by norm_num))

/-- The exact velocity-weight range in §1.3. This rules out an essential
bound as well as a pointwise bound when m > 2. -/
theorem input_velocitySup_iff (hε : 0 < ε) (m : ℝ) :
    velocitySup m (input ε) < ⊤ ↔ m ≤ 2 := by
  constructor
  · intro h
    by_contra! hm
    have hle := freeTail_velocitySup hm (input ε)
    rw [freeTail_input hε] at hle
    exact (not_lt_of_ge hle) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)
  · intro hm
    refine lt_of_le_of_lt (essSup_le_of_ae_le (ENNReal.ofReal ε) ?_) ENNReal.ofReal_lt_top
    refine ae_of_all _ fun q => ?_
    change ENNReal.ofReal (bracket q.2 ^ m) * ‖datum ε q.1 q.2‖ₑ ≤ _
    have hp := bracket_pos q.2
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (datum_pos hε _ _),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (weighted_input_le hε hm _ _)

/-- Even the restriction to the focusing ray is unbounded at any
strictly higher power. -/
theorem input_unbounded_on_focusing_ray (hε : 0 < ε) (hm : 2 < m) (A : ℝ) :
    ∃ v : Vel, A < bracket v ^ m * datum ε (-v) v := by
  by_contra! h
  have hu : velocitySup m (input ε) ≤ ENNReal.ofReal A := by
    refine essSup_le_of_ae_le _ (ae_of_all _ fun q => ?_)
    change ENNReal.ofReal (bracket q.2 ^ m) * ‖datum ε q.1 q.2‖ₑ ≤ _
    have hp := bracket_pos q.2
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (datum_pos hε _ _),
      ← ENNReal.ofReal_mul (by positivity)]
    have hmax : datum ε q.1 q.2 ≤ datum ε (-q.2) q.2 := by
      have he : datum ε (-q.2) q.2 = ε * B (bracket q.2) := by
        rw [datum, neg_add_cancel, P_zero_left]
      rw [he]
      exact (datum_spatial_max hε.le q.2).2 ⟨q.1, rfl⟩
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hmax (by positivity)).trans (h q.2))
  exact hm.not_ge ((input_velocitySup_iff hε m).mp (hu.trans_lt ENNReal.ofReal_lt_top))

/-- Pointwise form of the exact range, with the spatial and velocity
variables both unrestricted. -/
theorem input_weighted_bound_iff (hε : 0 < ε) (m : ℝ) :
    (∃ A : ℝ, ∀ x v : Vel, bracket v ^ m * datum ε x v ≤ A) ↔ m ≤ 2 := by
  refine ⟨?_, fun hm => ⟨ε, weighted_input_le hε hm⟩⟩
  rintro ⟨A, hA⟩
  by_contra! hm
  obtain ⟨v, hv⟩ := input_unbounded_on_focusing_ray hε hm A
  exact hv.not_ge (hA _ _)

/-- At the focus, free transport samples the maximum of every velocity section. -/
theorem free_focusing (ε : ℝ) (v : Vel) : free ε 1 0 v = datum ε (-v) v := by
  simp [free, datum]

/-- The freely transported data produce an infinite trace at (1,0,0).
The trace of the integrand is nonnegative, so this conclusion is expressed
as an extended integral before taking any matrix-valued Bochner integral. -/
theorem free_trace_infinite (hε : 0 < ε) :
    (∫⁻ w : Vel, ENNReal.ofReal ((K (0 - w)).trace * free ε 1 0 w)) = ⊤ := by
  let f (w : Vel) := ENNReal.ofReal ((K (0 - w)).trace * free ε 1 0 w)
  have hle : freeTail (input ε) ≤ ∫⁻ w in exterior 1, f w := by
    refine lintegral_mono fun w => ?_
    change ENNReal.ofReal (‖w‖⁻¹) * sectionSup (input ε) w ≤ f w
    unfold f
    rw [sectionSup_input hε, ← ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg _)),
      trace_K, zero_sub, norm_neg, free_focusing]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (inv_nonneg.mpr (norm_nonneg _)) (by norm_num))
      (datum_pos hε _ _).le)
  rw [freeTail_input hε] at hle
  exact top_unique (hle.trans (lintegral_mono_set (subset_univ _)
    |>.trans_eq (by rw [Measure.restrict_univ])))

end Landau.Threshold
