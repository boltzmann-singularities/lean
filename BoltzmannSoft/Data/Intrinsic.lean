module

public import BoltzmannSoft.Data.GagliardoNirenberg
public import BoltzmannSoft.Data.Focus
public import BoltzmannSoft.Data.Chain
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Intrinsic obstruction to focusing and the exact bounded derivative threshold

Remark 2 (`rem:data`, §1.2). A pointwise split gives the conclusion of
the Hölder estimate. Where the spatial supremum exceeds |v|^(-a j),
apply the weighted Gagliardo–Nirenberg inequality. Elsewhere use the
integrable power |v|^(γ-a j). Thus `free_frequency_bounded`
precludes free focusing for nonnegative Cᵇʲ phase data with mass and
energy finite if j > p/a. Applying this to (1.2) proves the necessary
direction in `datum_Cb_iff`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Set Filter

namespace BoltzmannSoft.Initial

variable {j : ℕ} {g : Vel × Vel → ℝ}

/-- The strict derivative threshold is precisely the tail integrability
condition in the initial regularity remark. -/
theorem threshold_iff_tail (k : Kernel) (j : ℕ) :
    degree k / widthExponent k < (j : ℝ) ↔ ((j + 3 : ℝ) * k.γ - 2*j) / 3 < -3 := by
  rw [div_lt_iff₀ (widthExponent_pos k)]
  unfold degree widthExponent
  constructor <;> intro h <;> linarith only [h]

private theorem speed_tail_split (k : Kernel) (hj : 0 < j)
    {v : Vel} (hv : 1 ≤ ‖v‖) {F : ℝ} (hF : 0 ≤ F) :
    speed k v * F ≤ ‖v‖ ^ (k.γ - widthExponent k * j) +
      bracket v ^ 2 * F ^ (1 + 3 / (j : ℝ)) := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hv' := zero_lt_one.trans_le hv
  rcases le_or_gt F (‖v‖ ^ (-(widthExponent k * j))) with hl|hl
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [speed, sub_eq_add_neg, Real.rpow_add hv']
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  · apply le_add_of_nonneg_of_le (by positivity)
    have hp := Real.rpow_pos_of_pos hv' (-(widthExponent k * j))
    have h : speed k v ≤ bracket v ^ 2 * F ^ (3 / (j : ℝ)) := by
      have he : -(widthExponent k * j) * (3 / (j : ℝ)) = k.γ - 2 := by
        unfold widthExponent
        field_simp
        ring
      have ht := Real.rpow_le_rpow hp.le hl.le (by positivity : 0 ≤ 3 / (j : ℝ))
      rw [← Real.rpow_mul hv'.le, he] at ht
      have hs := mul_le_mul (pow_le_pow_left₀ hv'.le (norm_le_bracket v) 2)
        ht (by positivity) (sq_nonneg _)
      rw [← Real.rpow_ofNat ‖v‖ 2, ← Real.rpow_add hv', show 2 + (k.γ - 2) = k.γ by ring] at hs
      exact hs
    rw [Real.rpow_add (hp.trans hl), Real.rpow_one, mul_left_comm (bracket v ^ 2) F,
      mul_comm (speed k v) F]
    exact mul_le_mul_of_nonneg_left h hF

private theorem integrable_power_tail {p : ℝ} (hp : p < -3) :
    IntegrableOn (fun v : Vel => ‖v‖ ^ p) (ball 0 1)ᶜ := by
  have hd : (Module.finrank ℝ Vel : ℝ) < -p := by
    rw [show Module.finrank ℝ Vel = 3 by simp [Vel]]
    push_cast
    linarith
  have hi := (integrable_one_add_norm (μ := volume) hd).const_mul ((2:ℝ) ^ (-p))
  refine hi.integrableOn.integrable.mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with v hv
  have hv' : 1 ≤ ‖v‖ := by simpa only [mem_compl_iff, mem_ball_zero_iff, not_lt] using hv
  rw [Real.norm_of_nonneg (by positivity), neg_neg, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    mul_comm, ← div_eq_mul_inv, ← Real.div_rpow (by positivity) (by norm_num)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

/-- The speed times the spatial supremum is integrable. On the unit
ball only the order-zero bound and γ > -3 are needed. -/
theorem free_frequency_integrable (k : Kernel)
    (hj : degree k / widthExponent k < (j : ℝ))
    (hg : BoundedPhaseDerivatives j g) (hn : ∀ z, 0 ≤ g z)
    (hi : Integrable (fun z : Vel × Vel => bracket z.2 ^ 2 * g z) (volume.prod volume)) :
    Integrable (fun v => speed k v * spatialSup g v) := by
  have hj' : 0 < j := by exact_mod_cast ((degree_ratio_bounds k).1.trans_lt hj)
  have hm : AEStronglyMeasurable (fun v => speed k v * spatialSup g v) volume :=
    ((speed_measurable k).mul hg.measurable_spatialSup).aestronglyMeasurable
  have hF (v : Vel) := (hn (0,v)).trans (hg.le_spatialSup 0 v)
  have hpos (v : Vel) := mul_nonneg (speed_nonneg k v) (hF v)
  have hnear : IntegrableOn (fun v => speed k v * spatialSup g v) (ball 0 1) := by
    obtain ⟨B,hB⟩ := hg.bounded
    have hd : Module.finrank ℝ Vel = 3 := by simp [Vel]
    refine integrableOn_ball_of_norm_le_rpow (C := B) (α := -k.γ)
      (by rw [hd]; norm_num) (by rw [hd]; push_cast; linarith [k.gt_neg_three]) ?_ hm
    refine Eventually.of_forall fun v => ?_
    rw [Real.norm_of_nonneg (hpos v), neg_neg, mul_comm]
    exact mul_le_mul_of_nonneg_right (ciSup_le fun _ => hB _) (speed_nonneg ..)
  have hp : k.γ - widthExponent k * j < -3 := by
    have ha := (div_lt_iff₀ (widthExponent_pos k)).mp hj
    unfold degree at ha
    linarith only [ha]
  have htail : IntegrableOn (fun v => speed k v * spatialSup g v) (ball 0 1)ᶜ := by
    have hgn := (weighted_gagliardo_nirenberg hj' hg hn hi).1
    refine ((integrable_power_tail hp).integrable.add hgn.integrableOn.integrable).mono'
      hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with v hv
    rw [Real.norm_of_nonneg (hpos v)]
    exact speed_tail_split k hj'
      (by simpa only [mem_compl_iff, mem_ball_zero_iff, not_lt] using hv) (hF v)
  simpa only [union_compl_self, integrableOn_univ] using hnear.union htail

/-- At zero velocity, the free collision frequency is finite and
bounded uniformly over all times and spatial points. -/
theorem free_frequency_bounded (k : Kernel)
    (hj : degree k / widthExponent k < (j : ℝ))
    (hg : BoundedPhaseDerivatives j g) (hn : ∀ z, 0 ≤ g z)
    (hi : Integrable (fun z : Vel × Vel => bracket z.2 ^ 2 * g z) (volume.prod volume)) :
    ∃ C : ℝ, ∀ (t : ℝ) (x : Vel),
      Integrable (fun v => speed k v * g (x - t • v, v)) ∧
      (∫ v, speed k v * g (x - t • v, v)) ≤ C := by
  have hs := free_frequency_integrable k hj hg hn hi
  refine ⟨∫ v, speed k v * spatialSup g v, fun t x => ?_⟩
  have hm : Measurable (fun v => speed k v * g (x - t • v, v)) :=
    (speed_measurable k).mul (hg.1.continuous.measurable.comp (by fun_prop))
  have hb (v : Vel) := mul_le_mul_of_nonneg_left (hg.le_spatialSup (x - t • v) v) (speed_nonneg k v)
  have ha : Integrable (fun v => speed k v * g (x - t • v, v)) := by
    refine hs.mono' hm.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (speed_nonneg ..) (hn _))]
    exact hb v
  exact ⟨ha, integral_mono ha hs hb⟩

/-- Exact Cᵇʲ criterion for (1.2), including equality at the derivative threshold. -/
theorem datum_Cb_iff (k : Kernel) {d : ℝ} (hd : 0 < d) (j : ℕ) :
    BoundedPhaseDerivatives j (fun z => datum k d z.1 z.2) ↔
      (j : ℝ) ≤ degree k / widthExponent k := by
  constructor
  · intro hg
    by_contra! hj
    have hi : Integrable (fun z : Vel × Vel => bracket z.2 ^ 2 * datum k d z.1 z.2)
        (volume.prod volume) := by
      refine (initial_moments_integrable k hd).mono' ?_ (Eventually.of_forall fun z => ?_)
      · apply Measurable.aestronglyMeasurable
        unfold datum profile width bracket
        fun_prop
      · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (datum_pos hd k _ _).le)]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (datum_pos hd k _ _).le
    obtain ⟨_,h⟩ := free_frequency_bounded k hj hg (fun _ => (datum_pos hd k _ _).le) hi
    exact free_nonintegrable_at_focus k hd (h 1 0).1
  · intro hj
    obtain ⟨hc,hb⟩ := InitialChain.datum_Cb k d
    exact ⟨hc.of_le (Nat.cast_le.mpr (Nat.le_floor hj)),
      fun i hi => hb i (hi.trans (Nat.le_floor hj))⟩

/-- The first derivatives of the datum are bounded exactly for γ ≥ -7/4. -/
theorem datum_Cb_one_iff (k : Kernel) {d : ℝ} (hd : 0 < d) :
    BoundedPhaseDerivatives 1 (fun z => datum k d z.1 z.2) ↔ -7 / 4 ≤ k.γ := by
  rw [datum_Cb_iff k hd, Nat.cast_one, first_derivative_iff]

end BoltzmannSoft.Initial
