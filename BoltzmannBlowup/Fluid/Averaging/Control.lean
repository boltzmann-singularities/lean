module

public import BoltzmannBlowup.Fluid.Averaging.Selection

/-!
# Testing local integral differences of the velocity average

In the proof of compactness for Remark 4 (`sec:conclude`), choose a
space-time test attaining the local L¹ translation norm. Its translated
difference is supported in a slightly larger box. A short flight on
that box controls the error of replacing the unshifted pairing.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Averaging

variable {w : ST → ℝ} {f : ST × Vel → ℝ} {B D U R V : ℝ}

/-- The velocity integral on a fixed bounded range. -/
def project (V : ℝ) (f : ST × Vel → ℝ) (z : ST) : ℝ := ∫ v, f (z, v) ∂BV V

/-- The pairing at zero flight length is a test against the velocity average. -/
theorem Packet.sample_zero (hw : Packet volume B w)
    (hf : Packet (volume.prod (BV V)) D f) (e : ℝ) :
    sample e V w f 0 = ∫ z, w z * project V f z := by
  rw [sample, integral_prod _ (hw.sample_integrable hf.measurable hf.bound e V 0)]
  simp only [travel, mul_zero, zero_smul, Prod.mk_zero_zero, add_zero,
    integral_const_mul, project]

private theorem translate_test (hw : Packet volume B w) {g : ST → ℝ}
    (hg : Packet volume D g) (e : ℝ) (a : ST) :
    (∫ z, testDiff e a w z * g z) = ∫ z, w z * (g (z + scale e a) - g z) := by
  let d := scale e a
  have hw' : Packet volume B (fun z => w (z - d)) :=
    ⟨hw.measurable.comp (measurable_id.sub_const _), hw.integrable.comp_sub_right _,
      fun _ => hw.bound _⟩
  have hi := (hw.mul hg.measurable hg.bound).integrable
  have hi' := (hw'.mul hg.measurable hg.bound).integrable
  have hi'' := (hw.mul (f := fun z => g (z + d))
    (hg.measurable.comp (measurable_id.add_const d)) (fun _ => hg.bound _)).integrable
  simp only [testDiff, sub_mul, mul_sub]
  rw [integral_sub hi' hi, integral_sub hi'' hi]
  congr 1
  simpa only [add_sub_cancel_right] using
    (integral_add_right_eq_self (fun z => w (z - d) * g z) d (μ := volume)).symm

private theorem choose_test {g : ST → ℝ} (hg : Measurable g) (U R : ℝ) :
    ∃ w : ST → ℝ, Packet volume 1 w ∧ (∀ z ∉ region U R, w z = 0) ∧
      (∫ z, |w z|) ≤ volume.real (region U R) ∧
      (∫ z, w z * g z) = ∫ z, |g z| ∂box U R := by
  let s := fun z => if 0 ≤ g z then (1 : ℝ) else -1
  let K := region U R
  have hm : Measurable s := Measurable.ite (measurableSet_le measurable_const hg)
    measurable_const measurable_const
  have hb (z) : |s z| = 1 := by unfold s; split <;> norm_num
  have he (z) : s z * g z = |g z| := by
    unfold s
    split
    · rename_i h; simp [abs_of_nonneg h]
    · rename_i h; simp [abs_of_neg (not_le.mp h)]
  have hk : MeasurableSet K := (region_compact U R).measurableSet
  have hi : IntegrableOn s K :=
    IntegrableOn.of_bound (region_compact U R).measure_lt_top hm.aestronglyMeasurable 1
      (.of_forall fun z => by rw [Real.norm_eq_abs, hb])
  refine ⟨K.indicator s, ⟨hm.indicator hk, hi.integrable_indicator hk, fun z => ?_⟩,
    fun _ hz => indicator_of_notMem hz _, ?_, ?_⟩
  · simpa only [Real.norm_eq_abs, hb] using norm_indicator_le_norm_self (s := K) s z
  · have eq : (fun z => |K.indicator s z|) = K.indicator (fun _ => (1 : ℝ)) := by
      funext z
      by_cases hz : z ∈ K <;> simp [hz, hb]
    rw [eq, integral_indicator hk, setIntegral_const, smul_eq_mul, mul_one]
  · rw [box_eq, ← integral_indicator hk]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hz : z ∈ K <;> simp [hz, he]

/-- Dual realization of a local space-time translation norm. -/
theorem project_test (hf : Packet (volume.prod (BV V)) D f) (U R e : ℝ) (a : ST) :
    ∃ w : ST → ℝ, Packet volume 1 w ∧ (∀ z ∉ region U R, w z = 0) ∧
      (∫ z, |w z|) ≤ volume.real (region U R) ∧
      (∫ z, |project V f (z + scale e a) - project V f z| ∂box U R) =
        sample e V (testDiff e a w) f 0 := by
  have hg : Packet volume (D * (BV V).real univ) (project V f) := hf.average
  obtain ⟨w, hw, hs, hm, he⟩ := choose_test
    (g := fun z => project V f (z + scale e a) - project V f z)
    ((hg.measurable.comp (measurable_id.add_const _)).sub hg.measurable) U R
  refine ⟨w, hw, hs, hm, ?_⟩
  rw [(hw.diff e a).sample_zero hf, translate_test hw hg, he]

/-- A bound for the pairing error from the L¹ change on the testing region. -/
theorem Packet.flight_error (hw : Packet volume B w)
    (hs : ∀ z ∉ region U R, w z = 0) (hf : Packet (volume.prod (BV R)) D f)
    (e s : ℝ) :
    sample e R w f 0 ≤ sample e R w f s +
      B * ∫ p : ST × Vel, |f (p.1 + travel e s p.2, p.2) - f p| ∂phaseBox U R := by
  let H := fun p : ST × Vel => f (p.1 + travel e s p.2, p.2) - f p
  have hm : Measurable H := (hf.measurable.comp
    (show Measurable (fun p : ST × Vel => (p.1 + travel e s p.2, p.2)) by
      unfold travel; fun_prop)).sub hf.measurable
  have hb : ∀ p, |H p| ≤ D + D := fun _ =>
    (abs_sub _ _).trans (add_le_add (hf.bound _) (hf.bound _))
  have hi : Integrable H (phaseBox U R) := (Packet.finite hm hb).integrable
  have hw' := ((hw.lift R).mul hm hb).integrable
  have hd : sample e R w f s - sample e R w f 0 =
      ∫ p : ST × Vel, w p.1 * H p ∂phaseBox U R := by
    rw [phaseBox, box_eq, Measure.restrict_prod_eq_prod_univ,
      setIntegral_eq_integral_of_forall_compl_eq_zero (by
        intro p hp
        rw [hs p.1 (fun hz => hp ⟨hz, trivial⟩), zero_mul])]
    rw [sample, sample, ← integral_sub (hw.sample_integrable hf.measurable hf.bound e R s)
      (hw.sample_integrable hf.measurable hf.bound e R 0)]
    simp only [H, travel, mul_zero, zero_smul, Prod.mk_zero_zero, add_zero, mul_sub]
  have hint := hw'.mono_measure (show phaseBox U R ≤ volume.prod (BV R) from
    by rw [phaseBox, box_eq]; exact Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hl : |sample e R w f s - sample e R w f 0| ≤ B * ∫ p, |H p| ∂phaseBox U R := by
    rw [hd, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans
      (integral_mono hint.abs (hi.abs.const_mul B) (fun p => ?_))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hw.bound _) (abs_nonneg _)
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (by rw [abs_sub_comm]; exact hl))

end BoltzmannBlowup.Fluid.Averaging
