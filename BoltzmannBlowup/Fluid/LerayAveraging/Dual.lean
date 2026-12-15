module

public import BoltzmannBlowup.Fluid.LerayAveraging.Selection

/-!
# Testing an L² translation difference

Remark 4, `sec:conclude`. For an L² field we recover its local squared
norm by testing against its bounded truncations. The translation is
then moved to the test function, which has a fixed compact support
before taking this difference.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Energy Averaging

variable {w g : ST → ℝ} {f : ST × Vel → ℝ} {M δ U R B C V : ℝ}

/-- Bounded tests of prescribed squared norm suffice to estimate the squared norm
of a field on the given region. -/
theorem local_dual (hg : SquareBound volume g M)
    (h : ∀ w : ST → ℝ, ∀ B, Packet volume B w → (∀ z ∉ region U R, w z = 0) →
      SquareBound volume w M → (∫ z, w z * g z) ≤ δ) :
    SquareBound (box U R) g δ := by
  let K (n : ℕ) := region U R ∩ {z | |g z| ≤ n}
  have hk (n) : MeasurableSet (K n) := (region_compact U R).measurableSet.inter
    (measurableSet_le hg.meas.norm measurable_const)
  have hm : Monotone K := fun m n h => fun z hx =>
    ⟨hx.1, show |g z| ≤ (n : ℝ) from (show |g z| ≤ (m : ℝ) from hx.2).trans (Nat.cast_le.mpr h)⟩
  have hu : (⋃ n, K n) = region U R := by
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) fun z hz => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |g z|
    exact mem_iUnion.mpr ⟨n, hz, hn⟩
  have ht := tendsto_setIntegral_of_monotone hk hm hg.int.integrableOn
  rw [hu] at ht
  rw [box_eq]
  refine ⟨hg.meas, hg.int.integrableOn, le_of_tendsto' ht fun n => ?_⟩
  have hi : IntegrableOn g (K n) :=
    IntegrableOn.of_bound (lt_of_le_of_lt (measure_mono inter_subset_left)
      (region_compact _ _).measure_lt_top) hg.meas.aestronglyMeasurable n (by
        filter_upwards [ae_restrict_mem (hk n)] with z hz
        rw [Real.norm_eq_abs]
        exact hz.2)
  have hw : Packet volume n ((K n).indicator g) := by
    refine ⟨hg.meas.indicator (hk n), hi.integrable_indicator (hk n), fun z => ?_⟩
    by_cases hz : z ∈ K n
    · rw [indicator_of_mem hz]
      exact hz.2
    rw [indicator_of_notMem hz, abs_zero]
    exact Nat.cast_nonneg _
  have hs : SquareBound volume ((K n).indicator g) M := by
    refine .of_le hw.measurable hg.int (.of_forall fun z => ?_) hg.le
    by_cases hz : z ∈ K n
    · rw [indicator_of_mem hz]
    rw [indicator_of_notMem hz, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  have he := h _ n hw (fun z hz => indicator_of_notMem (fun hz' : z ∈ K n => hz hz'.1) g) hs
  rw [← integral_indicator (hk n)]
  refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun z => ?_))) he
  by_cases hz : z ∈ K n <;> simp [hz, sq]

/-- Moving the translation of a field onto its test function. -/
theorem translate_pair (hw : SquareBound volume w M) (hg : SquareBound volume g C)
    (e : ℝ) (a : ST) :
    (∫ z, w z * (g (z + scale e a) - g z)) = ∫ z, testDiff e a w z * g z := by
  let d := scale e a
  have hi := hw.mul hg
  have hi' := (hw.comp (measurePreserving_sub_right volume d)).mul hg
  have hi'' := hw.mul (hg.comp (measurePreserving_add_right volume d))
  simp only [testDiff, sub_mul, mul_sub]
  rw [integral_sub hi' hi, integral_sub hi'' hi]
  congr 1
  simpa only [add_sub_cancel_right] using
    integral_add_right_eq_self (fun z => w (z - d) * g z) d (μ := volume)

/-- Velocity integration on a finite ball is bounded on L². -/
theorem project_estimate (hf : SquareBound (volume.prod (BV V)) f C) :
    SquareBound volume (project V f) (((BV V).real univ + 1) * C) := by
  change SquareBound volume (fun z => ∫ v, f (z, v) ∂BV V) _
  simpa only [one_mul] using project_bound
    (by positivity : 0 < (BV V).real univ + 1)
    ((one_bound (BV V)).widen (le_add_of_nonneg_right zero_le_one)) hf

/-- A translation difference of the velocity average paired with a test is the
sample with zero flight time and translated test difference. -/
theorem sample_zero (hw : SquareBound volume w M)
    (hf : SquareBound (volume.prod (BV V)) f C) (e : ℝ) (a : ST) :
    (∫ z, w z * (project V f (z + scale e a) - project V f z)) =
      sample e V (testDiff e a w) f 0 := by
  rw [translate_pair hw (project_estimate hf), sample,
    integral_prod _ (sample_integrable (diff_bound hw e a) hf e 0)]
  simp only [travel, mul_zero, zero_smul, Prod.mk_zero_zero, add_zero, project,
    integral_const_mul]

end BoltzmannBlowup.Fluid.LerayAveraging
