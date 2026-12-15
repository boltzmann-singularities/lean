module

public import BoltzmannBlowup.Fluid.LerayAveraging.Bounds
public import BoltzmannBlowup.Fluid.LerayEntropy.WeakLinear

/-!
# Slow scalar moments and oscillatory tests

For the velocity limit in Remark 4 (`sec:conclude`), a solenoidal
probe has increments bounded by an integrated error and a vanishing
endpoint defect. On a short interval we may therefore replace such a
probe by its value at the left endpoint. The error is estimated against
any time sequence uniformly bounded in L².
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Averaging Energy LerayEntropy

/-- An L²-bounded, weakly null sequence of scalar time functions. -/
structure WeakNull (U : ℝ) (g : ℕ → ℝ → ℝ) : Prop where
  /-- A common bound on the squared norms. -/
  bounded : ∃ A > (0 : ℝ), ∀ n, SquareBound (times U) (g n) A
  /-- All moments against fixed square-integrable tests vanish in the limit. -/
  test : ∀ φ : ℝ → ℝ, MemLp φ 2 (times U) →
    Tendsto (fun n => ∫ t, g n t * φ t ∂times U) atTop (𝓝 0)

/-- Time signals with a uniform bound and controlled increments,
allowing a small error at the two endpoints. -/
structure Slow (U : ℝ) (L : ℕ → ℝ → ℝ) : Prop where
  /-- Measurability on the chosen time interval. -/
  meas : ∀ n, AEStronglyMeasurable (L n) (times U)
  /-- Uniform bound for a fixed probe. -/
  bounded : ∃ B > (0 : ℝ), ∀ n, ∀ t ∈ Icc 0 U, |L n t| ≤ B
  /-- Variation controlled by errors bounded in L¹, up to vanishing boundary errors. -/
  variation : ∃ (δ : ℕ → ℝ) (E : ℕ → ℝ → ℝ) (C : ℝ),
    Tendsto δ atTop (𝓝 0) ∧ (∀ n, 0 ≤ δ n) ∧ (∀ n t, 0 ≤ E n t) ∧
    (∀ n, Integrable (E n) (times U)) ∧ (∀ n, (∫ t, E n t ∂times U) ≤ C) ∧
    ∀ n, ∀ a ∈ Icc 0 U, ∀ b ∈ Icc 0 U, a ≤ b →
      |L n b - L n a| ≤ δ n + ∫ t in Icc a b, E n t

variable {U a b A B δ : ℝ} {g : ℕ → ℝ → ℝ}

/-- Weakly null time tests have vanishing integral on every fixed subinterval. -/
theorem WeakNull.interval (hg : WeakNull U g) (ha : a ∈ Icc 0 U) (hb : b ∈ Icc 0 U) :
    Tendsto (fun n => ∫ t in Icc a b, g n t) atTop (𝓝 0) := by
  have hs : Icc a b ⊆ Icc 0 U := Icc_subset_Icc ha.1 hb.2
  have h := hg.test _ ((one_bound (times U)).memLp.indicator
    (measurableSet_Icc (a := a) (b := b)).nullMeasurableSet)
  refine h.congr fun n => ?_
  simp_rw [← Set.indicator_mul_right, mul_one, integral_indicator measurableSet_Icc]
  rw [times, Measure.restrict_restrict measurableSet_Icc, inter_eq_self_of_subset_left hs]

private theorem short_norm {f : ℝ → ℝ} (ha : a ∈ Icc 0 U) (hb : b ∈ Icc 0 U)
    (hab : a ≤ b) (hA : 0 < A) (hf : SquareBound (times U) f A) :
    (∫ t in Icc a b, |f t|) ≤ Real.sqrt (A * (b - a)) := by
  have hs := Measure.restrict_mono_set volume (Icc_subset_Icc ha.1 hb.2)
  have hh : SquareBound (volume.restrict (Icc a b)) (fun t => |f t|) A := by
    refine .of_le hf.meas.norm (reduce hf hs).int (.of_forall fun t => ?_) (reduce hf hs).le
    rw [sq_abs]
  have h := cauchy hA hh (one_bound (volume.restrict (Icc a b)))
  simp only [mul_one, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at h
  exact Real.le_sqrt_of_sq_le h

/-- Pairing bound on a single interval. The first term uses the signed integral
of the time test. The remaining term gains the square root of the mesh size. -/
theorem variation_cell {f L E : ℝ → ℝ} (ha : a ∈ Icc 0 U) (hb : b ∈ Icc 0 U)
    (hab : a ≤ b) (hA : 0 < A) (hf : SquareBound (times U) f A)
    (hL : Integrable (fun t => f t * L t) (times U)) (hb' : |L a| ≤ B)
    (hδ : 0 ≤ δ) (hE : ∀ t, 0 ≤ E t) (hi : Integrable E (times U))
    (hv : ∀ t ∈ Icc a b, |L t - L a| ≤ δ + ∫ r in Icc a t, E r) :
    |∫ t in Icc a b, f t * L t| ≤
      B * |∫ t in Icc a b, f t| +
        Real.sqrt (A * (b - a)) * (δ + ∫ t in Icc a b, E t) := by
  have hs := Measure.restrict_mono_set volume (Icc_subset_Icc ha.1 hb.2)
  have h₁ := (hf.memLp.integrable (by norm_num)).mono_measure hs
  have h₂ := hL.mono_measure hs
  let d := δ + ∫ t in Icc a b, E t
  have hd : 0 ≤ d := add_nonneg hδ (integral_nonneg hE)
  have hh : |(∫ t in Icc a b, f t * L t) - ∫ t in Icc a b, f t * L a| ≤
      Real.sqrt (A * (b - a)) * d := by
    rw [← integral_sub h₂ (h₁.mul_const _)]
    refine abs_integral_le_integral_abs.trans ((integral_mono_ae
      (h₂.sub (h₁.mul_const _)).abs (h₁.abs.mul_const d) ?_).trans ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simp only [Pi.sub_apply, ← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left ((hv t ht).trans (add_le_add_right
        (integral_mono_measure
          (Measure.restrict_mono_set _ (Icc_subset_Icc_right ht.2))
          (.of_forall hE) (hi.mono_measure hs)) _)) (abs_nonneg _)
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (short_norm ha hb hab hA hf) hd
  rw [integral_mul_const] at hh
  have he : |(∫ t in Icc a b, f t) * L a| ≤ B * |∫ t in Icc a b, f t| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hb' (abs_nonneg _)
  have htri (a b : ℝ) : |a| ≤ |b| + |a-b| := by simpa using abs_add_le b (a-b)
  exact (htri _ _).trans (add_le_add he hh)

end BoltzmannBlowup.Fluid.LerayAveraging
