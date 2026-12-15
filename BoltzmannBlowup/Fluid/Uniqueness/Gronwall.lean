module

public import BoltzmannBlowup.Fluid.Mild.Clock
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniqueness from an integrable Gronwall coefficient

Remark after `sec:conclude`. On a short enough interval a maximum of
the continuous difference is bounded by half that maximum. Uniform
continuity of the primitive gives a single step length for all
intervals, with no continuity assumption on the coefficient.
The main declaration is `gronwall_zero`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Fluid.Uniqueness

variable {U a b : ℝ} {f k d : ℝ → ℝ}

private theorem subinterval (hi : IntegrableOn f (Icc 0 U))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ U) :
    (∫ s in Icc 0 b, f s) - (∫ s in Icc 0 a, f s) = ∫ s in Icc a b, f s := by
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (ha.trans hab), ← intervalIntegral.integral_of_le ha,
    ← intervalIntegral.integral_of_le hab]
  have h₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
    (hi.mono_set (Icc_subset_Icc le_rfl (hab.trans hb)))
  have h₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (hi.mono_set (Icc_subset_Icc ha hb))
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, add_sub_cancel_left]

private theorem local_zero (hc : ContinuousOn d (Icc 0 U))
    (hp : ∀ t ∈ Icc 0 U, 0 ≤ d t)
    (hi : IntegrableOn k (Icc 0 U)) (hk : ∀ s, 0 ≤ k s)
    (hd : ∀ t ∈ Icc 0 U, d t ≤ ∫ s in Icc 0 t, k s * d s)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ U)
    (hs : ∀ t ∈ Icc a b, (∫ s in Icc 0 t, k s) - (∫ s in Icc 0 a, k s) < 1 / 2)
    (hz : ∀ s ∈ Icc 0 a, d s = 0) : ∀ t ∈ Icc a b, d t = 0 := by
  have hsub := Icc_subset_Icc ha hb
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) (hc.mono hsub)
  have h₀ : (∫ s in Icc 0 a, k s * d s) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s h
    rw [hz s h, mul_zero, Pi.zero_apply]
  have h₁ := hs u hu
  rw [subinterval hi ha hu.1 (hsub hu).2] at h₁
  have h₂ := hd u (hsub hu)
  have hm := hi.mul_continuousOn hc isCompact_Icc
  have he := subinterval hm ha hu.1 (hsub hu).2
  rw [h₀, sub_zero] at he
  rw [he] at h₂
  have hv := Icc_subset_Icc ha (hsub hu).2
  have h₃ : d u ≤ (∫ s in Icc a u, k s) * d u := by
    rw [← integral_mul_const]
    refine h₂.trans (integral_mono_ae (hm.mono_set hv) ((hi.mono_set hv).mul_const _) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s h
    exact mul_le_mul_of_nonneg_left (hmax (Icc_subset_Icc le_rfl hu.2 h)) (hk s)
  intro t ht
  exact le_antisymm ((hmax ht).trans (by
    linarith only [h₃,mul_le_mul_of_nonneg_right h₁.le (hp _ (hsub hu))])) (hp t (hsub ht))

/-- Integral Gronwall uniqueness for a continuous nonnegative function
and any integrable coefficient, allowing exceptional times. -/
theorem gronwall_zero (hU : 0 ≤ U) (hc : ContinuousOn d (Icc 0 U))
    (hp : ∀ t ∈ Icc 0 U, 0 ≤ d t)
    (hi : IntegrableOn k (Icc 0 U)) (hk : ∀ s, 0 ≤ k s)
    (hd : ∀ t ∈ Icc 0 U, d t ≤ ∫ s in Icc 0 t, k s * d s) :
    ∀ t ∈ Icc 0 U, d t = 0 := by
  have hcont := isCompact_Icc.uniformContinuousOn_of_continuous (Mild.primitive_continuous hU hi)
  obtain ⟨δ,hδ,hsmall⟩ := Metric.uniformContinuousOn_iff.mp hcont (1 / 2) (by norm_num)
  have step (n : ℕ) : ∀ t ∈ Icc 0 U, t ≤ n * (δ / 2) → d t = 0 := by
    induction n with
    | zero =>
      intro t ht h
      have ht0 : t = 0 := le_antisymm (by simpa using h) ht.1
      subst t
      exact le_antisymm (by simpa using hd 0 ht) (hp 0 ht)
    | succ n ih =>
      intro t ht h
      let a : ℝ := n * (δ / 2)
      rcases le_total t a with hta | hat
      · exact ih t ht hta
      have ha : 0 ≤ a := by unfold a; positivity
      refine local_zero hc hp hi hk hd ha hat ht.2 ?_ ?_ t ⟨hat,le_rfl⟩
      · intro u hu
        have hu' : u ∈ Icc (0 : ℝ) U := Icc_subset_Icc ha ht.2 hu
        have hdist : dist u a < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
          rw [Nat.cast_succ,add_mul,one_mul] at h
          change t ≤ a + δ / 2 at h
          linarith only [hu.2,h,hδ]
        have hbound := hsmall u hu' a ⟨ha,hat.trans ht.2⟩ hdist
        rw [Real.dist_eq] at hbound
        exact (le_abs_self _).trans_lt hbound
      · intro s hs
        exact ih s (Icc_subset_Icc le_rfl (hat.trans ht.2) hs) hs.2
  obtain ⟨n,hn⟩ := exists_nat_gt (U / (δ / 2))
  have hb := (div_lt_iff₀ (by positivity : 0 < δ / 2)).mp hn
  exact fun t ht => step n t ht (ht.2.trans hb.le)

end BoltzmannBlowup.Fluid.Uniqueness
