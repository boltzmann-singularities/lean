module

public import BoltzmannBlowup.Fluid.LerayEntropy.Sharp
public import BoltzmannBlowup.Fluid.LerayEntropy.Quadratic

/-!
# Energy tests on measurable time sets

For Remark 4, `sec:conclude`, `Convergence.energy_test` bounds the
integrated lower test of the entropy by the initial entropy less a
linear lower test of the cumulative dissipation. No convergence at a
fixed terminal time is imposed on the fluctuations.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Energy

variable {C B U s t : ℝ} {e : ℕ → ℝ} {F : ℕ → Gas} {h : Gas} {q : Rate}
  {A : Set ℝ}

/-- The entropy of the initial datum, scaled by the Knudsen number squared. -/
def initialScale (e : ℕ → ℝ) (F : ℕ → Gas) (n : ℕ) := entropy (F n 0) / e n ^ 2

/-- Time restricted to an arbitrary set, with all positions and velocities. -/
abbrev region (A : Set ℝ) : Measure (Space Vel) :=
  (volume.restrict A).prod (volume.prod volume)

/-- Restriction to a measurable set of times preserves weak convergence. -/
theorem Convergence.region (hc : Convergence e F h q) (hU : 0 ≤ U)
    (hA : MeasurableSet A) (ha : A ⊆ Icc 0 U) :
    Weak (LerayEntropy.region A) (fun n => flatten (fluct (e n) (F n))) (flatten h) := by
  have hw := (hc.phase _ hU).restrict (hA.prod MeasurableSet.univ)
  rw [window,← Measure.restrict_prod_eq_prod_univ,Measure.restrict_restrict hA,
    inter_eq_self_of_subset_left ha] at hw
  exact hw

/-- The integrated test at a single time. -/
theorem slice_test (ha : Family e F C) (i : ℕ) (ht : 0 ≤ t) (hB : 0 ≤ B)
    {b : Phase → ℝ} (hb : ∀ z, |b z| ≤ B * sqrtM z.2)
    (hi : Integrable (fun z : Phase =>
      2*sqTest (fluct (e i) (F i) t z.1 z.2) (b z)) (volume.prod volume)) :
    (∫ z : Phase, 2*sqTest (fluct (e i) (F i) t z.1 z.2) (b z) ∂volume.prod volume)
      ≤ entropy (F i t) / e i ^ 2 + 4 * e i * B * C := by
  have hh := ha.solution i t ht
  have hh' := hh.entropy_law.finite t ⟨ht,le_rfl⟩
  have hf := ha.fluct_slice i ht
  have h₁ := hh'.div_const (e i ^ 2)
  have h₂ := hf.int.const_mul (4 * e i * B)
  refine (integral_mono_ae hi (h₁.add h₂) ?_).trans ?_
  · filter_upwards [hh.nonnegative t ⟨ht,le_rfl⟩] with z hz
    have he := sharp_test (ha.positive i) z.2 hz (hb z)
    simp only [sqTest,Pi.add_apply,Function.uncurry,fluct]
    dsimp only at he
    linarith only [he]
  · rw [integral_add' h₁ h₂, integral_div, integral_const_mul]
    have he := ha.positive i
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hf.le (by positivity))

/-- Test the entropy of all slices in A using a fixed dissipation test
at a common earlier time s. -/
theorem Convergence.energy_test (hc : Convergence e F h q) (ha : Family e F C)
    (hs : 0 ≤ s) (hsU : s ≤ U) (hA : MeasurableSet A) (hAU : A ⊆ Icc s U)
    (hB : 0 ≤ B) {b : Space Vel → ℝ} (hb : ∀ z, |b z| ≤ B * sqrtM z.2.2)
    (hi : MemLp b 2 (LerayEntropy.region A)) (i : ℕ) :
    2 * (∫ z, sqTest (flatten (fluct (e i) (F i)) z) (b z) ∂LerayEntropy.region A) ≤
      volume.real A * (initialScale e F i -
        cumulativeTest (rate (e i) (F i)) q s + 4*e i*B*C) := by
  have hw := hc.region (hs.trans hsU) hA (hAU.trans (Icc_subset_Icc hs le_rfl))
  have ht := (sqTest_int (hw.seq i) hi).const_mul 2
  let L := initialScale e F i - cumulativeTest (rate (e i) (F i)) q s + 4*e i*B*C
  have hi' : IntegrableOn (fun _ => L) A :=
    (continuousOn_const.integrableOn_Icc (a := s) (b := U)).mono_set hAU
  have he : (∫ _t in A, L) = volume.real A * L := by rw [setIntegral_const,smul_eq_mul]
  rw [← integral_const_mul,integral_prod _ ht,← he]
  refine integral_mono_ae ht.integral_prod_left hi' ?_
  filter_upwards [ht.prod_right_ae,ae_restrict_mem hA] with t hit hta
  have hst := hAU hta
  have hp := hs.trans hst.1
  refine (slice_test ha i hp hB (b := fun z => b (t,z)) (fun z => hb (t,z)) hit).trans ?_
  have hh := rate_entropy (ha.solution i t hp)
  have hq := hc.test_before hs hst.1 i
  unfold cumulative at hq
  unfold L initialScale
  linarith only [hh,hq]

end BoltzmannBlowup.Fluid.LerayEntropy
