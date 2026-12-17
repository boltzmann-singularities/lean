module

public import Landau.Data.EntropyTime
public import Landau.Singularity.FineRates
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The time rate in the entropy identity

Section 4.1. The velocity-independent logarithm log ε drops out by mass
conservation. Estimate (3.2) (`eq:rhs`) applied to the empty word then
bounds the global entropy derivative by A ε² Λ¹ᐟ⁴. We also record a
calculus lemma integrating this bound all the way to a finite trace.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace Landau

/-- A numerical dissipation constant, independent of ε. -/
def dissipationConst (C : ℕ → ℝ) : ℝ :=
  entropyLogConst C 1 * C 0 * ∫ q, entropyWeight q ∂volume.prod volume

/-- The integral of the phase-space entropy weight is strictly positive. -/
theorem integral_entropyWeight_pos : 0 < ∫ q, entropyWeight q ∂volume.prod volume := by
  have hc : Continuous entropyWeight :=
    ((continuous_bracket.comp continuous_fst).add
      (continuous_bracket.comp continuous_snd)).mul continuous_P
  have hp (q : Phase) : 0 < entropyWeight q :=
    mul_pos (add_pos (bracket_pos _) (bracket_pos _)) (P_pos _ _)
  exact integral_pos_of_integrable_nonneg_ne_zero hc integrable_entropyWeight
    (fun q => (hp q).le) (hp 0).ne'

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}

/-- Positivity of the rate constant. -/
theorem dissipationConst_pos (hg : Controlled ε C g) : 0 < dissipationConst C :=
  mul_pos (mul_pos (hg.entropyLogConst_pos _) (hg.const_pos _)) integral_entropyWeight_pos

/-- The differentiated entropy, with the sharp amplitude ε² and the
quarter-power time loss inherited from (3.2). -/
theorem Controlled.integral_entropyDeriv_le (hg : Controlled ε C g) {t : ℝ}
    (ht : t ∈ Ico (0:ℝ) 1) :
    |∫ q, entropyDeriv ε ε g t q ∂volume.prod volume| ≤
      dissipationConst C * ε ^ 2 * Lambda (1 - t) ^ (1 / 4 : ℝ) := by
  let R := Lambda (1 - t) ^ (1 / 4 : ℝ)
  have h (q : Phase) : |movingRhs ε (1 - t) (g t) q| ≤ C 0 * ε * R * P q.1 q.2 := by
    have hr := hg.rhs (n := 0) Fin.elim0 t ht q
    simp only [Bernstein.mixed_zero, Bernstein.wCount_empty, weight, pow_zero, mul_one] at hr
    rw [mul_right_comm _ R]
    exact hr.trans (mul_le_mul_of_nonneg_left (min_le_left _ _)
      (mul_nonneg (mul_pos (hg.const_pos _) hg.pos).le (P_pos _ _).le))
  rw [hg.integral_entropyDeriv_normalise ht, ← Real.norm_eq_abs]
  have hi := integrable_entropyWeight.const_mul (entropyLogConst C 1 * ε * (C 0 * ε * R))
  refine (norm_integral_le_of_norm_le hi (.of_forall fun q => ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs]
    exact hg.entropyDeriv_le zero_lt_one ht q (h q)
  · rw [integral_const_mul]
    unfold dissipationConst R
    ring

/-- A bound by Λ¹ᐟ⁴ permits an elementary comparison with an integrable
power of the remaining time. -/
theorem quarter_cost_le {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    Lambda (1 - t) ^ (1 / 4 : ℝ) ≤ 2 * (1 - t) ^ (-(1 / 2 : ℝ)) :=
  (Real.rpow_le_self_of_one_le (Kernel.one_le_Lambda ⟨sub_pos.mpr ht.2,sub_le_self _ ht.1⟩)
    (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans (Singularity.Lambda_le_half (sub_pos.mpr ht.2))

/-- Integrability of the comparison power up to the focusing time. -/
theorem intervalIntegrable_half_loss :
    IntervalIntegrable (fun t : ℝ => (1 - t) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := 0)
    (by norm_num : -(1:ℝ) < -(1 / 2 : ℝ))
  simpa only [sub_self, sub_zero] using hi.comp_sub_left 1

/-- Exact integral of the comparison power. -/
theorem integral_half_loss :
    (∫ t : ℝ in (0:ℝ)..1, (1 - t) ^ (-(1 / 2 : ℝ))) = 2 := by
  rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) 1,
    sub_self, sub_zero, integral_rpow (Or.inl (by norm_num)), Real.one_rpow,
    Real.zero_rpow (by norm_num : -(1 / 2 : ℝ) + 1 ≠ 0)]
  norm_num

/-- Time integrability of a dissipation rate under the logarithmic bound.
Measurability follows from the derivative identity on the open interval. -/
theorem intervalIntegrable_of_entropy_rate {E R : ℝ → ℝ} {A : ℝ}
    (hA : 0 ≤ A)
    (hd : ∀ t ∈ Ico (0:ℝ) 1, HasDerivWithinAt E (-R t) (Ico 0 1) t)
    (hb : ∀ t ∈ Ico (0:ℝ) 1, |R t| ≤ A * Lambda (1-t) ^ (1 / 4 : ℝ)) :
    IntervalIntegrable R volume 0 1 := by
  have hm : AEStronglyMeasurable R (volume.restrict (Ioo 0 1)) := by
    refine (measurable_deriv E).neg.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have he := ((hd t ⟨ht.1.le,ht.2⟩).hasDerivAt (Ico_mem_nhds ht.1 ht.2)).deriv
    exact (congrArg Neg.neg he).trans (neg_neg _)
  have hi := intervalIntegrable_half_loss.const_mul (A * 2)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hi ⊢
  refine Integrable.mono' hi hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht' : t ∈ Ico (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  rw [Real.norm_eq_abs, mul_assoc]
  exact (hb _ ht').trans (mul_le_mul_of_nonneg_left (quarter_cost_le ht') hA)

/-- An explicit integrated upper bound, linear in the rate constant. -/
theorem integral_le_of_entropy_rate {R : ℝ → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hi : IntervalIntegrable R volume 0 1)
    (hb : ∀ t ∈ Ico (0:ℝ) 1, R t ≤ A * Lambda (1-t) ^ (1 / 4 : ℝ)) :
    (∫ t in (0:ℝ)..1, R t) ≤ 4 * A := by
  refine (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hi
    (intervalIntegrable_half_loss.const_mul (A * 2)) ?_).trans_eq ?_
  · intro t ht
    have ht' : t ∈ Ico (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
    rw [mul_assoc]
    exact (hb _ ht').trans (mul_le_mul_of_nonneg_left (quarter_cost_le ht') hA)
  · rw [intervalIntegral.integral_const_mul, integral_half_loss]
    ring

/-- The entropy balance for all pre-focusing times follows by the
fundamental theorem of calculus on the compact subinterval. -/
theorem entropy_balance_before {E R : ℝ → ℝ}
    (hd : ∀ t ∈ Ico (0:ℝ) 1, HasDerivWithinAt E (-R t) (Ico 0 1) t)
    (hi : IntervalIntegrable R volume 0 1) {b : ℝ} (hb : b ∈ Ico (0:ℝ) 1) :
    E b + (∫ t in (0:ℝ)..b, R t) = E 0 := by
  have hc : ContinuousOn E (Ico 0 1) := fun t ht => (hd t ht).continuousWithinAt
  have hin : IntervalIntegrable (fun t => -R t) volume 0 b := by
    refine hi.neg.mono_set ?_
    rw [uIcc_of_le hb.1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hb.2.le
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1
    (hc.mono (Icc_subset_Ico_right hb.2)) (fun t ht =>
      (hd t ⟨ht.1.le, ht.2.trans hb.2⟩).hasDerivAt
        (Ico_mem_nhds ht.1 (ht.2.trans hb.2))) hin
  rw [intervalIntegral.integral_neg] at he
  linarith only [he]

/-- The integrated identity also holds at the possibly singular endpoint
provided that the entropy tends to the stated trace. -/
theorem entropy_balance_endpoint {E R : ℝ → ℝ} {e : ℝ}
    (hd : ∀ t ∈ Ico (0:ℝ) 1, HasDerivWithinAt E (-R t) (Ico 0 1) t)
    (hi : IntervalIntegrable R volume 0 1) (ht : Tendsto E (𝓝[<] 1) (𝓝 e)) :
    e + (∫ t in (0:ℝ)..1, R t) = E 0 := by
  have h₀ : Tendsto E (𝓝[>] 0) (𝓝 (E 0)) := by
    refine (hd 0 ⟨le_rfl,zero_lt_one⟩).continuousWithinAt.tendsto.mono_left
      (nhdsWithin_le_of_mem ?_)
    exact mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Ico_self
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (f' := fun t => -R t) zero_lt_one (fun t ht =>
      (hd t ⟨ht.1.le,ht.2⟩).hasDerivAt (Ico_mem_nhds ht.1 ht.2)) hi.neg h₀ ht
  rw [intervalIntegral.integral_neg] at he
  linarith only [he]

end Landau
