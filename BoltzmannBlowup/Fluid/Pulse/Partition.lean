module

public import BoltzmannBlowup.Fluid.Pulse.Time

/-!
# The complete dyadic partition

Section 3, before (3.3) (`eq:net`). The positive and negative indices
of the partition telescope in opposite directions. The same smooth time
cutoff is used in both constructions.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid.Pulse

/-- The closed support stays strictly inside the window used for the compact paths. -/
theorem χ_support : tsupport χ ⊆ Icc ((3:ℝ)/8) (5/2) := by
  refine closure_minimal ?_ isClosed_Icc
  intro s hs
  by_contra h
  apply hs
  simp only [mem_Icc, not_and_or, not_le] at h
  rcases h with h | h
  · rw [χ,Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith),sub_zero]
  · rw [χ,Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith),sub_self]

/-- The dyadic cutoff is compactly supported in the prescribed open interval. -/
theorem χ_compact : HasCompactSupport χ ∧ tsupport χ ⊆ Ioo ((1:ℝ)/4) 4 := by
  refine ⟨isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) χ_support,?_⟩
  intro s hs
  obtain ⟨h₁,h₂⟩ := χ_support hs
  exact ⟨by linarith,by linarith⟩

/-- The time coefficients are nonnegative. -/
theorem χ_nonneg (s : ℝ) : 0 ≤ χ s := by
  rcases le_total 0 s with h | h
  · exact sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))
  · rw [χ_zero _ (fun hs => by linarith [hs.1])]

/-- The integer translates on logarithmic time sum to one for every positive time. -/
theorem χ_partition {τ : ℝ} (hτ : 0 < τ) :
    HasSum (fun n : ℤ => χ ((4:ℝ)^n * τ)) 1 := by
  let a := Real.smoothTransition (τ-3/2)
  have hp : HasSum (fun n : ℕ => χ ((4:ℝ)^(n:ℤ) * τ)) (1-a) := by
    let f (n : ℕ) := Real.smoothTransition (4^n*τ - 3/2)
    have ht := (tendsto_pow_atTop_atTop_of_one_lt
      (show (1:ℝ) < 4 by norm_num)).atTop_mul_const hτ
    have he (n : ℕ) : χ ((4:ℝ)^(n:ℤ) * τ) = f (n+1) - f n := by
      simp only [f,χ,zpow_natCast,pow_succ',mul_assoc]
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun i => χ_nonneg _) _).2
      (EventuallyEq.tendsto ?_)
    filter_upwards [ht.eventually (eventually_ge_atTop 3)] with n hn
    have h₁ : f n = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have h₀ : f 0 = a := by simp [f,a]
    simp only [he,Finset.sum_range_sub,h₁,h₀]
  have hm : HasSum (fun n : ℕ => χ ((4:ℝ)^(-((n:ℤ)+1)) * τ)) a := by
    let f (n : ℕ) := Real.smoothTransition ((4:ℝ)⁻¹^n*τ - 3/2)
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ (4:ℝ)⁻¹ by norm_num) (by norm_num)).mul_const τ
    rw [zero_mul] at ht
    have he (n : ℕ) : χ ((4:ℝ)^(-((n:ℤ)+1)) * τ) = f n - f (n+1) := by
      rw [zpow_neg,← Nat.cast_succ,zpow_natCast,← inv_pow]
      unfold χ f
      rw [show 4 * ((4:ℝ)⁻¹^(n+1) * τ) = (4:ℝ)⁻¹^n * τ by rw [pow_succ]; ring]
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun i => χ_nonneg _) _).2
      (EventuallyEq.tendsto ?_)
    filter_upwards [ht.eventually_lt_const zero_lt_one] with n hn
    have h₁ : f n = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have h₀ : f 0 = a := by simp [f,a]
    simp only [he,Finset.sum_range_sub',h₁,h₀,sub_zero]
  simpa only [sub_add_cancel] using
    HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => χ ((4:ℝ)^n * τ)) hp hm

end BoltzmannBlowup.Fluid.Pulse
