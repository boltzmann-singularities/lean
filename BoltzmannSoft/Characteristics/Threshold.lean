module

public import BoltzmannSoft.Mild.SmallData

/-!
# Computing an admissible amplitude by rational arithmetic

For `theo:main` (Theorem 1), the proof via `eq:line` (2.1) gives an
explicit smallness constant. `SmallData.safeAmplitude` bounds π by four
and its square root by two. The same formula works over ℚ and ℝ.
`SmallData.rational_amplitude` certifies a direct computation over ℚ
for every rational pair of admissible parameters.
-/

@[expose] public section

namespace BoltzmannSoft.SmallData

/-- A rational upper bound on the integration cost for rational γ,T.
The endpoint is enlarged to two for short finite time intervals. -/
def safeCost {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] (γ T : 𝕜) : 𝕜 :=
  let p := 3 + γ
  let δ := if -2 < γ then 1 else min 1 p / 2
  let t := if -2 < γ then 2 else max 2 T + 2
  32 * t * (8 * (16 * (1 / (p - δ) + 1 / δ)) + 16 * (16 * (1 / (3 - p) + 1 / δ)))

/-- An amplitude lower bound calculable using just field operations,
comparisons and the integer constants in the proof. -/
def safeAmplitude {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] (γ T : 𝕜) : 𝕜 :=
  (1 / 16) / safeCost γ T

/-- Evaluating over the rationals and then casting gives the real formula. -/
theorem safeAmplitude_cast (γ T : ℚ) :
    (↑(safeAmplitude γ T : ℚ) : ℝ) = safeAmplitude (γ : ℝ) (T : ℝ) := by
  by_cases h : (-2 : ℚ) < γ
  · have h' : (-2 : ℝ) < (γ : ℝ) := by exact_mod_cast h
    simp only [safeAmplitude, safeCost, h, h', ite_true]
    push_cast
    rfl
  · have h' : ¬ (-2 : ℝ) < (γ : ℝ) := by exact_mod_cast h
    simp only [safeAmplitude, safeCost, h, h', ite_false]
    push_cast
    rfl

/-- Enlarging a short finite time interval does not change the formula. -/
theorem safeAmplitude_max (γ T : ℝ) :
    safeAmplitude γ (max 2 T) = safeAmplitude γ T := by
  simp only [safeAmplitude, safeCost, max_eq_right (le_max_left (2 : ℝ) T)]

private theorem radial_upper {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    radialCost a b ≤ 16 * (1 / a + 1 / b) := by
  unfold radialCost
  exact mul_le_mul_of_nonneg_right (by linarith only [Real.pi_le_four]) (by positivity)

/-- The rational cost dominates the analytic constant in both time regimes. -/
theorem lineConstant_le_safeCost (k : Kernel) : lineConstant k ≤ safeCost k.γ k.T := by
  let δ := lineExponent k.γ (kappa k)
  have hπ : Real.sqrt Real.pi ≤ 2 := Real.sqrt_le_iff.mpr
    ⟨by norm_num, by linarith only [Real.pi_le_four]⟩
  have ht : lineTimeCost k.γ k.T ≤ (if -2 < k.γ then 2 else max 2 k.T + 2) := by
    unfold lineTimeCost
    split
    · exact hπ
    · exact add_le_add (le_max_right _ _) hπ
  obtain ⟨hl, _, hu⟩ := lineExponent_bounds k (kappa_pos k) (kappa_lt k)
  have hd : 0 < δ := (kappa_pos k).trans_le hl
  have hp : degree k < 3 := by unfold degree; linarith only [k.neg]
  have hs := shiftCost_pos hp hd hu
  have hb : shiftCost (degree k) δ ≤
      8 * (16 * (1 / (degree k - δ) + 1 / δ)) + 16 * (16 * (1 / (3 - degree k) + 1 / δ)) :=
    add_le_add (mul_le_mul_of_nonneg_left (radial_upper (sub_pos.mpr hu) hd) (by norm_num))
      (mul_le_mul_of_nonneg_left (radial_upper (sub_pos.mpr hp) hd) (by norm_num))
  exact mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 32))
    hb hs.le (mul_nonneg (by norm_num) ((lineTimeCost_pos k).le.trans ht))

/-- The explicit formula is positive and satisfies the full smallness condition. -/
theorem safeAmplitude_admissible (k : Kernel) :
    0 < safeAmplitude k.γ k.T ∧ safeAmplitude k.γ k.T ≤ threshold k := by
  have hc := lineConstant_pos k
  have h := lineConstant_le_safeCost k
  exact ⟨div_pos (by norm_num) (hc.trans_le h), div_le_div_of_nonneg_left (by norm_num) hc h⟩

/-- Certified rational evaluation for a kernel with rational parameters. -/
theorem rational_amplitude (k : Kernel) {γ T : ℚ} (hγ : k.γ = γ) (hT : k.T = T) :
    0 < safeAmplitude γ T ∧ (↑(safeAmplitude γ T : ℚ) : ℝ) ≤ threshold k := by
  have h := safeAmplitude_admissible k
  rw [hγ, hT, ← safeAmplitude_cast] at h
  exact ⟨by exact_mod_cast h.1, h.2⟩

/-- For γ = −1 the numerical bound works globally. -/
theorem amplitude_minus_one (k : Kernel) (hg : k.γ = -1) :
    (1 : ℝ) / 786432 ≤ threshold k := by
  have h := (safeAmplitude_admissible k).2
  rw [hg] at h
  norm_num [safeAmplitude, safeCost] at h
  exact h

/-- At γ = −2 the bound decays like the reciprocal of the prescribed horizon. -/
theorem amplitude_minus_two (k : Kernel) (hg : k.γ = -2) :
    1 / (589824 * (k.T + 2)) ≤ threshold k := by
  refine le_trans (le_of_eq ?_) (safeAmplitude_admissible k).2
  rw [hg]
  have ht : 0 < k.T + 2 := by linarith only [k.two_le]
  norm_num [safeAmplitude, safeCost, max_eq_right k.two_le]
  field_simp
  ring

/-- At γ = −2 the finite interval through time two admits this numerical amplitude. -/
theorem amplitude_minus_two_at_two (k : Kernel) (hg : k.γ = -2) (ht : k.T = 2) :
    (1 : ℝ) / 2359296 ≤ threshold k := by
  refine le_trans (le_of_eq ?_) (amplitude_minus_two k hg)
  rw [ht]
  norm_num

end BoltzmannSoft.SmallData
