module

public import BoltzmannBlowup.Fluid.Pulse.Drop

/-!
# Density differences at every small dyadic radius

For `eq:diff` use the radius h = 2⁻ᵏ and the time scale h^(371/192).
The transverse gate widens the k-th packet slightly. Instead use the
packet with index n = ⌊1001 k / 1000⌋. Its transverse width is o(h),
the flight stays on its longitudinal plateau throughout the printed
time window, and its density there dominates h^(1/128).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {ε : ℝ} {S : Packets} {N : ℕ}

/-- Packet tested by the spatial difference of step 2⁻ᵏ. -/
private def detectionIndex (k : ℕ) : ℕ := k + k / 1000

/-- Exponent in the lower bound for its density, in powers of 2⁻ᵏ. -/
private def detectionPower : ℝ := (1001/1000) * densityPower true

private theorem detectionIndex_bounds (k : ℕ) :
    1001 * (k:ℝ) - 1000 ≤ 1000 * (detectionIndex k:ℝ) ∧
    1000 * (detectionIndex k:ℝ) ≤ 1001 * (k:ℝ) := by
  rw [sub_le_iff_le_add]
  exact_mod_cast (by unfold detectionIndex; constructor <;> omega :
    1001 * k ≤ 1000 * detectionIndex k + 1000 ∧ 1000 * detectionIndex k ≤ 1001 * k)

private theorem sc_base_two (n : ℕ) (a : ℝ) : sc n a = (2:ℝ)^((n:ℝ)*a) := by
  rw [sc,← Real.rpow_natCast,← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]

/-- The compact transverse support ends before each test point. -/
private theorem detectionStep :
    ∀ᶠ k in atTop, testStep (detectionIndex k) ≤ sc k (-1) := by
  have hg : 0 < (1-γ) * (1001/1000) - 1 := by norm_num [γ]
  have ht : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (3/((1-γ)*(1001/1000)-1)))] with k hk
  have hl := (div_le_iff₀ hg).mp hk
  rw [testStep, sc_base_two, sc_base_two, show (4:ℝ) = 2^(2:ℝ) by norm_num,
    ← Real.rpow_add (by norm_num : 0 < (2:ℝ))]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold γ at hl ⊢
  linarith only [hl, (detectionIndex_bounds k).1]

/-- The end of the printed time window is still inside the plateau. -/
private theorem detectionWindow (k : ℕ) :
    sc k (-(371:ℝ)/192) ≤ focusWindow (detectionIndex k) := by
  rw [focusWindow, sc_base_two, sc_base_two]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold α κ β
  linarith only [(detectionIndex_bounds k).2, Nat.cast_nonneg (α := ℝ) k]

/-- The chosen density bound holds despite the rounding in the index. -/
private theorem detectionMass (k : ℕ) :
    sc k (-detectionPower) ≤ sc (detectionIndex k) (-(densityPower true)) := by
  rw [sc_base_two, sc_base_two]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  norm_num [detectionPower, densityPower]
  linarith only [(detectionIndex_bounds k).2]

/-- The frozen and signed errors are negligible on the dyadic steps. -/
private theorem modulus_small {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ k in atTop, 2*C * modulus (sc k (-1)) ≤ c * sc k (-detectionPower) := by
  have h : (-1)*(1/120) < -detectionPower := by norm_num [detectionPower,densityPower]
  filter_upwards [eventually_mul_sc_le h (2*C/c)] with k hk
  rw [div_mul_eq_mul_div,div_le_iff₀ hc] at hk
  rw [modulus,sc_rpow,mul_comm c]
  exact hk

private theorem ratio_zero {a b : ℝ} (hab : a < b) (c : ℝ) :
    Tendsto (fun k => sc k a / (c * sc k b)) atTop (𝓝 0) := by
  have he (k : ℕ) : sc k a / (c * sc k b) = sc k (a-b) / c := by
    rw [mul_comm c, ← div_div,sc_div]
  simp_rw [he]
  simpa only [zero_div] using (tendsto_sc_zero (sub_neg.mpr hab)).div_const c

/-- The product of time and density gap dominates the square of the step. -/
private theorem curvature_ratio (c : ℝ) :
    Tendsto (fun k => sc k (-1) ^ 2 /
      (sc k (-(371:ℝ)/192) * (c * sc k (-detectionPower)))) atTop (𝓝 0) := by
  have h : (-1)*2 < (-(371:ℝ)/192) + (-detectionPower) := by
    norm_num [detectionPower,densityPower]
  refine (ratio_zero h c).congr' (Eventually.of_forall fun k => ?_)
  dsimp only
  rw [sc_pow, mul_left_comm _ c, sc_mul]
  norm_num

/-- The error-gradient bound in `eq:rho` gives a lower-order term. -/
private theorem attenuation_ratio (c : ℝ) :
    Tendsto (fun k => sc k (-1) * sc k (-(371:ℝ)/192)^(-(1:ℝ)/16) /
      (c * sc k (-detectionPower))) atTop (𝓝 0) := by
  have h : (-1) + (-(371:ℝ)/192)*(-(1:ℝ)/16) < -detectionPower := by
    norm_num [detectionPower,densityPower]
  refine (ratio_zero h c).congr' (Eventually.of_forall fun k => ?_)
  dsimp only
  rw [sc_rpow, sc_mul]

/-- The lower bound is strictly larger in order than the printed density power. -/
private theorem density_ratio (c : ℝ) :
    Tendsto (fun k => sc k (-1)^((1:ℝ)/128) / (c * sc k (-detectionPower))) atTop (𝓝 0) := by
  have h : (-1)*(1/128) < -detectionPower := by norm_num [detectionPower,densityPower]
  refine (ratio_zero h c).congr' (Eventually.of_forall fun k => ?_)
  dsimp only
  rw [sc_rpow]

/-- The density difference in `eq:diff` holds on every sufficiently small
dyadic window, with a strict margin in the exponent. -/
theorem ReadyFrom.gap (hN : ReadyFrom S N) (hε : 0 < ε) (T : ℝ) :
    DensityGap T (pulse ε T S (densityPower true) N) := by
  obtain ⟨c,C,hc,_,h⟩ := hN.diff_estimate hε T
  refine ⟨fun k => sc k (-1),fun k => sc k (-(371:ℝ)/192),fun k => c * sc k (-detectionPower),
    fun k => ⟨sc_pos _ _,sc_pos _ _,mul_pos hc (sc_pos _ _)⟩,
    tendsto_sc_zero (by norm_num),tendsto_sc_zero (by norm_num),
    curvature_ratio c,attenuation_ratio c,?_,density_ratio c,?_⟩
  · refine Eventually.of_forall fun k => ⟨?_,?_⟩
    · dsimp only
      rw [← sc_inv,sc_one]
    · rw [sc_rpow]
      ring_nf
  filter_upwards [eventually_ge_atTop N,detectionStep,modulus_small hc C] with k hk hs hm t ht
  have ht' := sub_pos.mp ((half_pos (sc_pos _ _)).trans_le ht.1)
  have hn : N ≤ detectionIndex k := hk.trans (Nat.le_add_right _ _)
  have hl := h (detectionIndex k) hn t ht' (ht.2.trans (detectionWindow k)) _ hs
  have hm' := mul_le_mul_of_nonneg_left (detectionMass k) hc.le
  linarith only [hl,hm,hm']

end BoltzmannBlowup.Fluid.Pulse
