module

public import BoltzmannBlowup.Fluid.Pulse.PositiveCurrent
public import BoltzmannBlowup.Fluid.Pulse.CutoffCurrent
public import BoltzmannBlowup.Fluid.Pulse.Tail

/-!
# Summable rates for the two current corrections

For `eq:free`, the positive correction enjoys cancellation at short
flights and spatial decay at long flights. The cutoff error is already
small before parabolic rescaling. Both estimates have a strictly positive
geometric margin.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {T t d s : ℝ}

/-- Positivity of the physical focusing scale. -/
theorem ell_pos (ht : t < T) : 0 < ell T t := Real.sqrt_pos.mpr (sub_pos.mpr ht)

/-- The focusing scale tends to zero on approach to T. -/
theorem ell_zero (T : ℝ) : Tendsto (ell T) (𝓝[<] T) (𝓝 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds
  simpa only [ell,sub_self,Real.sqrt_zero] using
    ((show Continuous (ell T) by unfold ell; fun_prop).tendsto T)

/-- The factor from two successive parabolic rescalings. -/
theorem clock_root (ht : t < T) (n : ℕ) :
    clock T t n ^ ((1:ℝ)/4) = Real.sqrt (ell T t) * sc n (1/2) := by
  rw [clock,Real.mul_rpow (sc_nonneg _ _) (sub_nonneg.mpr ht.le),sc_rpow,ell,
    Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (sub_nonneg.mpr ht.le)]
  norm_num [mul_comm]

/-- Equal form using two square roots. -/
theorem clock_factor (ht : t < T) (n : ℕ) :
    Real.sqrt (ell T t) * Real.sqrt (sc n 1) = clock T t n ^ ((1:ℝ)/4) := by
  rw [clock_root ht,Real.sqrt_eq_rpow (sc n 1),sc_rpow,one_mul]

/-- Positive displacement when approaching the focusing time from the left. -/
theorem displacement_pos (ht : t < T) (n : ℕ) : 0 < displacement T t n :=
  mul_pos (clock_pos ht n) (sc_pos _ _)

private theorem length_power {a : ℝ} (ha : a ≤ 0) (hs : 0 ≤ s) (n : ℕ) :
    width n (s * sc n κ)^a ≤ sc n (β*a) := by
  rw [← sc_rpow]
  exact Real.rpow_le_rpow_of_nonpos (sc_pos _ _)
    (le_add_of_nonneg_right (mul_nonneg hs (sc_nonneg _ _))) ha

private theorem positive_short (hd : -(1:ℝ)/256 ≤ d) (hs : 0 ≤ s) (n : ℕ) :
    sc n (κ-d+2*γ) * width n (s * sc n κ) ^ (-(49:ℝ)/100) ≤ rate n := by
  refine (mul_le_mul_of_nonneg_left (length_power (by norm_num) hs n)
    (sc_nonneg _ _)).trans ?_
  rw [sc_mul,rate]
  exact sc_le _ (by unfold κ γ β; linarith only [hd])

private theorem positive_long (hd : -(1:ℝ)/256 ≤ d) (hs : 0 ≤ s) (n : ℕ) :
    s ^ ((1:ℝ)/4) * (sc n (κ-d+2*γ) * width n (s * sc n κ) ^ (-(49:ℝ)/100)) ≤
      rate n := by
  have hw := width_pos n (mul_nonneg hs (sc_nonneg n κ))
  have hs' : s ≤ sc n (-κ) * width n (s * sc n κ) := by
    rw [width,mul_add,mul_left_comm (sc n (-κ)) s,sc_mul n (-κ) κ,neg_add_cancel,sc_zero,mul_one]
    exact le_add_of_nonneg_left (mul_nonneg (sc_nonneg _ _) (sc_nonneg _ _))
  have hu := Real.rpow_le_rpow hs hs' (by norm_num : 0 ≤ (1:ℝ)/4)
  rw [Real.mul_rpow (sc_nonneg _ _) hw.le,sc_rpow] at hu
  refine (mul_le_mul_of_nonneg_right hu
    (mul_nonneg (sc_nonneg _ _) (Real.rpow_nonneg hw.le _))).trans ?_
  rw [mul_mul_mul_comm,← Real.rpow_add hw,sc_mul]
  refine (mul_le_mul_of_nonneg_left (length_power (by norm_num) hs n)
    (sc_nonneg _ _)).trans ?_
  rw [sc_mul,rate]
  exact sc_le _ (by unfold κ γ β; linarith only [hd])

/-- Truncated time weight from the two estimates. -/
def timeGate (s : ℝ) := min (s ^ ((1:ℝ)/4)) 1

/-- Rescaled positive error with a summable spatial rate. -/
theorem positive_rate :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ d, -(1:ℝ)/256 ≤ d → ∀ n s, 0 ≤ s →
      MemX (positiveCurrent d n (s * sc n κ)) ∧
      s ^ ((1:ℝ)/4) * xNorm (positiveCurrent d n (s * sc n κ)) ≤
        A * timeGate s * rate n := by
  obtain ⟨A,hA,h⟩ := positive_norm
  refine ⟨A,hA,fun d hd n s hs => ?_⟩
  obtain ⟨hm,hu⟩ := h d n (s * sc n κ) (mul_nonneg hs (sc_nonneg _ _))
  rw [mul_assoc] at hu
  refine ⟨hm,(mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hs _)).trans ?_⟩
  rw [mul_left_comm, mul_assoc A]
  refine mul_le_mul_of_nonneg_left ?_ hA
  unfold timeGate
  rcases le_total (s ^ ((1:ℝ)/4)) 1 with h₁|h₁
  · rw [min_eq_left h₁]
    exact mul_le_mul_of_nonneg_left (positive_short hd hs n) (Real.rpow_nonneg hs _)
  rw [min_eq_right h₁,one_mul]
  exact positive_long hd hs n

/-- The cutoff error already has a summable rate at the physical scale. -/
theorem cutoff_rate (S : Packets) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, ∀ s, 0 ≤ s →
      MemX (cutoffCurrent S n (s * sc n κ)) ∧
      sc n (1/2) * xNorm (cutoffCurrent S n (s * sc n κ)) ≤ A * rate n := by
  obtain ⟨A,hA,h⟩ := cutoff_norm S
  refine ⟨A,hA,?_⟩
  filter_upwards [h] with n hn s hs
  obtain ⟨hm,hu⟩ := hn (s * sc n κ) (mul_nonneg hs (sc_nonneg _ _))
  refine ⟨hm,(mul_le_mul_of_nonneg_left hu (sc_nonneg _ _)).trans ?_⟩
  rw [mul_left_comm,sc_mul,rate]
  exact mul_le_mul_of_nonneg_left (sc_le _ (by norm_num [κ,γ])) hA

/-- A vanishing time gate for each fixed shell. -/
theorem timeGate_zero (T : ℝ) (n : ℕ) :
    Tendsto (fun t => timeGate (clock T t n)) (𝓝[<] T) (𝓝 0) := by
  have h := ((clock_small T n).rpow_const (p := (1:ℝ)/4) (Or.inr (by norm_num))).min
    (tendsto_const_nhds (x := (1:ℝ)))
  simpa only [timeGate,Real.zero_rpow (by norm_num : (1:ℝ)/4 ≠ 0), min_eq_left zero_le_one] using h

end BoltzmannBlowup.Fluid.Pulse
