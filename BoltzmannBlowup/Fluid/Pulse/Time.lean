module

public import BoltzmannBlowup.Fluid.Pulse.SmallSums
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A telescoping time cutoff and its summation estimate

For the temporal partition in `eq:net` and the limit `eq:free` we use
two differences of successive dilates. One is a smooth partition on
positive times. The other controls the sum of the error weights at every
time by a single constant.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace BoltzmannBlowup.Fluid.Pulse

/-- Localisation to the scaled time window. -/
def χ (s : ℝ) : ℝ := Real.smoothTransition (4*s-3/2) - Real.smoothTransition (s-3/2)

/-- Smoothness including the boundary of the time window. -/
theorem χ_smooth : ContDiff ℝ ∞ χ :=
  (Real.smoothTransition.contDiff.comp
    (show ContDiff ℝ ∞ (fun s : ℝ => 4*s-3/2) by fun_prop)).sub
  (Real.smoothTransition.contDiff.comp
    (show ContDiff ℝ ∞ (fun s : ℝ => s-3/2) by fun_prop))

/-- Vanishing outside the time window. -/
theorem χ_zero (s : ℝ) (h : s ∉ Ioo ((1:ℝ)/4) 4) : χ s = 0 := by
  simp only [mem_Ioo, not_and_or, not_lt] at h
  rcases h with h | h
  · rw [χ, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  · rw [χ, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), sub_self]

/-- Boundedness needed for transferring an approximation from a finite net. -/
theorem χ_abs_le (s : ℝ) : |χ s| ≤ 1 := by
  unfold χ
  rw [abs_le]
  constructor <;> linarith [Real.smoothTransition.nonneg (4*s-3/2),
    Real.smoothTransition.nonneg (s-3/2), Real.smoothTransition.le_one (4*s-3/2),
    Real.smoothTransition.le_one (s-3/2)]

/-- The scaled time of the n-th packet. -/
def clock (T t : ℝ) (n : ℕ) : ℝ := sc n 2 * (T-t)

/-- Positivity of the packet time before T. -/
theorem clock_pos {T t : ℝ} (ht : t < T) (n : ℕ) : 0 < clock T t n :=
  mul_pos (sc_pos _ _) (sub_pos.mpr ht)

/-- For each fixed shell the packet time tends to zero. -/
theorem clock_small (T : ℝ) (n : ℕ) : Tendsto (fun t => clock T t n) (𝓝[<] T) (𝓝 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds
  simpa only [clock, sub_self, mul_zero] using
    ((show Continuous (fun t => clock T t n) by unfold clock; fun_prop).tendsto T)

/-- Successive packet times have ratio four. -/
theorem clock_succ (T t : ℝ) (n : ℕ) : clock T t (n+1) = 4 * clock T t n := by
  simp only [clock, sc_two, pow_succ]
  ring

/-- Near T, removing finitely many initial shells leaves a partition of unity. -/
theorem χ_sum (T : ℝ) (N : ℕ) : ∀ᶠ t in 𝓝[<] T, ∀ᶠ J in atTop,
    ∑ k ∈ Finset.range J, χ (clock T t (N+k)) = 1 := by
  filter_upwards [self_mem_nhdsWithin, (clock_small T N).eventually
    (gt_mem_nhds zero_lt_one)] with t ht hN
  have hs : Tendsto (fun J => clock T t (N+J)) atTop atTop := by
    have hd := (tendsto_sc (by norm_num : (0:ℝ) < 2)).atTop_mul_const
      (sub_pos.mpr (show t < T from ht))
    exact hd.comp (tendsto_atTop_mono (fun J => Nat.le_add_left J N) tendsto_id)
  filter_upwards [hs.eventually (eventually_ge_atTop 3)] with J hJ
  let f (k : ℕ) := Real.smoothTransition (clock T t (N+k)-3/2)
  have hf (k : ℕ) : χ (clock T t (N+k)) = f (k+1) - f k := by
    rw [χ, show f (k+1) = _ by unfold f; rw [← Nat.add_assoc, clock_succ]]
  simp only [hf]
  rw [Finset.sum_range_sub f]
  simp only [f, Nat.add_zero]
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

/-- The factor in the rescaled error from one approximation. -/
def timeCost (s : ℝ) : ℝ := s ^ ((1:ℝ)/4) / (1+s^2)

private def ratio : ℝ := (4:ℝ) ^ ((1:ℝ)/4)
private def majorant (s : ℝ) : ℝ := (1+s^((1:ℝ)/4))⁻¹

private theorem ratio_gt : 1 < ratio := Real.one_lt_rpow (by norm_num) (by norm_num)

private theorem cost_denom {s : ℝ} (hs : 0 ≤ s) :
    (1+s^((1:ℝ)/4)) * (1+ratio*s^((1:ℝ)/4)) ≤
      (2*(1+ratio)) * (1+s^2) := by
  let x := s^((1:ℝ)/4)
  have hx : 0 ≤ x := by unfold x; positivity
  have h : 0 < ratio := zero_lt_one.trans ratio_gt
  rcases le_total x 1 with hu | hu
  · have ha : 1+x ≤ 2 := by linarith
    have hb := add_le_add_right (mul_le_mul_of_nonneg_left hu h.le) 1
    rw [mul_one] at hb
    exact (mul_le_mul ha hb (by positivity) (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sq_nonneg _)))
  · have hx' : x^2 ≤ s^2 := by
      have he : x^4 = s := by
        unfold x
        rw [← Real.rpow_mul_natCast hs]
        norm_num
      rw [← he, ← pow_mul]
      exact pow_le_pow_right₀ hu (by norm_num)
    calc
      _ ≤ (2*x) * ((1+ratio)*x) := by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · linarith
        · dsimp [x] at *
          linarith
      _ = (2*(1+ratio)) * x^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hx'.trans (le_add_of_nonneg_left zero_le_one)) (by positivity)

private theorem cost_bound {s : ℝ} (hs : 0 ≤ s) :
    timeCost s ≤ (2*(1+ratio)/(ratio-1)) * (majorant s - majorant (4*s)) := by
  have hr := sub_pos.mpr ratio_gt
  have ha := ratio_gt
  have hp : 0 < ratio := zero_lt_one.trans ratio_gt
  let x := s^((1:ℝ)/4)
  have hx : 0 ≤ x := Real.rpow_nonneg hs _
  have he : majorant s - majorant (4*s) =
      (ratio-1) * x / ((1+x)*(1+ratio*x)) := by
    rw [majorant, majorant, Real.mul_rpow (by norm_num) hs]
    change (1+x)⁻¹ - (1+ratio*x)⁻¹ = _
    field_simp
    ring
  rw [he]
  calc
    _ ≤ 2*(1+ratio) * x / ((1+x)*(1+ratio*x)) := by
      apply (div_le_div_iff₀ (by positivity : 0 < 1+s^2) (by positivity)).mpr
      exact (mul_le_mul_of_nonneg_left (cost_denom hs) hx).trans_eq (by dsimp [x]; ring)
    _ = _ := by field_simp

/-- A uniform finite-sum bound, with arbitrary lower and upper shell cutoffs. -/
theorem timeCost_sum : ∃ C : ℝ, 0 < C ∧ ∀ (T t : ℝ), t < T → ∀ N J : ℕ,
    ∑ k ∈ Finset.range J, timeCost (clock T t (N+k)) ≤ C := by
  let C := 2*(1+ratio)/(ratio-1)
  have hC : 0 < C := by
    have h := sub_pos.mpr ratio_gt
    have h' := zero_lt_one.trans ratio_gt
    unfold C
    positivity
  refine ⟨C, hC, fun T t ht N J => ?_⟩
  let f (k : ℕ) := majorant (clock T t (N+k))
  have h (k : ℕ) : timeCost (clock T t (N+k)) ≤ C * (f k - f (k+1)) := by
    unfold f
    rw [← Nat.add_assoc, clock_succ]
    exact cost_bound (clock_pos ht _).le
  refine (Finset.sum_le_sum (s := Finset.range J) fun k _ => h k).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub']
  refine mul_le_of_le_one_right hC.le ?_
  have hf : 0 ≤ f J := by
    have hs := clock_pos ht (N+J)
    unfold f majorant
    positivity
  exact (sub_le_self _ hf).trans (inv_le_one_of_one_le₀
    (le_add_of_nonneg_right (Real.rpow_nonneg (clock_pos ht _).le _)))

/-- Vanishing approximation errors give a vanishing rescaled cost. -/
theorem timeCost_small (T : ℝ) (N : ℕ) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    SmallSums T N (fun t n => timeCost (clock T t n) * a n) := by
  obtain ⟨C, hC, h⟩ := timeCost_sum
  refine smallSums_of_weight ?_ ha hC (h T) ?_ (fun _ _ _ _ => le_rfl)
  · intro n _
    have ht := clock_small T n
    have hv := ((ht.rpow_const (p := (1:ℝ)/4) (Or.inr (by norm_num))).div
      (tendsto_const_nhds.add (ht.pow 2)) (by norm_num : (1:ℝ)+0^2 ≠ 0)).mul_const (a n)
    simpa only [timeCost, Pi.div_apply, Real.zero_rpow (by norm_num : (1:ℝ)/4 ≠ 0), zero_div, zero_mul] using hv
  · intro t ht n
    have hs := clock_pos ht n
    unfold timeCost
    positivity

end BoltzmannBlowup.Fluid.Pulse
