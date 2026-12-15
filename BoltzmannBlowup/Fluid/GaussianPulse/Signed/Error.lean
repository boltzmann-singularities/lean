module

public import BoltzmannBlowup.Fluid.GaussianPulse.Signed.Packet

/-!
# Gaussian error along free flights

For `eq:free`, take the product of the Gaussian difference with the
normalized lift. The spatial derivative along a flight is just a
translation of the spatial derivative at fixed velocity. The velocity
support bounds the cost of taking the first moment.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Signed

open Pulse Lift

/-- Product in packet coordinates before the free translation. -/
def difference (P : Packet) (n : ℕ) (K : ℝ) (y z : Vel) :=
  increment n y * scaledLift P K y z

/-- Gaussian error along a free flight with z = K w. -/
def remainder (P : Packet) (n : ℕ) (K s : ℝ) (y w : Vel) :=
  difference P n K (y + s • (K • w)) (K • w)

variable {P : Packet} {K D : ℝ}

/-- The error sample is smooth and supported in the fixed velocity ball. -/
theorem remainder_sample (hk : P.K₀ ≤ K) (n : ℕ) (s : ℝ) :
    Sample (remainder P n K s) := by
  constructor
  · have hx : ContDiff ℝ ∞ (fun p : Phase => p.1 + s • (K • p.2)) := by fun_prop
    have hz : ContDiff ℝ ∞ (fun p : Phase => K • p.2) := by fun_prop
    exact ((increment_smooth n).comp hx).mul ((scaledLift_smooth hk).comp (hx.prodMk hz))
  · intro y w hw
    have hz : P.A K (y + s • (K • w),K • w) ≠ 0 := by
      intro hz
      exact hw (by simp [remainder,difference,scaledLift,hz])
    have hv := (P.support K hk _ _ hz).2
    have hK := zero_lt_one.trans_le (P.one_le.trans hk)
    rw [norm_smul_of_nonneg hK.le,mul_comm 3] at hv
    exact (le_of_mul_le_mul_left hv hK).trans (by norm_num)

/-- First jet of the cutoff error, before taking the velocity moment. -/
theorem Allowance.difference_bounds (h : Allowance P K D) (n : ℕ) (y z : Vel) :
    |difference P n K y z| ≤ 4 * radius n ^ 2 * K^2 * D * weight K z y ∧
      ‖dy (difference P n K) y z‖ ≤ 4 * radius n ^ 2 * K^2 * D * weight K z y := by
  obtain ⟨h₀,h₁⟩ := h.scaled_bounds y z
  obtain ⟨hg₀,hg₁⟩ := increment_bounds n h.one_le y
  have hn := (abs_nonneg _).trans hg₀
  have hd := h.nonneg
  have hx := mul_le_mul_of_nonneg_right (absorb n K z y) hd
  have hs : ContDiff ℝ ∞ (fun x => scaledLift P K x z) :=
    (scaledLift_smooth h.threshold).comp
      (show ContDiff ℝ ∞ (fun x : Vel => (x,z)) by fun_prop)
  constructor
  · rw [difference,abs_mul]
    have hl := mul_le_mul hg₀ h₀ (abs_nonneg _) hn
    linarith only [hl,hx,mul_nonneg (abs_nonneg (increment n y)) (abs_nonneg (scaledLift P K y z))]
  · refine (slope_mul ((increment_smooth n).differentiable (by simp) y)
      (hs.differentiable (by simp) y)).trans ?_
    change |increment n y| * ‖dy (scaledLift P K) y z‖ +
      |scaledLift P K y z| * ‖fderiv ℝ (increment n) y‖ ≤ _
    have hl := mul_le_mul hg₀ h₁ (norm_nonneg _) hn
    have hr := mul_le_mul hg₁ h₀ (abs_nonneg _) hn
    linarith only [hl,hr,hx]

/-- The translated sample satisfies the same pointwise controls. -/
theorem Allowance.remainder_bounds (h : Allowance P K D) (n : ℕ) (s : ℝ) (y w : Vel) :
    |remainder P n K s y w| ≤
        4 * radius n ^ 2 * K^2 * D * weight K (K • w) (y + s • (K • w)) ∧
      ‖dy (remainder P n K s) y w‖ ≤
        4 * radius n ^ 2 * K^2 * D * weight K (K • w) (y + s • (K • w)) := by
  have hb := h.difference_bounds n (y + s • (K • w)) (K • w)
  refine ⟨hb.1,?_⟩
  unfold dy remainder
  rw [fderiv_comp_add_right (f := fun x => difference P n K x (K • w))]
  exact hb.2

/-- The two pointwise bounds after taking the first velocity moment. -/
theorem Allowance.moment_bounds (h : Allowance P K D) (n : ℕ) (s : ℝ) (y w : Vel) :
    ‖weighted (remainder P n K s) y w‖ ≤
        16 * radius n ^ 2 * K^2 * D * weight K (K • w) (y + s • (K • w)) ∧
      ‖dy (weighted (remainder P n K s)) y w‖ ≤
        16 * radius n ^ 2 * K^2 * D * weight K (K • w) (y + s • (K • w)) := by
  have hf := remainder_sample h.threshold n s
  obtain ⟨h₀,h₁⟩ := h.remainder_bounds n s y w
  have hd := h.nonneg
  have hw := weight_nonneg K (K • w) (y + s • (K • w))
  have hu := (abs_nonneg _).trans h₀
  constructor
  · by_cases he : weighted (remainder P n K s) y w = 0
    · rw [he,norm_zero]
      positivity
    rw [weighted_norm]
    exact (mul_le_mul h₀ (hf.weighted_sample.bound _ _ he) (norm_nonneg _) hu).trans_eq
      (by ring)
  · by_cases he : dy (weighted (remainder P n K s)) y w = 0
    · rw [he,norm_zero]
      positivity
    exact (hf.weighted_derivative y w).trans
      ((mul_le_mul h₁ (hf.weighted_sample.derivative.bound _ _ he) (norm_nonneg _) hu).trans_eq
        (by ring))

end BoltzmannBlowup.Fluid.GaussianPulse.Signed
