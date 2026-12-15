module

public import BoltzmannBlowup.Fluid.Pulse.Scale
public import BoltzmannBlowup.Fluid.Pulse.Geometry
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Compact cutoffs for individual shells

In `eq:pulse` the Gaussian and algebraic tails can be replaced by smooth
compact cutoffs. Here `gate` is the common cutoff of both components.
The positive component is constant on the inner cylinder, which is
enough for the density lower bounds in `sec:conclude`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology ENNReal

namespace BoltzmannBlowup.Fluid.Pulse

/-- Smooth cutoff of the overall length of a packet. -/
def axial : ContDiffBump (0 : Vel) := ⟨4, 8, by norm_num, by norm_num⟩

/-- Smooth cutoff of the transverse width of a packet. -/
def radial : ContDiffBump (0 : Vel) := ⟨1, 2, by norm_num, by norm_num⟩

/-- Outer boundary of the annular cutoff. -/
def outer : ContDiffBump (0 : Vel) := ⟨3, 4, by norm_num, by norm_num⟩

/-- Inner boundary of the annular cutoff. -/
def innerBump : ContDiffBump (0 : Vel) := ⟨1/2, 1, by norm_num, by norm_num⟩

/-- A smooth, even cutoff of the annulus in the normalised velocity w. -/
def annulus (w : Vel) : ℝ := outer w * (1 - innerBump w)

/-- The annular cutoff is smooth. -/
theorem annulus_smooth : ContDiff ℝ ∞ annulus :=
  outer.contDiff.mul ((contDiff_const (c := (1:ℝ))).sub innerBump.contDiff)

/-- The annular cutoff lies between zero and one. -/
theorem annulus_mem (w : Vel) : annulus w ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg outer.nonneg (sub_nonneg.mpr innerBump.le_one),
    (mul_le_of_le_one_right outer.nonneg (sub_le_self _ innerBump.nonneg)).trans outer.le_one⟩

/-- Normalised velocities are paired with their negatives. -/
theorem annulus_neg (w : Vel) : annulus (-w) = annulus w := by
  rw [annulus, annulus, outer.neg, innerBump.neg]

/-- Plateau on the support of an unscaled packet. -/
theorem annulus_one {w : Vel} (h : 1 ≤ ‖w‖) (k : ‖w‖ ≤ 3) : annulus w = 1 := by
  have ho : outer w = 1 := outer.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact k)
  have hi : innerBump w = 0 := innerBump.zero_of_le_dist (by rw [dist_zero_right]; exact h)
  rw [annulus, ho, hi, sub_zero, one_mul]

/-- Support inside the enlarged annulus. -/
theorem annulus_support {w : Vel} (h : annulus w ≠ 0) : 1/2 ≤ ‖w‖ ∧ ‖w‖ ≤ 4 := by
  constructor
  · by_contra! hw
    have hi : innerBump w = 1 := innerBump.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hw.le)
    exact h (by rw [annulus, hi, sub_self, mul_zero])
  · by_contra! hw
    have ho : outer w = 0 := outer.zero_of_le_dist (by rw [dist_zero_right]; exact hw.le)
    exact h (by rw [annulus, ho, zero_mul])

/-- Normalised velocity associated with z. -/
def normal (n : ℕ) (z : Vel) := sc n (-κ) • z

/-- Returning to packet coordinates then normalising is the identity. -/
theorem normal_smul (n : ℕ) (w : Vel) : normal n (sc n κ • w) = w := by
  rw [normal, smul_smul, sc_mul, neg_add_cancel, sc_zero, one_smul]

/-- The velocity annulus containing the signed part is normalised to [1,3]. -/
theorem normal_range {n : ℕ} {z : Vel} (h : sc n κ ≤ ‖z‖) (k : ‖z‖ ≤ 3 * sc n κ) :
    1 ≤ ‖normal n z‖ ∧ ‖normal n z‖ ≤ 3 := by
  rw [normal, norm_smul_of_nonneg (sc_nonneg _ _), ← sc_inv, ← div_eq_inv_mul,
    one_le_div (sc_pos _ _), div_le_iff₀ (sc_pos _ _)]
  exact ⟨h, k⟩

/-- Smooth cutoff for the variables unaffected by free transport. -/
def lateral (n : ℕ) (w y : Vel) : ℝ :=
  annulus w * radial (sc n (-γ) • wedge w y)

/-- The lateral factor is smooth in w and y. -/
theorem lateral_smooth (n : ℕ) : ContDiff ℝ ∞ (Function.uncurry (lateral n)) :=
  (annulus_smooth.comp contDiff_fst).mul
    (radial.contDiff.comp (wedge_smooth.const_smul (sc n (-γ))))

/-- The lateral factor lies in [0,1]. -/
theorem lateral_mem (n : ℕ) (w y : Vel) : lateral n w y ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (annulus_mem w).1 radial.nonneg,
    (mul_le_of_le_one_right (annulus_mem w).1 radial.le_one).trans (annulus_mem w).2⟩

/-- The lateral factor is unaffected by velocity reversal. -/
theorem lateral_neg (n : ℕ) (w y : Vel) : lateral n (-w) y = lateral n w y := by
  rw [lateral, lateral, annulus_neg, wedge_neg]

/-- The lateral factor is invariant under shifts along the velocity. -/
theorem lateral_add (n : ℕ) (w y : Vel) (s : ℝ) :
    lateral n w (y + s • w) = lateral n w y := by
  rw [lateral, lateral, wedge_add_smul]

/-- The transverse support of a single packet. -/
def cone (n : ℕ) (y w : Vel) : Prop :=
  1/2 ≤ ‖w‖ ∧ ‖w‖ ≤ 4 ∧ ‖wedge w y‖ ≤ 2 * sc n γ

/-- Vanishing outside the cone of admitted velocities. -/
theorem lateral_support {n : ℕ} {w y : Vel} (h : lateral n w y ≠ 0) : cone n y w := by
  obtain ⟨hl, hu⟩ := annulus_support (left_ne_zero_of_mul h)
  refine ⟨hl, hu, ?_⟩
  by_contra! hw
  apply right_ne_zero_of_mul h
  apply radial.zero_of_le_dist
  rw [dist_zero_right, norm_smul_of_nonneg (sc_nonneg _ _), ← sc_inv, ← div_eq_inv_mul,
    le_div_iff₀ (sc_pos _ _)]
  exact hw.le

/-- Normalisation of the axial cutoff in position. -/
def longitudinal (n : ℕ) (y : Vel) : ℝ := axial (sc n (-β) • y)

/-- The axial factor is smooth. -/
theorem longitudinal_smooth (n : ℕ) : ContDiff ℝ ∞ (longitudinal n) :=
  axial.contDiff.comp (contDiff_const_smul (sc n (-β)))

/-- The axial factor is even. -/
theorem longitudinal_neg (n : ℕ) (y : Vel) : longitudinal n (-y) = longitudinal n y := by
  rw [longitudinal, longitudinal, smul_neg, axial.neg]

/-- Unit plateau of the longitudinal cutoff. -/
theorem longitudinal_one {n : ℕ} {y : Vel} (h : ‖y‖ ≤ 4 * sc n β) :
    longitudinal n y = 1 := by
  apply axial.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul_of_nonneg (sc_nonneg _ _),
    ← sc_inv, ← div_eq_inv_mul, div_le_iff₀ (sc_pos _ _)]
  exact h

/-- Outer support of the longitudinal cutoff. -/
theorem longitudinal_zero {n : ℕ} {y : Vel} (h : 8 * sc n β ≤ ‖y‖) :
    longitudinal n y = 0 := by
  apply axial.zero_of_le_dist
  rw [dist_zero_right, norm_smul_of_nonneg (sc_nonneg _ _), ← sc_inv, ← div_eq_inv_mul,
    le_div_iff₀ (sc_pos _ _)]
  exact h

/-- Common cutoff of the signed and positive components. -/
def gate (n : ℕ) (p : Phase) : ℝ := longitudinal n p.1 * lateral n (normal n p.2) p.1

/-- Smoothness of the common cutoff. -/
theorem gate_smooth (n : ℕ) : ContDiff ℝ ∞ (gate n) := by
  have hy : ContDiff ℝ ∞ (fun p : Phase => longitudinal n p.1) :=
    (longitudinal_smooth n).comp contDiff_fst
  have hw : ContDiff ℝ ∞ (normal n) := by
    unfold normal
    exact contDiff_const_smul _
  have hw' : ContDiff ℝ ∞ (fun p : Phase => (normal n p.2, p.1)) :=
    (hw.comp contDiff_snd).prodMk contDiff_fst
  have hl := (lateral_smooth n).comp hw'
  exact hy.mul hl

/-- The cutoff is between zero and one. -/
theorem gate_mem (n : ℕ) (p : Phase) : gate n p ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg axial.nonneg (lateral_mem _ _ _).1,
    (mul_le_of_le_one_right axial.nonneg (lateral_mem _ _ _).2).trans axial.le_one⟩

/-- The closed support region in packet coordinates. -/
def band (n : ℕ) : Set Phase := {p | ‖p.1‖ ≤ 8 * sc n β ∧ cone n p.1 (normal n p.2)}

/-- All cutoffs vanish outside the closed support region. -/
theorem gate_support {n : ℕ} {p : Phase} (h : gate n p ≠ 0) : p ∈ band n := by
  refine ⟨?_, lateral_support (right_ne_zero_of_mul h)⟩
  exact le_of_not_gt fun hy => left_ne_zero_of_mul h (longitudinal_zero hy.le)

/-- Closedness permits differentiation without enlarging the supporting set. -/
theorem band_closed (n : ℕ) : IsClosed (band n) := by
  have hn : Continuous (normal n) := by unfold normal; fun_prop
  have hw := wedge_smooth.continuous.comp ((hn.comp continuous_snd).prodMk continuous_fst)
  exact (isClosed_le continuous_fst.norm continuous_const).inter
    ((isClosed_le continuous_const (hn.comp continuous_snd).norm).inter
      ((isClosed_le (hn.comp continuous_snd).norm continuous_const).inter
        (isClosed_le hw.norm continuous_const)))

/-- Locally identically zero off the support region. -/
theorem gate_eventually_zero {n : ℕ} {p : Phase} (h : p ∉ band n) :
    gate n =ᶠ[𝓝 p] 0 := by
  filter_upwards [(band_closed n).isOpen_compl.mem_nhds h] with q hq
  exact not_ne_iff.mp fun hn => hq (gate_support hn)

end BoltzmannBlowup.Fluid.Pulse
