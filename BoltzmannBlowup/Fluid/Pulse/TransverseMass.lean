module

public import BoltzmannBlowup.Fluid.Pulse.CurrentRate
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# A set of transverse velocities and its mass

In `sec:conclude`, the same ball of normalised velocities proves the
concentration estimate and gives a positive lower bound in the second
difference. It lies strictly inside the unit annulus and away from the
axis of the spatial differences.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {T t : ℝ} {n : ℕ}

/-- Velocities on which a displacement along the first spatial axis has
a large transverse component. -/
def transverseSet : Set Vel := {w | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 3 ∧ 1 ≤ ‖wedge w (axis 0)‖}

/-- A neighbourhood of twice the second basis vector consists of transverse velocities. -/
theorem transverseSet_mem : transverseSet ∈ 𝓝 ((2:ℝ) • axis 1) := by
  let v := (2:ℝ) • axis 1
  have hv : ‖v‖ = 2 := by simp only [v,norm_smul_of_nonneg
    (by norm_num : 0 ≤ (2:ℝ)),axis_norm,mul_one]
  have h₀ : ⟪axis 0,v⟫ = 0 := by
    rw [show v = (2:ℝ) • axis 1 from rfl,real_inner_smul_right]
    simp [axis,EuclideanSpace.inner_single_left,EuclideanSpace.single]
  have hw : ‖wedge v (axis 0)‖ = 4 := by
    rw [wedge,h₀,zero_smul,sub_zero,real_inner_self_eq_norm_sq,hv,
      norm_smul_of_nonneg (sq_nonneg _),axis_norm]
    norm_num
  have hc : Continuous (fun w => ‖wedge w (axis 0)‖) :=
    (wedge_smooth.continuous.comp (continuous_id.prodMk continuous_const)).norm
  have hn : Continuous (fun w : Vel => ‖w‖) := continuous_norm
  filter_upwards [(hn.tendsto v).eventually (lt_mem_nhds (by linarith : 1 < ‖v‖)),
    (hn.tendsto v).eventually (gt_mem_nhds (by linarith : ‖v‖ < 3)),
    (hc.tendsto v).eventually (lt_mem_nhds (by linarith : 1 < ‖wedge v (axis 0)‖))]
    with w h₁ h₂ h₃
  exact ⟨h₁.le,h₂.le,h₃.le⟩

/-- Uniform positive volume available for integration. -/
theorem transverse_mass : ∃ c : ℝ, 0 < c ∧ ∀ {f : Vel → ℝ} {a : ℝ}, Integrable f →
    (∀ w, 0 ≤ f w) → (∀ w ∈ transverseSet, a ≤ f w) → c*a ≤ ∫ w, f w := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp transverseSet_mem
  let v := (2:ℝ) • axis 1
  refine ⟨volume.real (Metric.ball v r),?_,fun {f a} hf h₀ h₁ => ?_⟩
  · exact ENNReal.toReal_pos (Metric.measure_ball_pos volume v hr).ne' measure_ball_ne_top
  have h := setIntegral_mono_on
    (integrableOn_const (μ := volume) (C := a) (s := Metric.ball v r) measure_ball_ne_top)
    hf.integrableOn measurableSet_ball (fun w hw => h₁ w (hs hw))
  rw [setIntegral_const,smul_eq_mul] at h
  exact h.trans (setIntegral_le_integral hf (ae_of_all _ h₀))

/-- Time scale on which the longitudinal cutoff is one at the origin. -/
def focusWindow (n : ℕ) := sc n (-α)

/-- Threshold for the spatial increment in the first direction,
comparable to the transverse width in physical coordinates. -/
def testStep (n : ℕ) := 4 * sc n (γ-1)

/-- The flight length is inside the plateau during the prescribed time window. -/
theorem short_displacement (ht : t ≤ T) (h : T-t ≤ focusWindow n) :
    0 ≤ displacement T t n ∧ displacement T t n ≤ sc n β := by
  rw [displacement_eq]
  refine ⟨mul_nonneg (sub_nonneg.mpr ht) (sc_nonneg _ _),
    (mul_le_mul_of_nonneg_right h (sc_nonneg _ _)).trans_eq ?_⟩
  rw [focusWindow,sc_mul]
  congr 1
  unfold α
  ring

/-- The transverse cutoff is one at the spatial origin. -/
theorem lateral_zero (n : ℕ) (w : Vel) : lateral n w 0 = annulus w := by
  have h : radial 0 = 1 := radial.one_of_mem_closedBall (Metric.mem_closedBall_self
    (by norm_num [radial]))
  simp only [lateral,wedge,inner_zero_left,zero_smul,smul_zero,sub_zero,h,mul_one]

/-- The value of the mask at the origin is one on the transverse set. -/
theorem mask_zero {L : ℝ} (hL : 0 ≤ L) (hu : L ≤ sc n β)
    {w : Vel} (hw : w ∈ transverseSet) : mask n L 0 w = 1 := by
  obtain ⟨hl,hw,_⟩ := hw
  have h : ‖L • w‖ ≤ 4 * sc n β := by
    rw [norm_smul_of_nonneg hL,mul_comm (4:ℝ)]
    exact mul_le_mul hu (by linarith) (norm_nonneg _) (sc_nonneg _ _)
  rw [mask_eq,zero_add,longitudinal_one h,lateral_zero,annulus_one hl hw,one_mul]

/-- A displacement seen by every velocity in the chosen ball. -/
def Separated (n : ℕ) (x : Vel) : Prop :=
  ∀ w ∈ transverseSet, 2 * sc n γ ≤ ‖wedge w (sc n 1 • x)‖

/-- Any step beyond the transverse threshold separates on both sides of the origin. -/
theorem separated_of_testStep_le {h : ℝ} (hh : testStep n ≤ h) :
    Separated n (h • axis 0) ∧ Separated n (-(h • axis 0)) := by
  have hs : Separated n (h • axis 0) := by
    intro w hw
    have he : sc n 1 * testStep n = 4 * sc n γ := by
      rw [testStep,mul_left_comm,sc_mul,add_sub_cancel]
    have hl := mul_le_mul_of_nonneg_left hh (sc_nonneg n 1)
    rw [he] at hl
    have hp := sc_pos n γ
    have hb : 2 * sc n γ ≤ sc n 1 * h := by linarith only [hl,hp]
    have h₀ : 0 ≤ sc n 1 * h := (by positivity : 0 ≤ 2 * sc n γ).trans hb
    rw [smul_smul,wedge_smul,norm_smul_of_nonneg h₀]
    exact hb.trans (le_mul_of_one_le_right h₀ hw.2.2)
  refine ⟨hs, fun w hw => ?_⟩
  rw [smul_neg,← neg_one_smul ℝ (sc n 1 • _),wedge_smul,neg_one_smul,norm_neg]
  exact hs w hw

/-- A separated displacement removes the transverse factor entirely on the ball. -/
theorem Separated.lateral_zero {x : Vel} (hx : Separated n x)
    {w : Vel} (hw : w ∈ transverseSet) : lateral n w (sc n 1 • x) = 0 := by
  have h : radial (sc n (-γ) • wedge w (sc n 1 • x)) = 0 := by
    apply radial.zero_of_le_dist
    rw [dist_zero_right,norm_smul_of_nonneg (sc_nonneg _ _),← sc_inv,← div_eq_inv_mul,
      le_div_iff₀ (sc_pos _ _)]
    exact hx w hw
  rw [lateral,h,mul_zero]

end BoltzmannBlowup.Fluid.Pulse
