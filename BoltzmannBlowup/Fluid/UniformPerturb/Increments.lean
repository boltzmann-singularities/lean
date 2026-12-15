module

public import BoltzmannBlowup.Fluid.UniformPerturb.Basic

/-!
# Spatial increments for a complete family of solutions

We apply the comparison estimate for `eq:control` with a fixed
threshold for the initial displacement. The threshold sees only the
regular family, the size of the ball in W and the pulse tolerance.
Both the full pulse and every upper truncation use the same threshold.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

namespace BoltzmannBlowup.Fluid.UniformPerturb

open Mild Perturb
open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

variable {ε T U B D C A a : ℝ} {G : ℝ → Gas} {F H : Gas}

/-- Common parameters for the interval, the envelope and the perturbations.
No gas, temperature amplitude or choice of pulse has been made yet. -/
structure Family (ε T U B D : ℝ) (G : ℝ → Gas) : Prop where
  /-- Positive Knudsen number. -/
  knudsen : 0 < ε
  /-- Positive focusing time. -/
  focus : 0 < T
  /-- The solution interval includes the focus. -/
  reach : T ≤ U
  /-- Extent of the optional continuation interval. -/
  upper : U ≤ T+1
  /-- Common bound for the solutions in W. -/
  radius : 0 < B
  /-- Maximum pulse tolerance. -/
  size : 0 ≤ D
  /-- The regular family on the same interval. -/
  regular : Regular.RegularFamily ε U G

/-- A single choice of the preparation parameter, incoming pulse and
perturbed solution. The branch and the lower Gaussian constant may vary. -/
def Member (ε T U B D : ℝ) (G : ℝ → Gas) (a : ℝ) (H F : Gas) : Prop :=
  a ∈ Regular.parameters ε ∧ ∃ (c δ : ℝ) (d : Bool), 0 ≤ δ ∧ δ ≤ D ∧
    Pulse.Bounds ε T δ d H ∧ Perturbation ε T U B c δ d (G a) H F

/-- The position increment only costs one factor of packet width.
For separated points use the solution bound directly. -/
theorem initial_displacement {f : Vel → Vel → ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hv : ∀ x v, |f x v| ≤ B * envelope ε T 0 x v)
    (hd : ∀ x v, DifferentiableAt ℝ (fun y => f y v) x ∧
      ‖fderiv ℝ (fun y => f y v) x‖ ≤ A * weight ε T 0 x v)
    (x y v : Vel) :
    |f x v - f y v| ≤ (B+256*A) * ‖y-x‖ * (weight ε T 0 x v + weight ε T 0 y v) := by
  have hx := weight_pos ε T 0 x v
  have hy := weight_pos ε T 0 y v
  rcases le_total (bracket v ^ transportB * ‖y-x‖) 1 with hs | hs
  · have hr : ∀ z ∈ Metric.closedBall x ‖y-x‖,
        ‖fderiv ℝ (fun y => f y v) z‖ ≤ A * (256 * weight ε T 0 x v) := by
      intro z hz
      rw [Metric.mem_closedBall,dist_eq_norm] at hz
      exact (hd z v).2.trans (mul_le_mul_of_nonneg_left
        (weight_shift ((mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg
          (bracket_pos _).le _)).trans hs)) hA)
    have h := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hd z v).1) hr (Metric.mem_closedBall_self (norm_nonneg _))
      (by rw [Metric.mem_closedBall,dist_eq_norm])
    rw [Real.norm_eq_abs,abs_sub_comm] at h
    refine h.trans ((le_of_eq (by ring : A * (256 * weight ε T 0 x v) * ‖y-x‖ =
      256*A * ‖y-x‖ * weight ε T 0 x v)).trans ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) (norm_nonneg _))
      (le_add_of_nonneg_right hy.le) hx.le (by positivity)
  · have hp (z : Vel) : |f z v| ≤ B * (‖y-x‖ * weight ε T 0 z v) := by
      refine (hv z v).trans (mul_le_mul_of_nonneg_left ?_ hB)
      refine (le_mul_of_one_le_left (Gain.envelope_pos _ _ _ _ _).le hs).trans ?_
      rw [mul_comm (bracket _ ^ _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (width_le _ _ _ _ _) (norm_nonneg _)
    refine (abs_sub _ _).trans ((add_le_add (hp x) (hp y)).trans ?_)
    rw [← mul_add,← mul_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)) (by positivity)

/-- Initial threshold chosen simultaneously for the whole family. -/
theorem Family.initial (h : Family ε T U B D G) :
    ∃ J ≥ B, ∀ {a H F}, Member ε T U B D G a H F → ∀ x y v,
      |F 0 x v - F 0 y v| ≤ J * ‖y-x‖ * (weight ε T 0 x v + weight ε T 0 y v) := by
  obtain ⟨E,hE,he⟩ := regular_bounds h.regular
  let L := Real.exp (T / ε^2)
  have hL : 0 < L := Real.exp_pos _
  have hD := h.size
  have h₀ : (0:ℝ) ∈ Icc 0 U := ⟨le_rfl,h.focus.le.trans h.reach⟩
  refine ⟨B+256*(E+L*(3*D)),le_add_of_nonneg_right (by positivity),?_⟩
  rintro a H F ⟨ha,c,δ,d,hδ,hδD,hH,hF⟩
  apply initial_displacement h.radius.le (by positivity) (hF.bound 0 h₀)
  intro x v
  have hg := spatial_differentiable ((h.regular.phase a ha 0 h₀).differentiable (by simp)) v x
  have hh := spatial_differentiable ((hH.smooth 0).differentiable (by simp)) v x
  have hi : (fun y => F 0 y v) = (fun y => G a 0 y v) + L • (fun y => H 0 y v) :=
    funext fun _ => hF.initial _ _
  rw [hi]
  refine ⟨hg.add (hh.const_smul L),?_⟩
  rw [fderiv_add hg (hh.const_smul L),fderiv_const_smul hh]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg hL.le,add_mul,mul_assoc L]
  refine add_le_add ((he _ ha _ h₀ x v).2.trans ?_)
    (mul_le_mul_of_nonneg_left ((free_derivative hH 0 x v).trans ?_) hL.le)
  · exact mul_le_mul_of_nonneg_left ((power_le_envelope _ _ _ _ _).trans
      (envelope_le_weight _ _ _ _ _)) hE.le
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hδD (by norm_num))
      (le_add_of_nonneg_right (tail_pos _).le) (narrow_pos _ _ _ _ _ _).le (by positivity)

/-- Propagation of the same increment threshold for every regular
parameter and every pulse, including the focus. -/
theorem Family.increments (h : Family ε T U B D G) (hk : Perturb.Kernel ε T U C) :
    ∃ A ≥ B, ∀ {a H F}, Member ε T U B D G a H F → SpatialBound ε T U B A F := by
  obtain ⟨J,hJ,hj⟩ := h.initial
  let K := changeRate ε B C
  have hB := h.radius
  have hC := hk.pos
  have hK : 0 ≤ K := by unfold K changeRate; positivity
  have hJ' := hB.trans_le hJ
  let A := 2 * J * clock T (2*K) U
  have hA : B ≤ A := hJ.trans ((show J ≤ 2*J by linarith only [hJ']).trans
    (le_mul_of_one_le_right (by positivity) (clock_one (by positivity) _ _)))
  refine ⟨A,hA,?_⟩
  intro a H F hm
  have hi := hj hm
  obtain ⟨_,c,δ,d,_,_,_,hf⟩ := hm
  have hs {s} (hu : s ∈ Icc 0 U) (x) := solution_slice hf hu x
  refine ⟨hB,hA,fun t ht x y => ⟨hB.le,mul_le_mul_of_nonneg_right hA (norm_nonneg _),
    hs ht x,hs ht y,fun v => ?_⟩⟩
  let z := y-x
  have hw : Control U (pair ε T z) (inc z F) B := by
    intro s hu w u
    rw [inc,pair,mul_add]
    exact (abs_sub _ _).trans (add_le_add
      ((hf.bound _ hu _ _).trans (mul_le_mul_of_nonneg_left (envelope_le_weight ..) hB.le))
      ((hf.bound _ hu _ _).trans (mul_le_mul_of_nonneg_left (envelope_le_weight ..) hB.le)))
  have he : Evolution ε U F (Perturb.signed ε F) := ⟨hf.integrable,hf.mild⟩
  have hc : Perturb.Comparison ε T U (J*‖z‖) K (pair ε T z)
      (inc z F) (inc z (Perturb.signed ε F)) := by
    refine ⟨(he.shift z).integrable,(he.shift z).mild,fun w u => ?_,?_⟩
    · simpa only [inc,pair,add_sub_cancel_left] using hi w (w+z) u
    intro s hu w b hb hh
    exact hk.source hu ⟨hB.le, by rw [add_sub_cancel_left]; exact
      (mul_le_mul_of_nonneg_right hJ (norm_nonneg _)).trans hb,hs hu.1 _,hs hu.1 _,hh⟩
  have h' := hc.bound h.focus.le (by positivity) hK (pair_flight ..) ⟨B,hB.le,hw⟩ t ht x v
  rw [inc,pair,show x + z = y by unfold z; abel] at h'
  exact h'.trans_eq (by unfold z A; ring)

end BoltzmannBlowup.Fluid.UniformPerturb
