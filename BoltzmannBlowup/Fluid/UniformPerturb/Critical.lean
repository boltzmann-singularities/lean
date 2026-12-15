module

public import BoltzmannBlowup.Fluid.UniformPerturb.Main
public import BoltzmannBlowup.Fluid.UniformPerturb.Plane

/-!
# Mass of the profiles for the derivative of the absorption action

We strengthen the spatial derivative estimate in `eq:control` to retain
localization. The broad weight of order 3+b, with one full power of
spatial decay, has mass bounded by the spatial bracket to power −b.
For the narrow part of the derivative, time integration gives a
subcritical convolution. It too gains at least b powers of velocity.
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


namespace Fast

variable {K P L t : ℝ} {x y v : Vel}

/-- The new broad term of order 3+b appears on integrating the plane
estimate of order 2 in time. -/
def critical (x v : Vel) := broad (3 + transportB) 1 x v

/-- Keep a second, faster velocity tail to absorb the loss term. -/
def tails (x v : Vel) := critical x v + broad (9 / 2) transportB x v

/-- Full derivative weight. The coefficient K will be chosen before
the solution so that the contribution of two narrow inputs is small. -/
def localWeight (ε T K t : ℝ) (x v : Vel) :=
  narrow ε T decayQ t x v + K * tails x v

/-- The critical density estimate. Replacing the reciprocal spatial
bracket by a reciprocal distance to v avoids an endpoint logarithm. -/
theorem critical_mass :
    ∃ C > (0:ℝ), ∀ x : Vel,
      IntegralBound volume (critical x) (C * bracket x ^ (-transportB)) := by
  obtain ⟨D,hD,hd⟩ := convolution_subcritical zero_le_one
    (show 1 ≤ 2 + transportB by norm_num [transportB]) (by norm_num [transportB])
    (by norm_num [transportB])
  refine ⟨2*D,by positivity,fun x => ?_⟩
  have hb := hd x
  rw [show -(1:ℝ) + (3 - (2 + transportB)) = -transportB by ring] at hb
  rw [mul_assoc]
  refine (hb.const_mul zero_le_two).mono_ae ?_
  filter_upwards [volume.ae_ne x] with v hv
  have hV := bracket_pos v
  have hR := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
  let X := bracket ((bracket v)⁻¹ • x)
  have hX : 0 < X := bracket_pos _
  have hle : ‖v-x‖ ≤ 2 * (bracket v * X) := by
    have h₁ : ‖x‖ ≤ bracket v * X := (norm_le_bracket _).trans (bracket_scaled_ge ..)
    have h₂ : ‖v‖ ≤ bracket v * X :=
      (norm_le_bracket _).trans (le_mul_of_one_le_right hV.le (bracket_one _))
    linarith only [norm_sub_le v x,h₁,h₂]
  rw [critical, abs_of_pos (broad_pos ..), broad, Real.rpow_neg_one, Real.rpow_neg_one,
    abs_of_nonneg (by positivity), show -(3 + transportB) = -(2 + transportB) + -1 by ring,
    Real.rpow_add hV, Real.rpow_neg_one]
  calc
    _ = (bracket v * X)⁻¹ * bracket v ^ (-(2 + transportB)) := by simp only [X,mul_inv]; ring
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by field_simp; rwa [mul_comm _ (2:ℝ)]) (by positivity)

/-- The sum of the two broad profiles has the same spatial mass decay. -/
theorem tails_mass :
    ∃ C > (0:ℝ), ∀ x : Vel,
      IntegralBound volume (tails x) (C * bracket x ^ (-transportB)) := by
  obtain ⟨A,hA,ha⟩ := critical_mass
  obtain ⟨B,hB,hb⟩ := broad_mass transportB_pos.le
    (by norm_num [transportB] : 3 + transportB < 9/2)
  refine ⟨A+B,by positivity,fun x => ?_⟩
  rw [add_mul]
  exact (ha x).add (hb x) (measurable_broad ..)

/-- Measurability of the narrow mass along a characteristic. -/
theorem narrow_line (ε T t : ℝ) (x v : Vel) :
    Measurable (Function.uncurry (fun s => narrow ε T decayQ s (freeX ε (s-t) x v))) :=
  ((continuous_narrow ε T decayQ).comp
    (show Continuous (fun p : ℝ × Vel => (p.1, freeX ε (p.1-t) x v, p.2)) by
      unfold freeX
      fun_prop)).measurable

/-- Flight integral of the derivative profile. Here q+b lies strictly
between 2 and 3, giving the exponent 2−q−b instead of −1. -/
theorem narrow_flight_q (hε : 0 < ε) :
    ∃ D > (0:ℝ), ∀ (T t : ℝ) (x v : Vel),
      IntegralBound (volume.restrict (Icc 0 t))
        (fun s => mass (narrow ε T decayQ s (freeX ε (s-t) x v)))
        (D * bracket v ^ (2 - decayQ - transportB)) := by
  obtain ⟨C,hC,hc⟩ := narrow_time hε
  obtain ⟨A,hA,ha⟩ := convolution_subcritical zero_le_one
    (show 1 ≤ decayQ + transportB by norm_num [decayQ,transportB])
    (by norm_num [decayQ,transportB]) (by norm_num [decayQ,transportB])
  refine ⟨C*A,by positivity,fun T t x v => ?_⟩
  have hb := ha v
  rw [show -(1:ℝ) + (3 - (decayQ + transportB)) = 2 - decayQ - transportB by ring] at hb
  rw [mul_assoc]
  refine density_by_velocity (narrow_line ε T t x v) (hb.const_mul hC.le) ?_
  filter_upwards [volume.ae_ne v] with w hw
  have hV := bracket_pos w
  have hd := (hc T t x v w hw).const_mul
    (Real.rpow_nonneg hV.le (decayP - decayQ))
  have he : bracket w ^ (decayP - decayQ) * bracket w ^ (-(decayP + transportB)) =
      bracket w ^ (-(decayQ + transportB)) := by
    rw [← Real.rpow_add hV, show decayP - decayQ + -(decayP + transportB) =
      -(decayQ + transportB) by ring]
  rw [← he,mul_left_comm (‖w-v‖ ^ _),mul_left_comm C]
  refine (hd.restrict _).mono (fun s => ?_)
  rw [abs_of_pos (narrow_pos ..),narrow,narrow,← mul_assoc (bracket w ^ (decayP-decayQ)),
    ← Real.rpow_add hV,show decayP - decayQ + -decayP = -decayQ by ring]

/-- Strict positivity of the broad majorant. -/
theorem tails_pos (x v : Vel) : 0 < tails x v :=
  add_pos (broad_pos ..) (broad_pos ..)

/-- Measurability of the broad majorant. -/
theorem measurable_tails (x : Vel) : Measurable (tails x) :=
  (measurable_broad ..).add (measurable_broad ..)

/-- Strict positivity of the derivative majorant. -/
theorem localWeight_pos (hK : 0 ≤ K) (ε T t : ℝ) (x v : Vel) : 0 < localWeight ε T K t x v :=
  add_pos_of_pos_of_nonneg (narrow_pos ..) (mul_nonneg hK (tails_pos ..).le)

/-- Measurability of the derivative majorant. -/
theorem measurable_localWeight (ε T K t : ℝ) (x : Vel) :
    Measurable (localWeight ε T K t x) :=
  (measurable_narrow ..).add ((measurable_tails x).const_mul K)

/-- In the loss term only the velocity integral of this weight is needed. -/
theorem localWeight_mass (hε : 0 < ε) (hT : 0 ≤ T) (hU : U ≤ T+1) (hK : 0 ≤ K) :
    ∃ C > (0:ℝ), ∀ t ∈ regularTimes T U, ∀ x,
      IntegralBound volume (localWeight ε T K t x)
        (C * timeWeight T t * bracket x ^ (-transportB)) := by
  obtain ⟨A,hA,ha⟩ := narrow_mass_time hε hT (le_refl decayQ) (by norm_num [decayQ])
  obtain ⟨D,hD,hd⟩ := tails_mass
  refine ⟨A+K*D,by positivity,fun t ht x => ?_⟩
  refine ((ha _ (Icc_subset_Icc le_rfl hU ht.1) ht.2 x).add
    ((hd x).const_mul hK) (measurable_narrow ..)).enlarge ?_
  rw [add_mul,add_mul,← mul_assoc K]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
    (by positivity) (timeWeight_one ht.2)) (Real.rpow_nonneg (bracket_pos x).le _)) _

end Fast

end BoltzmannBlowup.Fluid.UniformPerturb
