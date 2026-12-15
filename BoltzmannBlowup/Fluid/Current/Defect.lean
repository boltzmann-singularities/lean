module

public import BoltzmannBlowup.Fluid.Current.Moments
public import BoltzmannBlowup.Fluid.Perturb.Initial
public import BoltzmannBlowup.Fluid.Moments.Algebra
public import BoltzmannBlowup.Fluid.Expansion.Moments

/-!
# Derivative error after subtracting the incoming current

The estimates `eq:integrated` and `eq:error` of §§5–6 give a pointwise
majorant for the spatial derivative of the difference between the
true solution and the compensated free packet. We record the two
parts of this majorant separately in `Control`. The dispersed part
has an integrated moment and a uniform velocity tail. The other part
is a narrow profile with the extra gain from attenuation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Current

open Mild Perturb Gain

/-- The exponent remaining after the attenuation gain. -/
def order : ℝ := decayQ + transportB

/-- The second narrow term in the error is smaller than the first. -/
theorem narrow_order (ε T t : ℝ) (x v : Vel) :
    narrow ε T decayP t x v ≤ narrow ε T order t x v :=
  mul_le_mul_of_nonneg_right
    (decay_mono (by norm_num [decayP, order, decayQ, transportB]) _)
    (Real.rpow_nonneg (bracket_pos _).le _)

/-- The phase function whose two moments give the differentiated comparison errors. -/
def defect (ε T : ℝ) (H F : Gas) (i : Fin 3) (t : ℝ) (x v : Vel) : ℝ :=
  Pulse.dx F i t x v - leading ε T t * Pulse.dx H i t x v

/-- A phase error controlled by a dispersed part and the narrow profile. -/
def Control (ε T t : ℝ) (f : Vel → Vel → ℝ) (C : ℝ) : Prop :=
  ∃ g : Vel → Vel → ℝ, Moments.Bound (7 / 4) g C ∧
    (∀ x v, |g x v| ≤ C * tail v) ∧
    ∀ x v, |f x v| ≤ |g x v| + C * narrow ε T order t x v

variable {ε T t : ℝ} {H F : Gas}

/-- Velocity formula for a derivative of the density error. -/
theorem rho_defect (hf : Slice F t) (hh : Slice H t) (ε T : ℝ)
    (x : Vel) (i : Fin 3) :
    fderiv ℝ (rho F t - leading ε T t • rho H t) x (axis i) =
      ∫ v, defect ε T H F i t x v := by
  have hs := hf.rho_smooth.differentiable (by simp) x
  have hk := hh.rho_smooth.differentiable (by simp) x
  rw [fderiv_sub hs (hk.const_smul _), fderiv_const_smul hk,
    sub_apply, smul_apply, hf.rho_derivative,
    hh.rho_derivative, smul_eq_mul]
  unfold defect
  rw [integral_sub (hf.density_gradient_integrable i x)
    ((hh.density_gradient_integrable i x).const_mul _), integral_const_mul]

/-- Velocity formula for each derivative column of the current error. -/
theorem current_defect (hf : Slice F t) (hh : Slice H t) (ε T : ℝ)
    (x : Vel) (i : Fin 3) :
    spatialDerivative i (current ε F t - leading ε T t • current ε H t) x =
      ε⁻¹ • ∫ v, defect ε T H F i t x v • v := by
  have hs := (hf.current_smooth ε).differentiable (by simp)
  have hk := (hh.current_smooth ε).differentiable (by simp)
  rw [spatialDerivative_sub i hs (hk.const_smul _), spatialDerivative_smul i _ hk,
    Pi.sub_apply, Pi.smul_apply, hf.current_derivative, hh.current_derivative]
  simp only [defect, sub_smul, mul_smul]
  have hv : Integrable (fun v => leading ε T t • (Pulse.dx H i t x v • v)) :=
    (hh.current_gradient_integrable i x).smul (leading ε T t)
  rw [integral_sub (hf.current_gradient_integrable i x) hv, integral_smul, smul_sub,
    smul_comm (leading ε T t)]

variable {a V : ℝ} {G : ℝ → Gas}

private theorem dx_split (h : Perturb.Output ε T (G a) H F)
    (hg : Regular.RegularFamily ε V G) (ha : a ∈ Regular.parameters ε)
    (hV : T ≤ V) (ht : t ∈ Ico 0 T) (i : Fin 3) (x v : Vel) :
    defect ε T H F i t x v =
      (Pulse.dx (remainder ε T (G a) H F) i t x v + Pulse.dx (G a) i t x v) +
      (Pulse.dx (pulse ε T H F) i t x v - leading ε T t * Pulse.dx H i t x v) := by
  obtain ⟨hF, hA⟩ := h.spatial.differentiable t ht x v
  have hG := spatial_differentiable
    ((hg.phase a ha t ⟨ht.1, ht.2.le.trans hV⟩).differentiable (by simp)) v x
  have hFG : DifferentiableAt ℝ (fun y => F t y v - G a t y v) x := hF.sub hG
  simp only [defect, Pulse.dx, remainder, Pi.sub_apply,
    fderiv_fun_sub hFG hA, fderiv_fun_sub hF hG, sub_apply]
  ring

private theorem dx_background (hg : Regular.RegularFamily ε V G) (hV : T ≤ V) :
    ∃ D > (0 : ℝ), ∀ a ∈ Regular.parameters ε, ∀ i t, t ∈ Ico 0 T → ∀ x v,
      |Pulse.dx (G a) i t x v| ≤ D * tail v := by
  obtain ⟨D, hD, hd⟩ := regular_bounds hg
  refine ⟨D, hD, fun a ha i t ht x v => ?_⟩
  have h := (hd a ha t ⟨ht.1, ht.2.le.trans hV⟩ x v).2
  rw [Pulse.dx, ← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [Expansion.norm_axis, mul_one]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hD.le)
  rw [tail, neg_div, neg_div]
  exact decay_mono (by norm_num) _

/-- Control of both differentiated errors with a common constant chosen
before the temperature amplitude, the packet and the perturbed gas. -/
theorem uniform_defect {B R A : ℝ} (hg : Regular.RegularFamily ε V G)
    (hV : T ≤ V) (hB : 0 < B) (hR : 0 < R) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ {a : ℝ} {H F : Gas}, a ∈ Regular.parameters ε →
      Perturb.Output ε T (G a) H F →
      (∀ t ∈ Ico 0 T, ∀ i, Moments.Bound (7 / 4) (Pulse.dx (remainder ε T (G a) H F) i t) B ∧
        Moments.Bound (7 / 4) (Pulse.dx (G a) i t) B) →
      (∀ i t, t ∈ Ico 0 T → ∀ x v,
        |Pulse.dx (remainder ε T (G a) H F) i t x v| ≤ R * tail v) →
      (∀ i t, t ∈ Ico 0 T → ∀ x v,
        |Pulse.dx (pulse ε T H F) i t x v - leading ε T t * Pulse.dx H i t x v| ≤
          A * (narrow ε T order t x v + narrow ε T decayP t x v)) →
      ∀ i t, t ∈ Ico 0 T → Control ε T t (defect ε T H F i t) C := by
  obtain ⟨D,hD,hd⟩ := dx_background hg hV
  let C := B + B + (R + D) + (A + A)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C, hc, fun {a H F} ha h hb hr he i t ht => ?_⟩
  obtain ⟨h₁, h₂⟩ := hb t ht i
  refine ⟨_, (h₁.add h₂).widen (by unfold C; linarith), fun x v => ?_, fun x v => ?_⟩
  · simp only [Pi.add_apply]
    refine (abs_add_le _ _).trans ((add_le_add (hr i t ht x v) (hd a ha i t ht x v)).trans ?_)
    unfold tail
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by unfold C; linarith) (tail_pos _).le
  · rw [dx_split h hg ha hV ht]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((he i t ht x v).trans ?_))
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (narrow_order ε T t x v)) hA.le).trans ?_
    unfold order
    rw [mul_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by unfold C; linarith) (narrow_pos _ _ _ _ _ _).le

/-- The two pieces of the phase error can be controlled uniformly for all times. -/
theorem defect_control (hg : Regular.RegularFamily ε V G) (ha : a ∈ Regular.parameters ε)
    (hV : T ≤ V) (h : Perturb.Output ε T (G a) H F)
    (hi : Moments.Integrated T (G a) (remainder ε T (G a) H F)) :
    ∃ C > (0 : ℝ), ∀ i t, t ∈ Ico 0 T → Control ε T t (defect ε T H F i t) C := by
  obtain ⟨B, hB, hb⟩ := hi
  obtain ⟨R, hR, hr⟩ := h.remainder_bound
  obtain ⟨A, hA, he⟩ := h.error
  obtain ⟨C,hC,hc⟩ := uniform_defect hg hV hB hR hA
  exact ⟨C,hC,hc ha h (fun t ht => (hb t ht).2.2) hr he⟩

end BoltzmannBlowup.Fluid.Current
