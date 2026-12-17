module

public import Boltzmann.Construction.Continuity

/-!
# Uniform domination during changes of variables

The changes of variables in (4.3) `eq:commute` move all phase profiles by the
same flow. A bounded flow parameter preserves the velocity tail, and the Jacobian
times the radial coefficient has precisely the next radial coefficient as its
derivative in the scaling direction.

Main declarations
* `Fixed.hasDerivAt_dilation`
* `Fixed.carleman_dilation`
-/

@[expose] public section
noncomputable section
namespace Boltzmann
namespace Fixed

open MeasureTheory Set Fast

variable {p γ n δ t K C b : ℝ} {a : ℝ → ℝ} {f g : Gas}

/-- Pullback of the radial coefficient, including the volume factor. -/
def dilation (Z : TransportField) (b : ℝ) (a : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.exp (degree Z * b) ^ 3 * a (Real.exp (degree Z * b) * r)

/-- At parameter zero the kernel is unchanged. -/
@[simp] theorem dilation_zero (Z : TransportField) (a : ℝ → ℝ) :
    dilation Z 0 a = a := by funext r; simp [dilation]

/-- The displaced gain factor carries the same volume factor as the loss. -/
theorem gainFactor_dilation (Z : TransportField) (b : ℝ) (a : ℝ → ℝ) (r ρ : ℝ) :
    gainFactor (dilation Z b a) r ρ = Real.exp (degree Z * b) ^ 3 *
      gainFactor a (Real.exp (degree Z * b) * r) ρ := by
  unfold gainFactor dilation
  rw [← mul_assoc (Real.exp (degree Z * b)) r]
  ring

/-- The soft-potential bound remains uniform during bounded flow steps. -/
theorem dilation_control (Z : TransportField) (hb : |b| ≤ 1)
    (hl : -3 < γ) (hu : γ ≤ 0) (ha : RadialControl a γ K) :
    RadialControl (dilation Z b a) γ (27 * K) := by
  let c := Real.exp (degree Z * b)
  have hc : 0 < c := Real.exp_pos _
  have hK := ha.nonneg
  have hc' : c ^ 3 * c ^ γ ≤ 27 := by
    rw [← Real.rpow_ofNat, ← Real.rpow_add hc]
    apply (Real.rpow_le_rpow hc.le (dilation_le Z hb) (by norm_num; linarith :
      0 ≤ ((3 : ℕ) : ℝ) + γ)).trans
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (show ((3 : ℕ) : ℝ) + γ ≤ 3 by norm_num; linarith)).trans
    norm_num
  have he (r : ℝ) (hr : 0 ≤ r) : c ^ 3 * (K * (c * r) ^ γ) ≤ 27 * K * r ^ γ := by
    rw [Real.mul_rpow hc.le hr]
    exact (show c ^ 3 * (K * (c ^ γ * r ^ γ)) = c ^ 3 * c ^ γ * K * r ^ γ by ring).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hK) (by positivity))
  have hm := ha.measurable
  refine ⟨by unfold dilation; fun_prop, by positivity, ?_, ?_⟩
  · intro r hr
    rw [dilation, abs_mul, abs_of_pos (by positivity : 0 < Real.exp (degree Z * b) ^ 3)]
    exact (mul_le_mul_of_nonneg_left (ha.loss (mul_nonneg hc.le hr)) (by positivity)).trans (he r hr)
  · intro r ρ hr hρ
    rw [gainFactor_dilation, dilation, ← mul_sub, abs_mul,
      abs_of_pos (by positivity : 0 < Real.exp (degree Z * b) ^ 3)]
    have h₁ := mul_le_mul_of_nonneg_left (ha.variation (mul_nonneg hc.le hr) hρ)
      (pow_nonneg hc.le 3)
    rw [← mul_assoc] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right (he r hr) (sq_nonneg _))

/-- The dilation derivative at every flow parameter. -/
theorem hasDerivAt_dilation (Z : TransportField) (γ : ℝ) (hn : 0 < n)
    (j : ℕ) {r : ℝ} (hr : 0 ≤ r) (b : ℝ) :
    HasDerivAt (fun u => dilation Z u (radialWord γ n j) r)
      (degree Z * dilation Z b (radialWord γ n (j+1)) r) b := by
  have hd := ((hasDerivAt_id' b).const_mul (degree Z)).exp
  have h := (hasDerivAt_dilated_radialWord γ hn hr (Real.exp_pos (degree Z * b)) j).comp b hd
  convert h using 1
  · rfl
  unfold dilation
  ring

/-- Pullbacks of bounded inputs have a common tail on the entire parameter
interval. This estimate does not depend on the position x. -/
theorem tail_pull (hp : 0 ≤ p) (hC : 0 ≤ C) (hf : SliceBound p t C f)
    (Z : TransportField) (hb : |b| ≤ 1) (x : Vel) :
    Tail p (C * 7 ^ p) (pull Z b f t x) := by
  refine ⟨by positivity, fun v => ?_⟩
  unfold pull
  rw [mul_assoc]
  exact ((tail_of_slice hp hC hf _).bound _).trans (mul_le_mul_of_nonneg_left
    (inverse_bracket hp (by norm_num : (0 : ℝ) < 7) (flow_bracket_le Z t hb x v)) hC)

/-- The velocity pullback is continuous on each fixed slice. -/
theorem continuous_pull (hf : KernelSlice p t f) (Z : TransportField) (b : ℝ) (x : Vel) :
    Continuous (pull Z b f t x) := by
  have he : pull Z b f t x = fun v => f t (flow Z t b (x,0)).1
      ((flow Z t b (x,0)).2 + Real.exp (degree Z * b) • orthogonal Z b v) := by
    funext v
    unfold pull
    rw [← zero_add v, flow_add, zero_add]
  rw [he]
  exact (hf.velocity _).comp (by fun_prop)

/-- The transformed kernel acts on the two transformed profiles. -/
theorem carleman_dilation (Z : TransportField) (b t : ℝ) (x v : Vel)
    (a : ℝ → ℝ) (μ : Measure ℝ) (f g : Gas) :
    carleman a μ (f t (flow Z t b (x,v)).1) (g t (flow Z t b (x,v)).1)
        (flow Z t b (x,v)).2 =
      carleman (dilation Z b a) μ (pull Z b f t x) (pull Z b g t x) v := by
  rw [carleman_flow]
  unfold carleman dilation
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [mul_left_comm, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with ρ
  ring

end Fixed
end Boltzmann
