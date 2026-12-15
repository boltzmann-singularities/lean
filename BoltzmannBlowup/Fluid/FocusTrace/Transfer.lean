module

public import BoltzmannBlowup.Fluid.FocusTrace.Basic
public import BoltzmannBlowup.Fluid.Conclusion.Density
public import BoltzmannBlowup.Fluid.Mild.Split

/-!
# The nonlinear perturbation preserves the moment rates

In `eq:split` the attenuated pulse stays between fixed positive
multiples of the free pulse and the remainder is uniformly integrable
with one velocity moment. At v = 0 the gain is bounded, so the density
rate transfers to the magnitude of the time derivative with its sign.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace BoltzmannBlowup.Fluid.FocusTrace

open Mild Gain

variable {ε T U B c δ a p : ℝ} {b : Bool} {G : ℝ → Gas} {H F : Gas} {j : ℕ}

private theorem weight_bound (hj : j ≤ 1) (v : Vel) :
    ‖v‖^j * bracket v ^ (-(9/2:ℝ)) ≤ bracket v ^ (-(7/2:ℝ)) := by
  have h := (pow_le_pow_left₀ (norm_nonneg v) (Pulse.norm_le_bracket v) j).trans
    (pow_le_pow_right₀ (Pulse.one_le_bracket v) hj)
  rw [pow_one] at h
  have hv := bracket_pos v
  refine (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hv.le _)).trans_eq ?_
  rw [show -(7/2:ℝ) = 1 + -(9/2:ℝ) by norm_num, Real.rpow_add hv, Real.rpow_one]

/-- The background and remainder together are bounded above by a common
integrable velocity profile, also after multiplication by the speed. -/
theorem majorant (hG : Regular.RegularFamily ε U G) (ha : a ∈ Regular.parameters ε)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hH : Pulse.Bounds ε T δ b H)
    (hF : Perturbation ε T U B c δ b (G a) H F) (hj : j ≤ 1) :
    ∃ g : Vel → ℝ, Integrable g ∧ ∀ t ∈ Icc 0 U, ∀ x v,
      weighted j F t x v ≤ g v + Real.exp (T/ε^2) * weighted j H t x v := by
  obtain ⟨_,D,-,-,hd⟩ := hG.gaussian
  let g (v : Vel) := D * (‖v‖^j * sqrtM v) + B*δ * bracket v ^ (-(7/2:ℝ))
  have hi : Integrable g := ((integrable_norm_pow_mul_sqrtM j).const_mul D).add
    ((integrable_bracket (by norm_num : (3:ℝ) < 7/2)).const_mul (B*δ))
  refine ⟨g,hi,fun t ht x v => ?_⟩
  have hA := (le_abs_self _).trans
    (pulse_le hH (fun s hs y w => (hF.positive s hs y w).le) ht x v).2
  have hR := (le_abs_self _).trans ((hF.remainder_bound _ ht x v).trans
    (mul_le_mul_of_nonneg_left (broad_le transportB_pos.le _ _ _) (mul_nonneg hB hδ)))
  have he : F t x v = G a t x v + remainder ε T (G a) H F t x v + pulse ε T H F t x v := by
    simp only [remainder, Pi.sub_apply]
    ring
  rw [weighted, he]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hd _ ha t ht x v).2 hR) hA)
    (pow_nonneg (norm_nonneg v) j)).trans ?_
  unfold g weighted
  linarith only [mul_le_mul_of_nonneg_left (weight_bound hj v) (mul_nonneg hB hδ)]

/-- Finiteness of free moments transfers through the integrated error estimate. -/
theorem finite_of_bound
    (hF : Perturbation ε T U B c δ b (G a) H F) {g : Vel → ℝ}
    (hg : Integrable g) {t : ℝ} (ht : t ∈ Icc 0 U) {x : Vel}
    (hb : ∀ v, weighted j F t x v ≤ g v + Real.exp (T/ε^2) * weighted j H t x v)
    (hi : Integrable (weighted j H t x)) : Integrable (weighted j F t x) := by
  have hm : Measurable (weighted j F t x) :=
    (continuous_norm.pow j).measurable.mul (hF.toSolution.weighted.joint.measurable ht x)
  refine (hg.add (hi.const_mul (Real.exp (T/ε^2)))).mono' hm.aestronglyMeasurable (.of_forall fun v => ?_)
  have hs : 0 ≤ weighted j F t x v :=
    mul_nonneg (pow_nonneg (norm_nonneg _) _) (hF.positive _ ht x v).le
  rw [Real.norm_of_nonneg hs]
  exact hb v

/-- The regular gas and the collision remainder preserve the location of
the exceptional moment integrals for either incoming pulse. -/
theorem Slices.transfer (h : Slices T b H) (hT : 0 < T) (hU : T ≤ U)
    (hG : Regular.RegularFamily ε U G) (ha : a ∈ Regular.parameters ε)
    (hB : 0 ≤ B) (hc : 0 < c) (hδ : 0 ≤ δ) (hH : Pulse.Bounds ε T δ b H)
    (hF : Perturbation ε T U B c δ b (G a) H F) :
    Slices T b F := by
  constructor
  · intro t ht x hx j hj
    have ht' : t ∈ Icc 0 U := ⟨ht.1,ht.2.trans hU⟩
    obtain ⟨g,hg,hb⟩ := majorant hG ha hB hδ hH hF hj
    exact finite_of_bound hF hg ht' (hb _ ht' x) (h.finite _ ht x hx j hj)
  · intro j hs
    refine (h.terminal j hs).of_dominates hc fun v => ?_
    have hh := hF.retained T ⟨hT.le,hU⟩ 0 v
    exact hh.1.trans hh.2

/-- The nonlinear perturbed solution has all the endpoint moment estimates
of the corresponding free pulse. -/
theorem Observed.transfer (h : Observed T b H) (hT : 0 < T) (hU : T ≤ U)
    (hG : Regular.RegularFamily ε U G) (ha : a ∈ Regular.parameters ε)
    (hB : 0 ≤ B) (hc : 0 < c) (hδ : 0 ≤ δ) (hH : Pulse.Bounds ε T δ b H)
    (hF : Perturbation ε T U B c δ b (G a) H F) :
    Observed T b F := by
  have hslices := h.slices.transfer hT hU hG ha hB hc hδ hH hF
  refine ⟨hslices.finite,hslices.terminal,?_⟩
  intro j hj hs
  obtain ⟨g,hg,hb⟩ := majorant hG ha hB hδ hH hF hj
  refine (h.rates j hj hs).transfer (D := |∫ v, g v|) hc (Real.exp_pos (T/ε^2)) ?_
  filter_upwards [eventually_before hT] with t ht
  have ht' : t ∈ Icc 0 U := ⟨ht.1,ht.2.le.trans hU⟩
  have hi := h.finite t ⟨ht.1,ht.2.le⟩ 0 (Or.inl ht.2.ne) j hj
  have hf := finite_of_bound hF hg ht' (hb _ ht' 0) hi
  unfold moment
  constructor
  · refine (sub_le_self _ (abs_nonneg _)).trans ?_
    rw [← integral_const_mul]
    refine integral_mono (hi.const_mul c) hf fun v => ?_
    have hh := hF.retained t ht' 0 v
    rw [weighted, weighted, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hh.1.trans hh.2) (pow_nonneg (norm_nonneg _) _)
  have hl := integral_mono hf (hg.add (hi.const_mul (Real.exp (T/ε^2)))) (hb _ ht' 0)
  simp only [Pi.add_apply] at hl
  rw [integral_add hg (hi.const_mul _),integral_const_mul] at hl
  exact hl.trans (by rw [add_comm]; exact add_le_add_right (le_abs_self _) _)

/-- At the centre, any diverging density power law is also the power law
of the negative time derivative. -/
theorem loss_law (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U) (hB : 0 < B) (hc : 0 < c)
    (hF : Perturbation ε T U B c δ b (G a) H F)
    (hρ : Law T p (fun t => rho F t 0)) :
    Law T p (fun t => -deriv (fun s => F s 0 0) t) := by
  obtain ⟨C,_,hC⟩ := gainZero_uniform hF.toSolution hB.le
  have h₀ := M_pos 0
  have hi : 0 < (ε^2)⁻¹ := by positivity
  refine hρ.transfer (a := (ε^2)⁻¹ * (c * M 0)) (A := (ε^2)⁻¹ * (B*2))
    (D := (ε^2)⁻¹ * C) (by positivity) (by positivity) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT),
    hρ.tendsto.eventually (eventually_ge_atTop 0)] with t ht ht' hr
  have hto : t ∈ Ioo 0 T := ⟨ht',ht⟩
  have htu : t ∈ Icc 0 U := ⟨hto.1.le,hto.2.le.trans hU⟩
  have hl := hF.lower _ htu 0 0
  rw [thermalTail_zero] at hl
  have hu := (le_abs_self _).trans ((hF.bound _ htu 0 0).trans
    (mul_le_mul_of_nonneg_left (envelope_le_two _ _ _ _ _) hB.le))
  have hg := abs_le.mp (hC _ htu 0)
  rw [(zero_velocity_equation hF.toSolution hU hto 0).deriv]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hg.2 hi.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl hr) hi.le]
  · linarith only [mul_le_mul_of_nonneg_left hg.1 hi.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu hr) hi.le]

/-- Two-sided density rate in the concentrating branch. -/
theorem Observed.density (h : Observed T false F) :
    Law T (exponent false 0) (fun t => rho F t 0) := by
  rw [← funext (moment_zero F)]
  exact h.rates 0 (by norm_num) (by norm_num [growth,Pulse.densityPower])

/-- Quantitative conclusions for a perturbation, using the endpoint density
chosen by the intermediate value theorem in the bounded branch. -/
theorem result (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U)
    (hG : Regular.RegularFamily ε U G) (ha : a ∈ Regular.parameters ε)
    (hB : 0 < B) (hc : 0 < c) (hδ : 0 ≤ δ) (hH : Pulse.Bounds ε T δ b H)
    (hF : Perturbation ε T U B c δ b (G a) H F)
    (h : Observed T b H) (h₀ : b = true → rho F T 0 = 1) :
    Result T b F := by
  have h' := h.transfer hT hU hG ha hB.le hc hδ hH hF
  refine ⟨h',?_,?_⟩
  · rintro rfl
    exact loss_law hε hT hU hB hc hF h'.density
  rintro rfl
  have ht : T ∈ Icc 0 U := ⟨hT.le,hU⟩
  obtain ⟨g,hg,hl⟩ := bounded_majorant (T := T) (c := c) hG hB.le hδ
  exact ⟨hg.mono' (hF.toSolution.weighted.joint.measurable ht 0).aestronglyMeasurable
    (.of_forall (hl _ ha hF T ht 0)),h₀ rfl⟩

end BoltzmannBlowup.Fluid.FocusTrace
