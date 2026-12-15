module

public import BoltzmannBlowup.Fluid.Perturb.Increment
public import BoltzmannBlowup.Fluid.Mild.Basic
public import BoltzmannBlowup.Fluid.Space.Sobolev

/-!
# Initial bounds for spatial differences

At time zero in `eq:datum`, the regular gas is rapidly decreasing
in velocity. The narrow packet admits the first derivative bound in
`eq:data`. A local mean-value estimate suffices for small displacements.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid.Perturb

open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

open Mild

variable {ε T U B c δ t b : ℝ} {H F : Gas} {G : ℝ → Gas} {d : Bool}

/-- At fixed velocity, we may use the derivative of the full phase slice. -/
theorem spatial_le_phase {f : Vel → Vel → ℝ} (hf : Differentiable ℝ (Function.uncurry f))
    (x v : Vel) :
    ‖fderiv ℝ (fun y => f y v) x‖ ≤ ‖fderiv ℝ (Function.uncurry f) (x,v)‖ := by
  have h := (hf (x,v)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const v x))
  change ‖fderiv ℝ (Function.uncurry f ∘ fun y => (id y,v)) x‖ ≤ _
  rw [h.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  simpa [Prod.norm_def] using (fderiv ℝ (Function.uncurry f) (x,v)).le_opNorm (y,0)

/-- Restrict differentiability of a phase function to a space slice. -/
theorem spatial_differentiable {f : Vel → Vel → ℝ}
    (hf : Differentiable ℝ (Function.uncurry f)) (v : Vel) :
    Differentiable ℝ (fun y => f y v) := hf.comp (differentiable_id.prodMk (differentiable_const v))

private theorem regular_jet (h : Regular.RegularFamily ε U G) (m : ℕ) :
    ∃ D > (0:ℝ), ∀ b ∈ Regular.parameters ε, ∀ t ∈ Icc 0 U, ∀ x v,
      ‖iteratedFDeriv ℝ m (Function.uncurry (G b t)) (x,v)‖ ≤ D * bracket v ^ (-(9:ℝ)/2) := by
  obtain ⟨C,hC,hb⟩ := h.velocity m 5
  refine ⟨C+1, by positivity, fun a ha t ht x v => ?_⟩
  have hv := bracket_pos v
  calc
    _ ≤ C * (bracket v ^ (5:ℕ))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact hb a ha t ht (x,v)
    _ ≤ _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hv.le, neg_div]
      exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (decay_mono (by norm_num) _)
        (by positivity) (by positivity)

/-- The regular gas and its first spatial derivatives have a uniform polynomial bound. -/
theorem regular_bounds (h : Regular.RegularFamily ε U G) :
    ∃ D > (0:ℝ), ∀ b ∈ Regular.parameters ε, ∀ t ∈ Icc 0 U, ∀ x v,
      |G b t x v| ≤ D * bracket v ^ (-(9:ℝ)/2) ∧
      ‖fderiv ℝ (fun y => G b t y v) x‖ ≤ D * bracket v ^ (-(9:ℝ)/2) := by
  obtain ⟨D,hD,hd⟩ := regular_jet h 0
  obtain ⟨E,hE,he⟩ := regular_jet h 1
  refine ⟨max D E, lt_max_of_lt_left hD, fun a ha t ht x v => ?_⟩
  have hv := bracket_pos v
  constructor
  · simpa only [norm_iteratedFDeriv_zero, Function.uncurry_apply_pair, Real.norm_eq_abs] using
      (hd a ha t ht x v).trans (mul_le_mul_of_nonneg_right (le_max_left D E) (by positivity))
  · refine (spatial_le_phase ((h.phase a ha t ht).differentiable (by simp)) x v).trans ?_
    rw [← norm_iteratedFDeriv_one]
    exact (he a ha t ht x v).trans (mul_le_mul_of_nonneg_right (le_max_right D E) (by positivity))

/-- The operator norm of the derivative of a free packet has the N_q bound. -/
theorem free_derivative (h : Pulse.Bounds ε T δ d H) (t : ℝ) (x v : Vel) :
    ‖fderiv ℝ (fun y => H t y v) x‖ ≤ 3 * δ * narrow ε T decayQ t x v := by
  refine (norm_le_sum_axis _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 3, δ * narrow ε T decayQ t x v := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Real.norm_eq_abs]
      exact h.gradient i t x v
    _ = _ := by simp [mul_assoc]

/-- An initial derivative bound for the compensated perturbation. -/
theorem initial_derivative (hG : Regular.RegularFamily ε U G) (ha : b ∈ Regular.parameters ε)
    (hU : 0 ≤ U) (hδ : 0 ≤ δ) (hH : Pulse.Bounds ε T δ d H)
    (hF : Perturbation ε T U B c δ d (G b) H F) :
    ∃ D > (0:ℝ), ∀ x v,
      DifferentiableAt ℝ (fun y => F 0 y v) x ∧
      ‖fderiv ℝ (fun y => F 0 y v) x‖ ≤ D * weight ε T 0 x v := by
  obtain ⟨D,hD,hd⟩ := regular_bounds hG
  let E := Real.exp (T / ε ^ 2)
  have he : 0 < E := Real.exp_pos _
  have ht : (0 : ℝ) ∈ Icc 0 U := left_mem_Icc.mpr hU
  refine ⟨D + E * (3*δ), by positivity, fun x v => ?_⟩
  have h₁ := spatial_differentiable ((hG.phase b ha 0 ht).differentiable (by simp)) v
  have h₂ := spatial_differentiable ((hH.smooth 0).differentiable (by simp)) v
  have eq : (fun y => F 0 y v) = (fun y => G b 0 y v) + E • (fun y => H 0 y v) :=
    funext fun y => hF.initial y v
  rw [eq]
  refine ⟨(h₁ x).add ((h₂ x).const_smul _), ?_⟩
  rw [fderiv_add (h₁ x) ((h₂ x).const_smul E), fderiv_const_smul (h₂ x)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg he.le, add_mul, mul_assoc E]
  refine add_le_add ((hd b ha 0 ht x v).2.trans ?_)
    (mul_le_mul_of_nonneg_left ((free_derivative hH 0 x v).trans ?_) he.le)
  · exact mul_le_mul_of_nonneg_left
      ((power_le_envelope _ _ _ _ _).trans (envelope_le_weight _ _ _ _ _)) hD.le
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (tail_pos _).le) (by positivity)

private theorem displacement_small {f : Vel → ℝ} {D : ℝ} (hD : 0 ≤ D) {x y v : Vel}
    (hf : ∀ z, DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ D * weight ε T t z v)
    (h : bracket v ^ transportB * ‖y-x‖ ≤ 1) :
    |f x - f y| ≤ 256 * D * ‖y-x‖ * weight ε T t x v := by
  let R := ‖y-x‖
  have hx : x ∈ Metric.closedBall x R := Metric.mem_closedBall_self (norm_nonneg _)
  have hy : y ∈ Metric.closedBall x R := by rw [Metric.mem_closedBall, dist_eq_norm]
  have hb : ∀ z ∈ Metric.closedBall x R, ‖fderiv ℝ f z‖ ≤ D * (256 * weight ε T t x v) := by
    intro z hz
    refine (hf z).2.trans (mul_le_mul_of_nonneg_left (weight_shift ?_) hD)
    rw [Metric.mem_closedBall,dist_eq_norm] at hz
    exact (mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg (bracket_pos v).le _)).trans h
  have H := (convex_closedBall x R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hf z).1) hb hx hy
  rw [Real.norm_eq_abs, abs_sub_comm] at H
  exact H.trans_eq (by ring)

/-- The initial derivative bound converts to a global estimate for every displacement. -/
theorem initial_increment (hG : Regular.RegularFamily ε U G) (ha : b ∈ Regular.parameters ε)
    (hU : 0 ≤ U) (hδ : 0 ≤ δ) (hB : 0 < B) (hH : Pulse.Bounds ε T δ d H)
    (hF : Perturbation ε T U B c δ d (G b) H F) :
    ∃ D ≥ B, ∀ x y v,
      |F 0 x v - F 0 y v| ≤ D * ‖y-x‖ * (weight ε T 0 x v + weight ε T 0 y v) := by
  obtain ⟨D, hD, hd⟩ := initial_derivative hG ha hU hδ hH hF
  let C := max B (256*D)
  have hc : B ≤ C := le_max_left _ _
  have hc' : 256*D ≤ C := le_max_right _ _
  refine ⟨C,hc,fun x y v => ?_⟩
  have hv := weight_pos ε T 0 x v
  have hw := weight_pos ε T 0 y v
  rcases le_total (bracket v ^ transportB * ‖y-x‖) 1 with h|h
  · refine (displacement_small hD.le (x := x) (f := fun z => F 0 z v)
      (fun z => hd z v) h).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right hc' (norm_nonneg _))
      (le_add_of_nonneg_right hw.le) hv.le (mul_nonneg (hB.le.trans hc) (norm_nonneg _))
  · have he (a b : Vel) (hab : 1 ≤ bracket v ^ transportB * ‖b-a‖) :
        |F 0 a v| ≤ C * ‖b-a‖ * weight ε T 0 a v := by
      rw [mul_assoc]
      exact (hF.bound 0 (left_mem_Icc.mpr hU) a v).trans (mul_le_mul hc
        (envelope_le_displacement hab) (Gain.envelope_pos _ _ _ _ _).le (hB.le.trans hc))
    have he' := he y x (by rwa [norm_sub_rev])
    rw [norm_sub_rev] at he'
    rw [mul_add]
    exact (abs_sub _ _).trans (add_le_add (he x y h) he')

end BoltzmannBlowup.Fluid.Perturb
