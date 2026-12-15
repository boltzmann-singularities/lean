module

public import BoltzmannBlowup.Fluid.Moments.Decay

/-!
# Integrability of the signed collision source

The proof of `th:main` (i) in `sec:perturbation` requires the signed
source, with two velocity moments, to be integrable over all space and
time. The subtraction of the homogeneous equilibrium must be made before
estimating the source. Neither gain nor loss alone has the analogous global
property.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Moments

/-- A solution with the uniform estimates needed in the trace argument. -/
structure Control (ε T U B c D : ℝ) (F : Gas) : Prop extends Mild.Solution ε T U B F where
  /-- Positive Knudsen number. -/
  knudsen : 0 < ε
  /-- Nonnegative focusing time. -/
  focus : 0 ≤ T
  /-- Nonnegative endpoint. -/
  endpoint : 0 ≤ U
  /-- Slab of validity of the gain bounds. -/
  slab : U ≤ T + 1
  /-- Upper constant is nonnegative. -/
  radius : 0 ≤ B
  /-- Strictly positive lower constant. -/
  floor_pos : 0 < c
  /-- Lower Gaussian bound allowing temperatures below that of the reference. -/
  lower : ∀ t ∈ Icc 0 U, ∀ x v, c * thermalTail c v ≤ F t x v
  /-- The uniform global moment estimate after subtracting the gas. -/
  phase : ∀ t ∈ Icc 0 U, Bound 2 (F t - equilibrium) D

variable {ε T U B c D A : ℝ} {F : Gas}

namespace Control

/-- The global moment bound is nonnegative. -/
theorem nonneg (h : Control ε T U B c D F) : 0 ≤ D :=
  (h.phase 0 ⟨le_rfl,h.endpoint⟩).nonneg

/-- The solution is strictly positive at every point of the slab. -/
theorem positive (h : Control ε T U B c D F) {t : ℝ} (ht : t ∈ Icc 0 U) (x v : Vel) :
    0 < F t x v := (mul_pos h.floor_pos (thermalTail_pos _ _)).trans_le (h.lower t ht x v)

/-- Uniform unweighted upper bound. -/
theorem upper (h : Control ε T U B c D F) {t : ℝ} (ht : t ∈ Icc 0 U) (x v : Vel) :
    F t x v ≤ 2 * B :=
  ((le_abs_self _).trans (h.bound t ht x v)).trans
    ((mul_le_mul_of_nonneg_left (Gain.envelope_le_two ε T t x v) h.radius).trans_eq (mul_comm _ _))

/-- Closed interval continuity in the terminology of the mild construction. -/
theorem joint (h : Control ε T U B c D F) : Mild.Joint (Icc 0 U) F := h.continuous

/-- Measurability of the signed unscaled collision source with the
pointwise majorant for the characteristic integral. -/
theorem admissible (h : Control ε T U B c D F) :
    Mild.Source T U (fun t => collision (F t) (F t)) := by
  obtain ⟨K,hK⟩ := Mild.kernel_bounds h.knudsen h.focus h.slab
  have hs := (hK.signed_source h.knudsen h.radius h.toSolution.weighted).const_mul (ε ^ 2)
  have he : (fun t x v => ε ^ 2 * Mild.signed ε F t x v) =
      fun t => collision (F t) (F t) := by
    funext t x v
    rw [Mild.signed, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h.knudsen.ne'), one_mul]
    rfl
  rw [← he]
  exact hs

/-- Finite phase estimate of the signed collision at every regular time. -/
theorem source_bound (h : Control ε T U B c D F) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Mild.regularTimes T U,
      Bound 2 (collision (F t) (F t)) (K * timeWeight T t) := by
  obtain ⟨C,hC⟩ := Mild.kernel_bounds h.knudsen h.focus h.slab
  have hB := h.radius
  have hD := h.nonneg
  have hp := hC.pos
  have hm := equilibrium_moment.nonneg
  refine ⟨4 * (B*C + 2*moment 2 M) * D, by positivity, fun t ht => ?_⟩
  have hb := (h.phase t ht.1).perturb (h.joint.phase ht.1).measurable equilibrium_meas
    (weighted_mass hC h.radius h.toSolution.weighted ht) (fun _ => equilibrium_moment)
    zero_le_two le_rfl
  rw [collision_equilibrium, sub_zero] at hb
  refine hb.widen ?_
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Gain.timeWeight_one ht.2) hm) hD]

/-- Global spacetime integrability of the source with the full second moment. -/
theorem source (h : Control ε T U B c D F) :
    Integrable (fun p : ℝ × Phase => phaseWeight 2 (collision (F p.1) (F p.1)) p.2)
      ((volume.restrict (Icc 0 U)).prod (volume.prod volume)) := by
  obtain ⟨K,_,hk⟩ := h.source_bound
  exact (phase_bounds (source_meas h.admissible)
    ((Gain.integrableOn_timeWeight T 0 U).const_mul K)
    ((Mild.ae_regularTimes T U).mono hk)).1

/-- Uniform local mass bound off the focus. -/
theorem mass_bound (h : Control ε T U B c D F) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Mild.regularTimes T U, ∀ x,
      VBound 0 (F t x) (K * timeWeight T t) := by
  obtain ⟨C,hC⟩ := Mild.kernel_bounds h.knudsen h.focus h.slab
  refine ⟨B*C, mul_nonneg h.radius hC.pos.le, fun t ht x => ?_⟩
  rw [mul_assoc]
  exact weighted_mass hC h.radius h.toSolution.weighted ht x

/-- For each time the local second moment is finite almost everywhere.
No assertion at the single focusing spatial point is needed. -/
theorem local_moment (h : Control ε T U B c D F) {t : ℝ} (ht : t ∈ Icc 0 U) :
    ∀ᵐ x, VBound 2 (F t x) (moment 2 (F t x)) := by
  filter_upwards [(h.phase t ht).slices] with x hx
  have h₁ := hx.add equilibrium_moment
  have he : (F t - equilibrium) x + M = F t x := sub_add_cancel _ _
  rw [he] at h₁
  exact h₁.exact_norm

end Control

end BoltzmannBlowup.Fluid.Moments
