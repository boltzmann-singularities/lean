module

public import BoltzmannBlowup.Fluid.Moments.Identity

/-!
# Spatial finite differences in weighted phase space

We prove the derivative part of `eq:integrated` by estimating
spatial differences before taking their limit. The smooth pulse
and regular background admit the required initial estimate by the
one-dimensional fundamental theorem and translation invariance.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.Moments

variable {A j t r : ℝ} {F : Gas}

/-- Forward spatial difference in coordinate direction i with displacement r. -/
def increment (i : Fin 3) (r : ℝ) (F : Gas) : Gas :=
  fun t x v => F t (x + r • axis i) v - F t x v

/-- Coordinate derivative along a straight line. -/
theorem line_deriv (hd : ∀ x v, DifferentiableAt ℝ (fun y => F t y v) x)
    (i : Fin 3) (x v : Vel) (s : ℝ) :
    HasDerivAt (fun u : ℝ => F t (x + u • axis i) v)
      (Pulse.dx F i t (x + s • axis i) v) s := by
  have hs := ((hasDerivAt_id' s).smul_const (axis i)).const_add x
  rw [one_smul] at hs
  exact (hd (x + s • axis i) v).hasFDerivAt.comp_hasDerivAt s
    (f := fun u => x + u • axis i) hs

/-- Fundamental theorem for an integrable coordinate derivative. -/
theorem increment_integral (hd : ∀ x v, DifferentiableAt ℝ (fun y => F t y v) x)
    (hr : 0 ≤ r) (i : Fin 3) (x v : Vel)
    (hi : IntegrableOn (fun s : ℝ => Pulse.dx F i t (x + s • axis i) v) (Icc 0 r)) :
    increment i r F t x v = ∫ s in Icc 0 r, Pulse.dx F i t (x + s • axis i) v := by
  have h := line_deriv hd i x v
  have hc : Continuous (fun u : ℝ => F t (x + u • axis i) v) :=
    continuous_iff_continuousAt.mpr fun s => (h s).continuousAt
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hc.continuousOn (fun s _ => h s)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hr).mpr hi)]
  simp only [zero_smul, add_zero, increment]

/-- A continuous upper bound for a possibly discontinuous derivative
can be integrated on a line. -/
theorem increment_le (hd : ∀ x v, DifferentiableAt ℝ (fun y => F t y v) x)
    (hr : 0 ≤ r) (i : Fin 3) (x v : Vel) {u : ℝ → ℝ}
    (hu : Continuous u) (h : ∀ s : ℝ, |Pulse.dx F i t (x + s • axis i) v| ≤ u s) :
    |increment i r F t x v| ≤ ∫ s in Icc 0 r, u s := by
  have hm : Measurable (fun s : ℝ => Pulse.dx F i t (x + s • axis i) v) := by
    have he := funext fun s => (line_deriv hd i x v s).deriv
    rw [← he]
    exact measurable_deriv _
  have hi : IntegrableOn u (Icc 0 r) := hu.continuousOn.integrableOn_Icc
  have hs : IntegrableOn (fun s : ℝ => Pulse.dx F i t (x + s • axis i) v) (Icc 0 r) :=
    hi.mono' hm.aestronglyMeasurable (ae_of_all _ h)
  rw [increment_integral hd hr i x v hs]
  exact norm_integral_le_of_norm_le (f := fun s => Pulse.dx F i t (x + s • axis i) v)
    hi (ae_of_all _ h)

/-- A constant bound on a segment integrates to the length times the bound. -/
theorem integral_segment (hr : 0 ≤ r) (A : ℝ) : (∫ _ in Icc 0 r, A) = r * A := by
  rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal
    (sub_nonneg.mpr hr), sub_zero, smul_eq_mul]

/-- A bound for a smooth gradient gives linear control of the finite differences. -/
theorem Bound.increment {i : Fin 3} (h : Bound j (Pulse.dx F i t) A)
    (hs : ContDiff ℝ ∞ (Function.uncurry (F t))) (hr : 0 ≤ r) :
    Bound j (Moments.increment i r F t) (r * A) := by
  let f (s : ℝ) (x v : Vel) := Pulse.dx F i t (x + s • axis i) v
  have hd := dx_continuous hs i
  have he : Moments.increment i r F t = fun x v => ∫ s in Icc 0 r, f s x v := by
    funext x v
    have hc := hd.comp (show Continuous (fun s : ℝ => (x + s • axis i,v)) by fun_prop)
    exact increment_integral (space_differentiable hs) hr i x v hc.continuousOn.integrableOn_Icc
  have hm : Measurable (fun p : ℝ × Phase => f p.1 p.2.1 p.2.2) :=
    (hd.comp (show Continuous (fun p : ℝ × Phase =>
      (p.2.1 + p.1 • axis i,p.2.2)) by fun_prop)).measurable
  have hi : IntegrableOn (fun _ => A) (Icc 0 r) := continuousOn_const.integrableOn_Icc
  rw [he, ← integral_segment hr]
  exact average hm hi (ae_of_all _ fun s => h.translate (s • axis i))

/-- Uniform Lipschitz control of finite differences passes to the actual
derivative by Fatou, pointwise on the entire spatial slice. -/
theorem Bound.of_increments {i : Fin 3}
    (hd : ∀ x v, DifferentiableAt ℝ (fun y => F t y v) x)
    (h : ∀ r : ℝ, 0 < r → Bound j (Moments.increment i r F t) (r * A)) :
    Bound j (Pulse.dx F i t) A := by
  obtain ⟨u,_,hu,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ht' : Tendsto u atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨ht, Eventually.of_forall hu⟩
  refine limit (u := fun n x v => (u n)⁻¹ * Moments.increment i (u n) F t x v)
    (fun n => ?_) (fun x v => ?_)
  · have hv := (h (u n) (hu n)).scale ((u n)⁻¹)
    rwa [abs_of_pos (inv_pos.mpr (hu n)), inv_mul_cancel_left₀ (hu n).ne'] at hv
  · have hv := (line_deriv hd i x v 0).tendsto_slope_zero_right.comp ht'
    simpa only [Function.comp_def, zero_add, zero_smul, add_zero, smul_eq_mul,
      Moments.increment] using hv

end BoltzmannBlowup.Fluid.Moments
