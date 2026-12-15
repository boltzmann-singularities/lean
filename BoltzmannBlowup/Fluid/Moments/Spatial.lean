module

public import BoltzmannBlowup.Fluid.Moments.Increments

/-!
# Mass bounds for the spatial differences

The local velocity mass of a first spatial difference is small
uniformly in position after division by its displacement and the
time majorant. This is where the pointwise derivative estimate of
`eq:control` enters the proof of `eq:integrated`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Moments

open BoltzmannBlowup.Fluid.Regular

variable {ε T U V B c D a δ t r : ℝ} {F H A : Gas} {G : ℝ → Gas} {b : Bool}

/-- Initial first differences have uniformly bounded weighted norm
after division by the displacement. -/
theorem initial_increment (hG : RegularFamily ε V G) (ha : a ∈ parameters ε)
    (hV : 0 ≤ V) (hδ : 0 ≤ δ) (hH : Pulse.Bounds ε T δ b H)
    (hF : ∀ x v, F 0 x v = G a 0 x v + Real.exp (T / ε ^ 2) * H 0 x v) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ i r, 0 < r → Bound (7 / 4) (increment i r F 0) (r * J) := by
  have h₀ : (0:ℝ) ∈ Icc 0 V := ⟨le_rfl,hV⟩
  obtain ⟨K,hK,h⟩ := regular_dx hG
  let E := Real.exp (T / ε ^ 2)
  have hE : 0 < E := Real.exp_pos _
  refine ⟨K + E*δ, by positivity, fun i r hr => ?_⟩
  have hg := ((h a ha 0 h₀ i).lower (show (7:ℝ)/4 ≤ 2 by norm_num)).increment
    (hG.phase a ha 0 h₀) hr.le
  have hh : Bound (7 / 4) (Pulse.dx H i 0) δ :=
    ⟨(dx_continuous (hH.smooth 0) i).measurable, (hH.gradient_moment i 0).1,
      (hH.gradient_moment i 0).2⟩
  have he : increment i r F 0 = increment i r (G a) 0 +
      (fun x v => E * increment i r H 0 x v) := by
    funext x v
    simp only [increment, Pi.add_apply, hF, E]
    ring
  rw [he]
  refine (hg.add ((hh.increment (hH.smooth 0) hr.le).scale E)).widen ?_
  rw [abs_of_pos hE]
  exact le_of_eq (by ring)

/-- Quantitative form of the uniform local mass estimate for finite differences. -/
def IncrementMass (T L : ℝ) (F : Gas) : Prop :=
  ∀ i r, 0 < r → ∀ t ∈ Ico 0 T, ∀ x,
    VBound 0 (increment i r F t x) (r * L * timeWeight T t)

/-- The mass estimate follows by integrating the derivative majorant
over the line segment and then over velocity. -/
theorem increment_mass (h : Control ε T U B c D F) (hTU : T ≤ U)
    (hs : Spatial ε T F A) : ∃ L : ℝ, 0 ≤ L ∧ IncrementMass T L F := by
  obtain ⟨C,hC,hc⟩ := Gain.mass_derivative h.knudsen h.focus
  obtain ⟨J,hJ,hj⟩ := hs.derivative
  refine ⟨J*C, by positivity, fun i r hr t ht x => ?_⟩
  let w (s : ℝ) (v : Vel) := narrow ε T decayQ t (x + s • axis i) v + bracket v ^ (-(7:ℝ)/2)
  let u (p : ℝ × Vel) := J * w p.1 p.2
  have hw (s : ℝ) : Gain.IntegralBound volume (w s) (C * timeWeight T t) :=
    hc t ⟨ht.1, ht.2.le.trans (le_add_of_nonneg_right zero_le_one)⟩ ht.2.ne (x+s • axis i)
  have hn (p : ℝ × Vel) : 0 ≤ u p :=
    mul_nonneg hJ.le (add_nonneg (Gain.narrow_pos _ _ _ _ _ _).le (weight_pos _ _).le)
  have hu : Continuous u := by
    have h₁ := (Gain.continuous_narrow ε T decayQ).comp
      (show Continuous (fun p : ℝ × Vel => (t,x + p.1 • axis i,p.2)) by fun_prop)
    have h₂ : Continuous (fun p : ℝ × Vel => bracket p.2 ^ (-(7:ℝ)/2)) :=
      (bracket_contDiff.continuous.comp continuous_snd).rpow_const
        (fun _ => Or.inl (bracket_pos _).ne')
    exact (h₁.add h₂).const_mul J
  have hi : IntegrableOn (fun _ => J * (C * timeWeight T t)) (Icc 0 r) :=
    continuousOn_const.integrableOn_Icc
  have hv (s : ℝ) : Integrable (fun v => u (s,v)) ∧
      (∫ v, u (s,v)) ≤ J * (C * timeWeight T t) := by
    have hm := (hu.comp (show Continuous (fun v : Vel => (s,v)) by fun_prop)).measurable
    have hb := (hw s).const_mul hJ.le
    exact ⟨hb.integrable hm, (le_abs_self _).trans hb.abs_le⟩
  obtain ⟨hi',hle⟩ := integrate_bounds hu.aestronglyMeasurable hn hi (ae_of_all _ hv)
  have hc' := h.joint.phase (show t ∈ Icc 0 U from ⟨ht.1,ht.2.le.trans hTU⟩)
  have hm : Measurable (increment i r F t x) :=
    (slice_meas hc'.measurable _).sub (slice_meas hc'.measurable _)
  refine VBound.of_le hm hi'.integral_prod_right (ae_of_all _ fun v => ?_) ?_
  · rw [vWeight, Real.rpow_zero, one_mul]
    exact increment_le (fun y v => (hs.differentiable t ht y v).1) hr.le i x v
      (hu.comp (show Continuous (fun s : ℝ => (s,v)) by fun_prop))
      (fun _ => hj _ _ ht _ _)
  · rw [← integral_prod_symm _ hi']
    rw [integral_segment hr.le] at hle
    exact hle.trans_eq (by ring)

end BoltzmannBlowup.Fluid.Moments
