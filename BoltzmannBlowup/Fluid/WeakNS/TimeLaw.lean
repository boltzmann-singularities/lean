module

public import BoltzmannBlowup.Fluid.WeakNS.TimeTests

/-!
# Integrating a distributional time equation

A continuous function on a closed time interval with zero distributional
derivative is constant, including at the endpoints. Applied to a
difference with the primitive of a continuous rate, this provides
the integrated law needed to reconstruct the velocity in `eq:NS`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.WeakNS

variable {S t : ℝ} {f g φ : ℝ → ℝ}

private theorem test_unit (hS : 0 < S) :
    ∃ φ, TimeTest S φ ∧ (∫ t in Icc 0 S, φ t) = 1 := by
  have he : ∃ ψ, TimeTest S ψ ∧ (∫ t in Icc 0 S, ψ t) ≠ 0 := by
    by_contra! hn
    have hh := time_zero hS (continuousOn_const (c := (1:ℝ))) fun ψ hψ => by
      simpa only [mul_one] using hn ψ hψ
    exact one_ne_zero (hh (left_mem_Icc.mpr hS.le))
  obtain ⟨ψ,hψ,hi⟩ := he
  let c := (∫ t in Icc 0 S, ψ t)⁻¹
  refine ⟨fun t => c * ψ t,⟨contDiff_const.mul hψ.smooth,hψ.compact.mul_left,
    tsupport_mul_subset_right.trans hψ.inside⟩,?_⟩
  rw [integral_const_mul]
  exact inv_mul_cancel₀ hi

/-- A continuous function with zero distributional derivative on the
open interval agrees with its initial value throughout the closed one. -/
theorem time_constant (hS : 0 < S) (hf : ContinuousOn f (Icc 0 S))
    (hz : ∀ φ, TimeTest S φ → (∫ t in Icc 0 S, deriv φ t * f t) = 0)
    (ht : t ∈ Icc 0 S) : f t = f 0 := by
  obtain ⟨ψ,hψ,h₁⟩ := test_unit hS
  let c := ∫ t in Icc 0 S, ψ t * f t
  have he : EqOn (fun t => f t - c) 0 (Icc 0 S) := by
    refine time_zero hS (hf.sub continuousOn_const) ?_
    intro φ hφ
    let d := ∫ t in Icc 0 S, φ t
    have hi := hφ.smooth.continuous.continuousOn (s := Icc 0 S)
    have hj := hψ.smooth.continuous.continuousOn (s := Icc 0 S)
    obtain ⟨η,hη,hη'⟩ := (hφ.sub_mul hψ d).primitive hS (by
      rw [integral_sub hi.integrableOn_Icc (hj.integrableOn_Icc.const_mul d),
        integral_const_mul,h₁,mul_one]
      exact sub_self d)
    have hh := hz η hη
    simp only [hη',sub_mul,mul_assoc] at hh
    have hi' : IntegrableOn (fun t => φ t * f t) (Icc 0 S) := (hi.mul hf).integrableOn_Icc
    have hj' : IntegrableOn (fun t => ψ t * f t) (Icc 0 S) := (hj.mul hf).integrableOn_Icc
    rw [integral_sub hi' (hj'.const_mul d),
      integral_const_mul] at hh
    simp only [mul_sub]
    rw [integral_sub hi' (hi.integrableOn_Icc.mul_const c),
      integral_mul_const]
    exact hh
  exact (sub_eq_zero.mp (he ht)).trans (sub_eq_zero.mp (he (left_mem_Icc.mpr hS.le))).symm

/-- A continuous function with a continuous distributional time
derivative satisfies the integrated law from time zero. -/
theorem time_law (hS : 0 < S) (hf : ContinuousOn f (Icc 0 S))
    (hg : ContinuousOn g (Icc 0 S))
    (hw : ∀ φ, TimeTest S φ →
      (∫ t in Icc 0 S, deriv φ t * f t + φ t * g t) = 0)
    (ht : t ∈ Icc 0 S) : f t - f 0 = ∫ s in Icc 0 t, g s := by
  let p := fun r => ∫ s in Icc 0 r, g s
  have hd (r) (hr : r ∈ Icc 0 S) : HasDerivWithinAt p (g r) (Icc 0 S) r :=
    Regular.derivWithin_timeIntegral hg hr
  have hp : ContinuousOn p (Icc 0 S) := fun r hr => (hd r hr).continuousWithinAt
  have hz : ∀ φ, TimeTest S φ → (∫ r in Icc 0 S, deriv φ r * (f r - p r)) = 0 := by
    intro φ hφ
    have h₁ := hφ.smooth.continuous.continuousOn (s := Icc 0 S)
    have h₂ := (hφ.smooth.continuous_deriv (by simp)).continuousOn (s := Icc 0 S)
    have he := Pressure.integrated (h₁.mul hp) ((h₂.mul hp).add (h₁.mul hg))
      (fun r hr => ((hφ.smooth.differentiable (by simp) r).hasDerivAt.mul
        ((hd r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2))))
      (right_mem_Icc.mpr hS.le)
    have h0 : φ 0 = 0 := by
      by_contra h
      exact (hφ.mem h).1.false
    have hs : φ S = 0 := by
      by_contra h
      exact (hφ.mem h).2.false
    simp only [Pi.mul_apply,Pi.add_apply,hs,h0,zero_mul,sub_self] at he
    have hh := hw φ hφ
    have hi : IntegrableOn (fun t => φ t * g t) (Icc 0 S) := (h₁.mul hg).integrableOn_Icc
    have hj : IntegrableOn (fun t => deriv φ t * p t) (Icc 0 S) :=
      (h₂.mul hp).integrableOn_Icc
    have hk : IntegrableOn (fun t => deriv φ t * f t) (Icc 0 S) :=
      (h₂.mul hf).integrableOn_Icc
    rw [integral_add hj hi] at he
    rw [integral_add hk hi] at hh
    simp only [mul_sub]
    rw [integral_sub hk hj]
    linarith only [hh,he]
  have he := time_constant hS (hf.sub hp) hz ht
  have hp0 : p 0 = 0 := by simp [p]
  change f t - p t = f 0 - p 0 at he
  rw [hp0,sub_zero] at he
  change f t - f 0 = p t
  linarith only [he]

end BoltzmannBlowup.Fluid.WeakNS
