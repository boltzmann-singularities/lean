module

public import BoltzmannBlowup.Fluid.Spectral.CollisionMode
public import BoltzmannBlowup.Fluid.LerayEntropy.Gram

/-!
# Stress of the five-mode projection

For the momentum equation in Remark 4 after `sec:conclude`,
`stress_P` computes the traceless stress of the projected square.
The radial terms vanish by isotropy, and the odd terms by parity.
The coefficient of momentum in `relative_P_momentum` is one half
because the fluctuation is taken at the square-root level.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Spectral

open LerayEntropy (gaussian_six_tensor gaussian_stress_pair momentum delta axes)
open Expansion
open scoped RealInnerProductSpace

private theorem energy_square_stress (a b : Vel) :
    Gaussian (fun v => (‖v‖ ^ 2) ^ 2 * stress a b v) 0 := by
  have h : Gaussian (fun v : Vel => ‖v‖ ^ 2 * ‖v‖ ^ 2 * ‖v‖ ^ 2) 105 := by
    have hh := Mean.sum Finset.univ fun (i : Fin 3) _ =>
      gaussian_six_tensor (axis i) (axis i)
    refine hh.congr ?_ ?_
    · intro v
      simp_rw [inner_axis, EuclideanSpace.real_norm_sq_eq v, Finset.mul_sum]
      simp only [← mul_assoc, sq]
    · norm_num [norm_axis]
  refine ((gaussian_six_tensor a b).sub (h.scale (⟪a,b⟫ / 3))).congr ?_ ?_
  · intro v
    unfold stress
    ring
  · ring

private theorem radial_stress (a b : Vel) (r c : ℝ) :
    Gaussian (fun v => stress a b v * (r + c * ‖v‖ ^ 2) ^ 2) 0 := by
  have h := (((gaussian_stress a b).scale (r ^ 2)).add
    ((gaussian_energy_stress a b).scale (2*r*c))).add
      ((energy_square_stress a b).scale (c ^ 2))
  exact h.congr (fun _ => by ring) (by ring)

private theorem odd_stress (a b u : Vel) (r c : ℝ) :
    Gaussian (fun v => stress a b v * (r + c * ‖v‖ ^ 2) * ⟪v,u⟫) 0 := by
  refine gaussian_odd ?_ ?_
  · exact ((temperate_stress a b).mul ((Function.HasTemperateGrowth.const r).add
      ((Function.HasTemperateGrowth.const c).mul
        (Function.hasTemperateGrowth_norm_sq Vel)))).mul (temperate_inner_right u)
  · intro v
    simp [stress]

private theorem projected_stress (a b u : Vel) (r c : ℝ) :
    Gaussian (fun v => stress a b v * (r + c * ‖v‖ ^ 2 + ⟪v,u⟫ / 2) ^ 2)
      (stress a b u / 2) := by
  have h := (gaussian_stress_pair a b u u).add
    ((gaussian_energy_stress a b).scale (⟪u,u⟫ / 3))
  refine (((radial_stress a b r c).add (odd_stress a b u r c)).add
    (h.scale (1/4))).congr ?_ ?_
  · intro v
    unfold stress
    ring
  · rw [stress,real_inner_self_eq_norm_sq,real_inner_comm a u,real_inner_comm b u]
    ring

/-- The projected relative fluctuation is affine in kinetic energy,
with velocity coefficient equal to half the physical momentum. -/
theorem relative_P_momentum (H : Vel → ℝ) :
    ∃ r c : ℝ, ∀ v : Vel, relative (P H) v =
      r + c * ‖v‖ ^ 2 + ⟪v,WithLp.toLp 2 (momentum H)⟫ / 2 := by
  let b (i : Fin 5) := ∫ v, basis i v * H v
  have hb (i : Fin 3) : momentum H i = 2 * ∫ v : Vel, v i * sqrtM v * H v := by
    rw [momentum,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => by ring)
  refine ⟨b 0 - 3 * (b 4 / Real.sqrt 6),b 4 / Real.sqrt 6,fun v => ?_⟩
  rw [relative_P]
  simp [b,PiLp.inner_apply,Fin.sum_univ_succ,hb,basis,mode,thermal]
  ring

/-- The stress of the macroscopic square is one half the traceless
momentum tensor, including on the diagonal. -/
theorem stress_P (H : Vel → ℝ) (i j : Fin 3) :
    (∫ v, stress (axis i) (axis j) v * P H v ^ 2) =
      (momentum H i * momentum H j - delta i j * (∑ k, momentum H k ^ 2) / 3) / 2 := by
  let u : Vel := WithLp.toLp 2 (momentum H)
  obtain ⟨r,c,hc⟩ := relative_P_momentum H
  have h := (projected_stress (axis i) (axis j) u r c).integral
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun v => ?_)) (h.trans ?_)
  · dsimp only [u]
    rw [← hc v,← sqrtM_sq,← sqrtM_relative (P H) v]
    ring
  · rw [stress,inner_axis,inner_axis,axes,EuclideanSpace.real_norm_sq_eq]

end BoltzmannBlowup.Fluid.Spectral
