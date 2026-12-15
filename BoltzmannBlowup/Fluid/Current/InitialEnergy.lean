module

public import BoltzmannBlowup.Fluid.Current.Identification
public import BoltzmannBlowup.Fluid.LerayEntropy.Sharp

/-!
# Stability of the initial entropy inequality

For the energy matching at the end of Remark 4, `sec:conclude`, the
linearised square-root fluctuation prescribed by the initial velocity
receives the entire entropy budget. In `stability_pointwise` we retain
a positive quadratic error in the lower bound and pay a cubic Gaussian
remainder. The result `initial_budget` integrates the estimate.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Expansion

/-- Linearisation of the square root of a Maxwellian translated by
the macroscopic velocity. -/
def tangentMode (u v : Vel) := sqrtM v * ⟪v,u⟫ / 2

/-- Prescribed phase-space limit of the initial square-root perturbations. -/
def initialMode (u : Field) (z : Phase) := tangentMode (u 0 z.1) z.2

/-- A fixed cubic velocity weight for the initial remainder. -/
def cubicWeight (u : Field) (z : Phase) := ‖u 0 z.1‖^3 * (‖z.2‖^3 * M z.2)

variable {ε a T : ℝ} {u : Field} {G : Gas}

private theorem cubic_scaled (hε : 0 < ε) (v : Vel) (ha : 0 ≤ a) :
    let d := (Real.sqrt a - sqrtM v) / ε
    2 * d^2 * sqrtM v ≤ entropyTerm v a / ε^2 * sqrtM v + ε * |d|^3 := by
  intro d
  have he : Real.sqrt a - sqrtM v = ε * d := by unfold d; field_simp
  have h := entropy_cubic v ha
  dsimp only at h
  rw [he, abs_mul, abs_of_pos hε, mul_pow] at h
  rw [pow_succ |d|, sq_abs]
  field_simp
  linarith only [h]

/-- Pointwise stability of the sharp lower entropy inequality, including
vacuum and arbitrarily large velocities. -/
theorem stability_pointwise (hε : 0 < ε) (v w : Vel) (ha : 0 ≤ a) :
    let d := (Real.sqrt a - sqrtM v) / ε
    let r := tangentMode w v
    (d - r)^2 / 2 + 4 * (d*r) - 2*r^2 ≤
      entropyTerm v a / ε^2 + 64 * ε * (‖w‖^3 * (‖v‖^3 * M v)) := by
  intro d r
  have hv := sqrtM_pos v
  rcases le_total |d| (8 * |r|) with h | h
  · have hd : |d| ≤ 4 * sqrtM v * ‖v‖ * ‖w‖ := by
      unfold r tangentMode at h
      rw [abs_div _ (2:ℝ), abs_mul, abs_of_pos hv, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
      linarith only [h, mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v w) hv.le]
    have hm : |d|^3 ≤ 64 * (‖w‖^3 * (‖v‖^3 * M v)) * sqrtM v := by
      refine (pow_le_pow_left₀ (abs_nonneg _) hd 3).trans_eq ?_
      rw [← sqrtM_sq]
      ring
    have hc : 2 * d^2 * sqrtM v ≤ entropyTerm v a / ε^2 * sqrtM v + ε * |d|^3 :=
      cubic_scaled hε v ha
    apply le_of_mul_le_mul_right _ hv
    linarith only [hc, mul_le_mul_of_nonneg_left hm hε.le,
      mul_nonneg (sq_nonneg (d-r)) hv.le]
  · have hd : d^2 ≤ entropyTerm v a / ε^2 := by
      unfold d
      rw [div_pow]
      exact div_le_div_of_nonneg_right (sqrt_entropy v ha) (sq_nonneg ε)
    have hr := mul_le_mul_of_nonneg_left h (abs_nonneg d)
    rw [← sq, sq_abs] at hr
    have he := le_abs_self (d*r)
    rw [abs_mul] at he
    have hp := M_pos v
    have h₀ : 0 ≤ 64 * ε * (‖w‖^3 * (‖v‖^3 * M v)) := by positivity
    linarith only [hd, hr, he, sq_nonneg d, sq_nonneg r, h₀]

/-- Spatial coordinates of the initial velocity are continuous, compactly
supported, and square integrable. -/
theorem initial_component (hT : 0 < T) (hu : NS T u) (j : Fin 3) :
    Continuous (fun x => u 0 x j) ∧ HasCompactSupport (fun x => u 0 x j) ∧
      MemLp (fun x => u 0 x j) 2 volume := by
  obtain ⟨hc,hk⟩ := Parabolic.initial hT hu
  have hs := (EuclideanSpace.proj j : Vel →L[ℝ] ℝ).continuous.comp hc
  have hp := hk.comp_left (g := (EuclideanSpace.proj j : Vel →L[ℝ] ℝ)) (map_zero _)
  exact ⟨hs, hp, hs.memLp_of_hasCompactSupport hp⟩

/-- Representation of the initial mode by the three momentum tests. -/
theorem mode_sum (u : Field) (z : Phase) :
    4 * initialMode u z =
      ∑ i : Fin 3, u 0 z.1 i * (2 * sqrtM z.2 * z.2 i) := by
  simp only [initialMode, tangentMode, PiLp.inner_apply, Real.inner_apply, div_eq_mul_inv,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The prescribed initial mode is square integrable. -/
theorem mode_mem (hT : 0 < T) (hu : NS T u) :
    MemLp (initialMode u) 2 (volume.prod volume) := by
  have h (i : Fin 3) := phase_tensor (initial_component hT hu i).2.2 (momentum_mem i)
  have hi := (memLp_finsetSum Finset.univ fun i _ => h i).const_mul (1/4 : ℝ)
  refine hi.ae_eq (.of_forall fun z => ?_)
  simp only [← mode_sum]
  ring

/-- The Gaussian identity for the square norm of the initial mode. -/
theorem mode_energy (hT : 0 < T) (hu : NS T u) :
    (∫ z, initialMode u z ^ 2 ∂volume.prod volume) = (∫ x, ‖u 0 x‖ ^ 2) / 4 := by
  rw [integral_prod _ (mode_mem hT hu).integrable_sq, ← integral_div]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have he (v : Vel) : initialMode u (x,v) ^ 2 = ⟪v, u 0 x⟫ ^ 2 * M v / 4 := by
    rw [initialMode, tangentMode, div_pow, mul_pow, sqrtM_sq]
    ring
  simp_rw [he, integral_div, integral_inner_sq_mul_M]

/-- The cubic remainder is integrable globally in phase space. -/
theorem cubic_integrable (hT : 0 < T) (hu : NS T u) :
    Integrable (cubicWeight u) (volume.prod volume) := by
  obtain ⟨hc,hk⟩ := Parabolic.initial hT hu
  have hi : Integrable (fun x => ‖u 0 x‖^3) :=
    (show Continuous (fun x => ‖u 0 x‖^3) from hc.norm.pow 3).integrable_of_hasCompactSupport
      (hk.comp_left (g := fun v : Vel => ‖v‖^(3:ℕ)) (by simp))
  exact hi.mul_prod (integrable_norm_pow_mul_M 3)

/-- The scaled initial entropy controls the square difference of the
initial fluctuation and its limit with a vanishing remainder. -/
theorem initial_budget (hT : 0 < T) (hu : NS T u) (hG : Renormalized ε 0 0 G) :
    let d := Function.uncurry (fluct ε G 0)
    (∫ z, (d z - initialMode u z)^2 ∂volume.prod volume) / 2 +
        4 * (∫ z, d z * initialMode u z ∂volume.prod volume) -
        2 * (∫ z, initialMode u z ^ 2 ∂volume.prod volume) ≤
      (ε^2)⁻¹ * entropy (G 0) +
        64 * ε * (∫ z, cubicWeight u z ∂volume.prod volume) := by
  intro d
  have ht : (0:ℝ) ∈ Icc 0 0 := ⟨le_rfl, le_rfl⟩
  have hd : MemLp d 2 (volume.prod volume) := (fluct_slice hG ht).memLp
  have hr := mode_mem hT hu
  have hi : Integrable (fun z => (d z - initialMode u z)^2) (volume.prod volume) :=
    (hd.sub hr).integrable_sq
  have hj : Integrable (fun z => d z * initialMode u z) (volume.prod volume) :=
    hd.integrable_mul hr
  have hk := hG.entropy_law.finite 0 ht
  rw [entropy, ← div_eq_inv_mul, ← integral_div, ← integral_const_mul,
    ← integral_const_mul, ← integral_div, ← integral_const_mul,
    ← integral_add (hi.div_const 2) (hj.const_mul 4),
    ← integral_sub _ (hr.integrable_sq.const_mul 2),
    ← integral_add (hk.div_const _) ((cubic_integrable hT hu).const_mul _)]
  · refine integral_mono_ae (((hi.div_const 2).add (hj.const_mul 4)).sub
      (hr.integrable_sq.const_mul 2)) ((hk.div_const _).add
        ((cubic_integrable hT hu).const_mul _)) ?_
    filter_upwards [hG.nonnegative 0 ht] with z hz
    exact stability_pointwise hG.knudsen z.2 (u 0 z.1) hz
  · exact (hi.div_const 2).add (hj.const_mul 4)

end BoltzmannBlowup.Fluid.LerayEntropy
