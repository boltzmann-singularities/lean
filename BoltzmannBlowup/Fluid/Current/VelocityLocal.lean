module

public import BoltzmannBlowup.Fluid.Current.VelocityTail
public import BoltzmannBlowup.Fluid.Global.Family
public import BoltzmannBlowup.Fluid.Hydro.Space

/-!
# Comparison of the two velocities before the singular time

The last assertion of Remark 4 in `sec:conclude` uses part (ii) of
`th:main` to identify a weak limit. The estimates `momentum_gap` and
`GlobalFamily.velocity_local` pass this convergence to local L¹
convergence of the square-root moment, uniformly before the focus.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid

open Averaging LerayEntropy

namespace LerayEntropy

variable {ε t : ℝ} {G : Gas} {x : Vel}

/-- The difference between the current and linear velocity moment in
a single spatial fibre costs the quadratic contribution. -/
theorem momentum_gap (hε : 0 < ε) (hp : ∀ v, 0 ≤ G t x v)
    (hi : Integrable (fun v => G t x v • v))
    (hm : MemLp (fluct ε G t x) 2 volume)
    (hq : Integrable (fun v => quadraticMoment ε G t (x,v)))
    (j : Fin 3) :
    |current ε G t x j - momentum (fluct ε G t x) j| ≤
      ∫ v, quadraticMoment ε G t (x,v) := by
  let L := (EuclideanSpace.proj j : Vel →L[ℝ] ℝ)
  have he : current ε G t x j = ε⁻¹ * ∫ v, L (G t x v • v) := by
    rw [L.integral_comp_comm hi]
    rfl
  have h₀ : (∫ v, L (M v • v)) = 0 := by
    rw [L.integral_comp_comm Expansion.integrable_M_smul, Expansion.integral_M_smul, map_zero]
  have h₁ : Integrable (fun v => 2 * sqrtM v * fluct ε G t x v * v j) := by
    refine ((momentum_mem j).integrable_mul hm).congr (.of_forall fun v => ?_)
    exact mul_right_comm _ _ _
  rw [he, ← sub_zero (∫ v, L (G t x v • v)), ← h₀, ← integral_sub
    (L.integrable_comp hi) (L.integrable_comp Expansion.integrable_M_smul),
    ← integral_const_mul, momentum]
  have hd : Integrable (fun v => ε⁻¹ * (L (G t x v • v) - L (M v • v))) :=
    ((L.integrable_comp hi).sub (L.integrable_comp Expansion.integrable_M_smul)).const_mul _
  rw [← integral_sub hd h₁, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hq (.of_forall fun v => ?_)
  change ‖ε⁻¹ * (G t x v * v j - M v * v j) -
    2 * sqrtM v * fluct ε G t x v * v j‖ ≤ _
  have ha := deviation_eq (G := G) (t := t) (x := x) hε (hp v)
  unfold deviation linearPart at ha
  rw [← sub_mul, ← mul_assoc, ← div_eq_inv_mul, ha, add_mul, add_sub_cancel_left,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hε.le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v j) (mul_nonneg hε.le (sq_nonneg _))

end LerayEntropy

variable {e : ℕ → ℝ} {F G : ℕ → Gas} {u : Field} {T S t C η : ℝ}

/-- Before the focus the projected components are in L² on every
time slice, including the initial one. -/
theorem GlobalFamily.momentum_mem (hF : GlobalFamily e T u F G)
    (hT : 0 < T) (n : ℕ) (ht : 0 ≤ t) (j : Fin 3) :
    MemLp (fun x => momentum (fluct (e n) (G n) t x) j) 2 volume := by
  obtain ⟨_, _, ha⟩ := hF.family hT
  exact momentum_memLp (ha.fluct_slice n ht).memLp j

private theorem compare_slice (hF : GlobalFamily e T u F G)
    (hT : 0 < T) (hu : NS T u) (ha : Family e G C)
    (n : ℕ) (ht : t ∈ Ico 0 T)
    (hη : ∀ x, ‖current (e n) (F n) t x - u t x‖ ≤ η) (R : ℝ) (j : Fin 3) :
    let d := fun x => |momentum (fluct (e n) (G n) t x) j - u t x j|
    Integrable d (BV R) ∧
      (∫ x, d x ∂BV R) ≤ quadraticBound C R (e n) + (BV R).real univ * η := by
  intro d
  obtain ⟨hi, hd⟩ := ha.quadratic_moment n ht.1 R
  have hs := hF.prepared.solution n
  have he := hF.agreement n t (ht.2.trans (Parabolic.U_gt hT n)).le
  have hm := (ha.fluct_slice n ht.1).memLp.mono_measure (Renormalized.localVolume_le R)
  have hb : ∀ᵐ x ∂BV R, d x ≤
      (∫ v, quadraticMoment (e n) (G n) t (x,v)) + η := by
    filter_upwards [hi.prod_right_ae, phase_slice hm] with x hx hx'
    have hp : ∀ v, 0 ≤ G n t x v := by rw [he]; exact fun v => (hs.positive t ht x v).le
    have hg : Integrable (fun v => G n t x v • v) := by
      rw [he]
      exact (hs.collision _ ht x).2.1
    have hu' : |current (e n) (G n) t x j - u t x j| ≤ η := by
      have hh := (PiLp.norm_apply_le (current (e n) (F n) t x - u t x) j).trans (hη x)
      unfold current
      rw [he]
      exact hh
    refine (abs_sub_le _ (current (e n) (G n) t x j) _).trans (add_le_add ?_ hu')
    rw [abs_sub_comm]
    exact momentum_gap (hF.positive n) hp hg hx' hx j
  have hj : Continuous (fun x => u t x j) :=
    (EuclideanSpace.proj j : Vel →L[ℝ] ℝ).continuous.comp (hu.memX ht).1.continuous
  have hμ := (hF.momentum_mem hT n ht.1 j).restrict (Metric.closedBall 0 R)
  have huj : Integrable (fun x => u t x j) (BV R) :=
    hj.continuousOn.integrableOn_compact (isCompact_closedBall (0:Vel) R)
  have hdi : Integrable d (BV R) :=
    ((hμ.integrable (by norm_num)).sub huj).abs
  have hi' := hi.integral_prod_left
  refine ⟨hdi, (integral_mono_ae hdi (hi'.add (integrable_const η)) hb).trans ?_⟩
  rw [integral_add' hi' (integrable_const η), integral_const, smul_eq_mul]
  rw [integral_prod _ hi] at hd
  exact add_le_add_left hd _

/-- Uniform local L¹ convergence on any compact time interval before
the focus, for each projected component. -/
theorem GlobalFamily.velocity_local (hF : GlobalFamily e T u F G)
    (hT : 0 < T) (hu : NS T u) (hS : S < T) (R : ℝ) (j : Fin 3) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 S,
      let d := fun x => |momentum (fluct (e n) (G n) t x) j - u t x j|
      Integrable d (BV R) ∧ (∫ x, d x ∂BV R) ≤ η := by
  obtain ⟨C, _, ha⟩ := hF.family hT
  let b := (BV R).real univ
  have hb : 0 ≤ b := measureReal_nonneg
  let δ := (η/2) / (b + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have h₀ : b * δ ≤ η/2 := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans ?_
    unfold δ
    rw [mul_div_cancel₀ _ (by positivity : b+1 ≠ 0)]
  filter_upwards [hF.prepared.convergence S hS δ hδ,
    (ha.quadratic_limit R).eventually_lt_const (half_pos hη)] with n h h' t ht
  obtain ⟨hi, hle⟩ := compare_slice hF hT hu ha n ⟨ht.1, ht.2.trans_lt hS⟩
    (fun x => (h t ht x).2) R j
  exact ⟨hi, hle.trans ((add_le_add h'.le h₀).trans_eq (add_halves η))⟩

end BoltzmannBlowup.Fluid
