module

public import Landau.Singularity.Curvature
public import Landau.Singularity.Statement

/-!
# Sharp time singularity

The first part of `eq:sing` follows by contracting the scalar Hessian
at the centre with the diffusion matrix. Its trace has leading constant
32π. In contrast to the diffusion term, the reaction term stays bounded
as t tends to one.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology

namespace Landau.Singularity

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}

/-- The exact ordinary time derivative at the centre before focusing. -/
theorem time_derivative_center (hg : Controlled ε C g) (hr : RotationInvariant g)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    deriv (fun r => physical ε g r 0 0) t = ε ^ 2 *
      ((diffusion (1 - t) (g t) 0).trace * Y2 (1 - t) (g t) 0 0 0 + 8 * π * g t 0 ^ 2) := by
  have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hm : Ico (0 : ℝ) 1 ∈ 𝓝 t :=
    mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ico_self
  have h := ((hg.equation ht' 0).hasDerivAt hm).const_mul ε
  have he : (fun r => physical ε g r 0 0) = (fun r => ε * g r 0) := by
    funext r
    simp only [physical, smul_zero, add_zero]
    rfl
  rw [he, h.deriv, movingRhs, diffuse_center hg hr ht']
  ring

/-- The reaction term disappears at the logarithmic scale. -/
theorem reaction_negligible (hg : Controlled ε C g) :
    Tendsto (fun t => g t 0 ^ 2 / traceScale t) (𝓝[<] 1) (𝓝 0) := by
  refine tendsto_div_of_abs_le (C := (localGConst C 0) ^ 2) ?_ tendsto_traceScale
  filter_upwards [eventually_preFocus] with t ht
  have h := hg.local_g (n := 0) Fin.elim0 ht 0
  simp only [Bernstein.mixed_zero, Bernstein.wCount_empty, localGrowth, ↓reduceIte,
    mul_one] at h
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h.trans
    (mul_le_of_le_one_right (localGConst_nonneg hg 0)
      ((P_le_B _ _).trans (B_le_one (one_le_bracket _))))) _

/-- Sharp asymptotic for the time derivative in `eq:sing`. -/
theorem time_law (hg : Controlled ε C g) (hr : RotationInvariant g) :
    Tendsto (fun t => deriv (fun r => physical ε g r 0 0) t /
      log (M (1 - t)) ^ (1 / 4 : ℝ)) (𝓝[<] 1) (𝓝 (-32 * π * c g * ε ^ 2)) := by
  have h := tendsto_Y2 hg hr (t := id) (x := fun _ => 0) tendsto_id tendsto_const_nhds 0 0
  rw [ite_eq_left rfl] at h
  have h₁ := (((tendsto_diffusion_trace hg).mul h).add
    ((reaction_negligible hg).const_mul (8 * π))).const_mul (ε ^ 2)
  rw [show ε ^ 2 * (32 * π * -c g + 8 * π * 0) = -32 * π * c g * ε ^ 2 by ring] at h₁
  refine h₁.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  rw [time_derivative_center hg hr ht]
  change ε ^ 2 * (_ * Y2 (1 - t) (g t) 0 0 0 + _) = _ / traceScale t
  ring

/-- An abstract consequence of the first normalized limit. -/
theorem time_tendsto_atBot {f : Gas} {c₀ : ℝ} (hε : 0 < ε) (hc : 0 < c₀)
    (h : Tendsto (fun t => deriv (fun r => f r 0 0) t /
      log (M (1 - t)) ^ (1 / 4 : ℝ)) (𝓝[<] 1) (𝓝 (-32 * π * c₀ * ε ^ 2))) :
    Tendsto (deriv (fun r => f r 0 0)) (𝓝[<] 1) atBot := by
  have hneg : -32 * π * c₀ * ε ^ 2 < 0 := by
    rw [neg_mul, neg_mul, neg_mul]
    exact neg_neg_of_pos (by positivity)
  refine (h.neg_mul_atTop hneg tendsto_traceScale).congr' ?_
  filter_upwards [tendsto_traceScale.eventually_gt_atTop 0] with t ht
  exact div_mul_cancel₀ _ ht.ne'

/-- The time derivative tends to negative infinity at the focus. -/
theorem time_blowup (hg : Controlled ε C g) (hr : RotationInvariant g)
    (hε : ε ≤ -deriv B 1 / (6 * C 2)) :
    Tendsto (deriv (fun r => physical ε g r 0 0)) (𝓝[<] 1) atBot :=
  time_tendsto_atBot hg.pos (c_pos hg hε) (time_law hg hr)

end Landau.Singularity
