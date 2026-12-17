module

public import Landau.Singularity.VelocityWords
public import Landau.Joint.Relative

/-!
# Velocity jets in operator norm

The whole velocity differential of each order, viewed as a multilinear
map, is jointly C¹ on phase space at time one. The convergence of these
differentials in moving coordinates is uniform, also after normalisation
by P. This is a consequence of the order-independent velocity gain in
(3.2), kept in `Controlled.relative_trace_bound`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace Landau
namespace Singularity

variable {n : ℕ}

/-- The velocity differential at fixed position, as a function of phase. -/
def velocityDifferential (n : ℕ) (F : Phase → ℝ) (q : Phase) : Vel [×n]→L[ℝ] ℝ :=
  iteratedFDeriv ℝ n (fun v => F (q.1,v)) q.2

/-- Multilinear expansion using only velocity coordinates. -/
theorem velocity_multilinear_expansion (T : Vel [×n]→L[ℝ] ℝ) (u : Fin n → Vel) :
    T u = ∑ I : Fin n → Fin 3, (∏ i, u i (I i)) * T (basisVec ∘ I) := by
  calc
    _ = T (fun i => ∑ j, u i j • basisVec j) := by simp only [Uniqueness.basis_sum]
    _ = _ := by
      rw [T.map_sum (α := fun _ => Fin 3) (fun i j => u i j • basisVec j)]
      exact Finset.sum_congr rfl fun I _ => T.map_smul_univ
        (fun i => u i (I i)) (basisVec ∘ I)

/-- A common coordinate bound controls the velocity differential in
operator norm. -/
theorem velocity_norm_le {T : Vel [×n]→L[ℝ] ℝ} {A : ℝ}
    (h : ∀ I : Fin n → Fin 3, |T (basisVec ∘ I)| ≤ A) :
    ‖T‖ ≤ 3 ^ n * A := by
  have hsum : ‖T‖ ≤ ∑ I : Fin n → Fin 3, ‖T (basisVec ∘ I)‖ := by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun u => ?_
    rw [velocity_multilinear_expansion T u, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ => ?_)
    rw [norm_mul, norm_prod, mul_comm]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => PiLp.norm_apply_le (u i) (I i))) (norm_nonneg _)
  refine hsum.trans ?_
  have hh := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin n → Fin 3))
    (fun I => ‖T (basisVec ∘ I)‖) A (fun I _ => by rw [Real.norm_eq_abs]; exact h _)
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat] using hh

/-- Testing continuous differentiability on fixed tuples suffices
because the multilinear domain is finite dimensional. -/
theorem velocity_contDiff {F : Phase → Vel [×n]→L[ℝ] ℝ}
    (h : ∀ u, ContDiff ℝ 1 (fun q => F q u)) : ContDiff ℝ 1 F := by
  induction n with
  | zero =>
    let e := continuousMultilinearCurryFin0 ℝ Vel ℝ
    have hc : ContDiff ℝ 1 (e ∘ F) := h _
    simpa only [Function.comp_def, e.symm_apply_apply] using e.symm.contDiff.comp hc
  | succ n ih =>
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Vel) ℝ
    have hc : ContDiff ℝ 1 (e ∘ F) := by
      apply contDiff_clm_apply_iff.mpr
      intro d
      exact ih fun u => h (Fin.cons d u)
    simpa only [Function.comp_def, e.symm_apply_apply] using e.symm.contDiff.comp hc

end Singularity

namespace Controlled
open Singularity

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
include hg

/-- Joint C¹ regularity of the full velocity differential of any order
on the terminal physical slice. -/
theorem focusTrace_velocity_c1 (n : ℕ) :
    ContDiff ℝ 1 (velocityDifferential n (focusTrace ε g)) := by
  refine velocity_contDiff fun u => ?_
  simp_rw [velocity_multilinear_expansion _ u]
  exact ContDiff.sum fun I _ => contDiff_const.mul (hg.focusTrace_velocity_coordinate_c1 I)

/-- Quantitative convergence of the velocity differential in moving
coordinates, retaining the full spatial profile and the velocity gain. -/
theorem velocity_derivative_error (n : ℕ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) :
    ‖velocityDifferential n (movingTrace g) q - velocityDifferential n (g t) q‖ ≤
      3 ^ n * (C n * ε * P q.1 q.2 * bracket q.2 ^ (-(1 / 2 : ℝ)) * (3 - rateTime t)) := by
  refine velocity_norm_le fun I => ?_
  rw [sub_apply, velocityDifferential, velocityDifferential, hg.movingTrace_velocity_iterated,
    velocity_iterated (hg.smooth _ ht)]
  have h := hg.relative_trace_bound (zWord I) (count_zWord I) ht q
  rw [← sub_div, abs_div, abs_of_pos (P_pos _ _), div_le_iff₀ (P_pos _ _)] at h
  exact h.trans_eq (by ring)

private theorem derivative_error_small (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ q : Phase,
      ‖velocityDifferential n (movingTrace g) q - velocityDifferential n (g t) q‖ <
        δ * P q.1 q.2 := by
  have h : Tendsto (fun t => (3 ^ n * (C n * ε)) * (3 - rateTime t)) (𝓝[<] 1) (𝓝 0) := by
    simpa using (tendsto_rateTime.const_sub 3).const_mul (3 ^ n * (C n * ε))
  filter_upwards [eventually_preFocus, h.eventually (gt_mem_nhds hδ)] with t ht hsmall
  intro q
  have hw : bracket q.2 ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (by norm_num)
  have ha := mul_nonneg (mul_pos (hg.const_pos n) hg.pos).le (P_pos q.1 q.2).le
  refine (hg.velocity_derivative_error n ht q).trans_lt ?_
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right ha hw) (sub_nonneg.mpr (rateTime_le ht.2.le))) (by positivity)) ?_
  exact lt_of_eq_of_lt (by ring) (mul_lt_mul_of_pos_right hsmall (P_pos _ _))

/-- Uniform convergence of all velocity differentials of g in operator norm. -/
theorem movingTrace_velocity_tendsto (n : ℕ) :
    TendstoUniformly (fun t => velocityDifferential n (g t))
      (velocityDifferential n (movingTrace g)) (𝓝[<] 1) := by
  refine Metric.tendstoUniformly_iff.mpr fun δ hδ => ?_
  filter_upwards [hg.derivative_error_small n hδ] with t ht
  intro q
  rw [dist_eq_norm_sub]
  exact (ht q).trans_le (mul_le_of_le_one_right hδ.le
    ((P_le_B _ _).trans (B_le_one (one_le_bracket _))))

/-- The same convergence is uniform after dividing by the incoming profile. -/
theorem movingTrace_velocity_relative (n : ℕ) :
    TendstoUniformly (fun t (q : Phase) => (P q.1 q.2)⁻¹ • velocityDifferential n (g t) q)
      (fun q : Phase => (P q.1 q.2)⁻¹ • velocityDifferential n (movingTrace g) q)
      (𝓝[<] 1) := by
  refine Metric.tendstoUniformly_iff.mpr fun δ hδ => ?_
  filter_upwards [hg.derivative_error_small n hδ] with t ht
  intro q
  rw [dist_eq_norm_sub]
  have he : ‖(P q.1 q.2)⁻¹ • (velocityDifferential n (movingTrace g) q -
      velocityDifferential n (g t) q)‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (P_pos _ _)).le,
      inv_mul_lt_iff₀ (P_pos _ _), mul_comm]
    exact ht q
  simpa only [smul_sub] using he

end Controlled
end Landau
