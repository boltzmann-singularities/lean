module

public import Landau.Data.MixedTrace
public import Landau.Data.PhaseRegularity
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Uniform convergence under a vanishing shear

Section 4.4 after (4.4) (`eq:fine`). The weight P D vanishes at infinity
in both variables. For any family converging uniformly to a continuous
limit under this bound, evaluating at q = (x + s v,v) still gives uniform
convergence, even though the displacement s v is unbounded.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace Landau

/-- Quantitative decay of the derivative majorant at phase infinity. -/
theorem norm_phase_mul_P_mul_D_le_one (q : Phase) :
    ‖q‖ * (P q.1 q.2 * D (bracket q.2)) ≤ 1 := by
  have hp := P_pos q.1 q.2
  have hd := D_pos (bracket_pos q.2)
  rw [Prod.norm_def, max_mul_of_nonneg _ _ (mul_nonneg hp.le hd.le)]
  refine max_le ?_ (by rw [← mul_assoc]; exact norm_mul_P_mul_D_le_one _ _)
  have he : ‖q.1‖ * Real.exp (1 - bracket q.1) ≤ 1 := by
    rw [← neg_sub, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact (norm_le_bracket _).trans
      ((sub_add_cancel (bracket q.1) 1).symm.le.trans (Real.add_one_le_exp _))
  have hb := P_mul_D_le_one 0 q.2
  rw [P_zero_left] at hb
  have hphi := Phi_le_one (D (bracket q.2) • q.1)
  have h₁ := mul_le_of_le_one_right (mul_pos (B_pos (bracket_pos q.2)) hd).le hphi
  calc
    _ = ‖q.1‖ * Real.exp (1 - bracket q.1) *
        (B (bracket q.2) * D (bracket q.2) * Phi (D (bracket q.2) • q.1)) := by
      unfold P
      ring
    _ ≤ 1 := (mul_le_of_le_one_right (by positivity) (h₁.trans hb)).trans he

/-- Remaining time tends to zero at the focus. -/
theorem remaining_tendsto_zero :
    Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝 0) :=
  tendsto_remaining_time.mono_right nhdsWithin_le_nhds

/-- The phase displacement of the shear depends only on the velocity. -/
theorem dist_shearCLM (s : ℝ) (q : Phase) :
    dist q (shearCLM s q) = |s| * ‖q.2‖ := by
  rw [shearCLM_apply, Prod.dist_eq]
  simp only [dist_self, add_comm q.1, dist_add_self_right, norm_smul, Real.norm_eq_abs]
  exact max_eq_left (by positivity)

variable {E : Type*} [NormedAddCommGroup E] {F : Phase → E} {A : ℝ}

/-- Any function under the weighted bound vanishes at infinity. -/
theorem tendsto_zero_of_PD (hA : 0 ≤ A)
    (hF : ∀ q : Phase, ‖F q‖ ≤ A * (P q.1 q.2 * D (bracket q.2))) :
    Tendsto F (cocompact Phase) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (A / δ))] with q hq
  rw [dist_zero_right]
  have hk : A < ‖q‖ * δ := (div_lt_iff₀ hδ).mp hq
  have hq' : 0 < ‖q‖ := (div_nonneg hA hδ.le).trans_lt hq
  refine lt_of_mul_lt_mul_left ?_ hq'.le
  refine (mul_le_mul_of_nonneg_left (hF q) hq'.le).trans_lt ?_
  rw [mul_left_comm]
  exact (mul_le_of_le_one_right hA (norm_phase_mul_P_mul_D_le_one q)).trans_lt hk

/-- The limiting field changes uniformly little under the shear. -/
theorem tendstoUniformly_shearCLM (hc : Continuous F) (hA : 0 ≤ A)
    (hF : ∀ q : Phase, ‖F q‖ ≤ A * (P q.1 q.2 * D (bracket q.2))) :
    TendstoUniformly (fun (t : ℝ) q => F (shearCLM (1 - t) q)) F (𝓝[<] 1) := by
  have hu := hc.uniformContinuous_of_tendsto_cocompact (tendsto_zero_of_PD hA hF)
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  have ht : Tendsto (fun t : ℝ => |1 - t| * A) (𝓝[<] 1) (𝓝 0) := by
    simpa only [abs_zero, zero_mul] using remaining_tendsto_zero.abs.mul_const A
  filter_upwards [ht.eventually (gt_mem_nhds (mul_pos hδ (half_pos hε)))] with t ht'
  intro q
  rcases lt_or_ge (dist q (shearCLM (1 - t) q)) δ with hq | hq
  · exact hd hq
  rw [dist_shearCLM] at hq
  have h (p : Phase) (hp : p.2 = q.2) : ‖F p‖ < ε / 2 := by
    have hb := mul_le_mul_of_nonneg_left (hF p) (norm_nonneg p.2)
    rw [mul_left_comm, ← mul_assoc ‖p.2‖] at hb
    have h₁ := hb.trans (mul_le_of_le_one_right hA (norm_mul_P_mul_D_le_one _ _))
    rw [hp] at h₁
    refine lt_of_mul_lt_mul_left ?_ hδ.le
    refine (mul_le_mul_of_nonneg_right hq (norm_nonneg _)).trans_lt ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)).trans_lt ht'
  rw [dist_eq_norm_sub]
  exact (norm_sub_le _ _).trans_lt
    ((add_lt_add (h q rfl) (h (shearCLM (1 - t) q) rfl)).trans_eq (add_halves _))

/-- Composing a uniformly convergent family with the shear preserves its limit. -/
theorem tendstoUniformly_under_shear {G : ℝ → Phase → E}
    (hu : TendstoUniformly G F (𝓝[<] 1)) (hc : Continuous F) (hA : 0 ≤ A)
    (hF : ∀ q : Phase, ‖F q‖ ≤ A * (P q.1 q.2 * D (bracket q.2))) :
    TendstoUniformly (fun t q => G t (shearCLM (1 - t) q)) F (𝓝[<] 1) := by
  have hs := tendstoUniformly_shearCLM hc hA hF
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp hs _ (half_pos hε),
    Metric.tendstoUniformly_iff.mp hu _ (half_pos hε)] with t ht h
  intro q
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add (ht q) (h (shearCLM (1 - t) q))).trans_eq (add_halves ε))

end Landau
