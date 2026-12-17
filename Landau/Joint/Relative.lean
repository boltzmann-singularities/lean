module

public import Landau.Data.FocusTrace
public import Landau.Construction.Profile

/-!
# Uniform convergence after division by P

In §4.1 (`sec:proof`) the second bound in (3.2) (`eq:rhs`) integrates
at fixed moving coordinates. We keep the velocity gain and evaluate
the primitive at the endpoint. The relative convergence follows
uniformly on the whole phase space for the density and for every
word containing only Z derivatives.
-/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Landau

/-- The endpoint of the primitive used to integrate (3.2). -/
theorem tendsto_rateTime : Tendsto rateTime (𝓝[<] 1) (𝓝 3) := by
  have hc : Continuous rateTime := by unfold rateTime; fun_prop
  have h : rateTime 1 = 3 := by norm_num [rateTime]
  rw [← h]
  exact hc.continuousAt.continuousWithinAt

namespace Controlled

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} {n : ℕ}

/-- Relative error to the terminal value, retaining the factor
R⁻¹ᐟ² of the velocity. -/
theorem relative_trace_bound (hg : Controlled ε C g) (I : Word n) (hI : wCount I = 0)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (q : Phase) :
    |mixedTrace I g q / P q.1 q.2 - mixed I 1 (g t) q / P q.1 q.2| ≤
      C n * ε * bracket q.2 ^ (-(1 / 2 : ℝ)) * (3 - rateTime t) := by
  have hm := (hg.mixedTrace_tendsto I (hI.trans_le (by decide))).tendsto_at q
  have h : |mixedTrace I g q - mixed I 1 (g t) q| ≤
      C n * ε * P q.1 q.2 * bracket q.2 ^ (-(1 / 2 : ℝ)) * (3 - rateTime t) := by
    refine le_of_tendsto_of_tendsto ((hm.sub_const _).abs)
      ((tendsto_rateTime.sub_const (rateTime t)).const_mul _) ?_
    filter_upwards [Ico_mem_nhdsLT ht.2] with r hr
    exact hg.crude_zero_diff I hI ht ⟨ht.1.trans hr.1, hr.2⟩ hr.1 q
  rw [← sub_div, abs_div, abs_of_pos (P_pos _ _), div_le_iff₀ (P_pos _ _)]
  exact h.trans_eq (by ring)

/-- Uniform relative convergence for all pure Z words, of arbitrary order. -/
theorem mixedTrace_relative (hg : Controlled ε C g) (I : Word n) (hI : wCount I = 0) :
    TendstoUniformly (fun t (q : Phase) => mixed I 1 (g t) q / P q.1 q.2)
      (fun q => mixedTrace I g q / P q.1 q.2) (𝓝[<] 1) := by
  have h : Tendsto (fun t => C n * ε * (3 - rateTime t)) (𝓝[<] 1) (𝓝 0) := by
    simpa using (tendsto_rateTime.const_sub 3).const_mul (C n * ε)
  refine Metric.tendstoUniformly_iff.mpr fun δ hδ => ?_
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1),
    h.eventually (gt_mem_nhds hδ)] with t ht hlt
  intro q
  rw [Real.dist_eq]
  have hw : bracket q.2 ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (by norm_num)
  exact (hg.relative_trace_bound I hI ht q).trans_lt
    ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      (mul_pos (hg.const_pos n) hg.pos).le hw) (sub_nonneg.mpr (rateTime_le ht.2.le))).trans_lt hlt)

/-- The relative convergence to g* in §4.1. -/
theorem movingTrace_relative (hg : Controlled ε C g) :
    TendstoUniformly (fun t (q : Phase) => g t q / P q.1 q.2)
      (fun q => movingTrace g q / P q.1 q.2) (𝓝[<] 1) :=
  hg.mixedTrace_relative (n := 0) Fin.elim0 (by simp)

/-- The endpoint inherits the same relative profile estimate as (1.3). -/
theorem movingTrace_profile (hg : Controlled ε C g) (q : Phase) :
    |movingTrace g q / P q.1 q.2 - 1| ≤
      3 * C 0 * ε * bracket q.2 ^ (-(1 / 2 : ℝ)) := by
  have h := hg.relative_trace_bound (n := 0) Fin.elim0 (by simp) ⟨le_rfl, zero_lt_one⟩ q
  rw [hg.initial_eq, Bernstein.mixed_zero, initial, div_self (P_pos _ _).ne',
    rateTime_zero, sub_zero] at h
  exact h.trans_eq (by ring)

/-- Positivity does not degenerate at the terminal time relative to P. -/
theorem movingTrace_lower (hg : Controlled ε C g) (q : Phase) :
    P q.1 q.2 / 2 ≤ movingTrace g q := by
  refine ge_of_tendsto (hg.movingTrace_tendsto.tendsto_at q) ?_
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  exact hg.lower t ht q

end Controlled
end Landau
