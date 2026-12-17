module

public import Landau.Joint.Spatial
public import Landau.Bernstein.Time

/-!
# Unscaled initial stage of the smoothness induction

On each pre-focusing slab, the factor multiplying W in (2.2)
(`eq:weight`) stays bounded away from zero. Thus (3.1) (`eq:norm`)
bounds every ordinary spatial derivative by P times a polynomial.
This is the order-zero case for the induction in joint derivatives.
-/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Landau.Joint

open Bernstein

/-- A quadratic polynomial suffices to dominate the narrowing of P. -/
theorem width_le {r : ℝ} (hr : 1 ≤ r) : D r ≤ (Real.exp 1 + 1) * r ^ 2 := by
  have hr₀ := zero_le_one.trans hr
  have hl : L r ^ (1 / 4 : ℝ) ≤ (Real.exp 1 + 1) * r := by
    refine (Real.rpow_le_self_of_one_le (one_le_L hr₀) (by norm_num)).trans ?_
    refine (Real.log_le_sub_one_of_pos (by positivity : 0 < Real.exp 1 + r)).trans ?_
    linarith only [le_mul_of_one_le_right (Real.exp_pos 1).le hr]
  exact (mul_le_mul_of_nonneg_left hl hr₀).trans_eq (by ring)

/-- The derivative cost has polynomial growth on pre-focusing slabs. -/
theorem cost_le {s : ℝ} (hs : s ≤ 1) (q : Phase) :
    lam s q.1 q.2 ≤ (Real.exp 1 + 2) * (1 + ‖q‖) ^ 2 := by
  have h₁ := (mul_le_of_le_one_left (zeta_pos q.1 q.2).le hs).trans
    (zeta_le_D q.1 q.2)
  have h₂ := (bracket_le_one_add_norm q.2).trans (add_le_add_right (norm_snd_le q) 1)
  have h₃ := (width_le (one_le_bracket q.2)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (bracket_pos _).le h₂ 2) (by positivity))
  have h₄ : (1 : ℝ) ≤ (1 + ‖q‖) ^ 2 := one_le_pow₀ (by simp)
  unfold lam
  linarith only [h₁, h₃, h₄]

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}

/-- Polynomial growth of a fixed unscaled spatial word relative to P. -/
theorem growth_word (hg : Controlled ε C g) {n : ℕ} (I : Word n) :
    Growth initial (fun z => mixed I 1 (g z.1) z.2) := by
  intro T hT
  have hδ := sub_pos.mpr hT.2
  have hC := zero_le_one.trans (hg.one_le n)
  refine ⟨2 * wCount I, (1 - T)⁻¹ ^ wCount I * C n * (Real.exp 1 + 2) ^ wCount I,
    by positivity, fun z hz => ?_⟩
  have hb := hg.norm n z.1 (mem_domain hT hz).1
  have hs : 1 - T ≤ 1 - z.1 := sub_le_sub_left hz.2 _
  have hp := hδ.trans_le hs
  have he := mixed_scale I (1 - z.1)⁻¹ (1 - z.1) (g z.1) z.2
  rw [inv_mul_cancel₀ hp.ne'] at he
  change ‖mixed I 1 (g z.1) z.2‖ ≤ _
  rw [Real.norm_eq_abs, he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 - z.1)⁻¹ ^ wCount I)]
  have h₁ := pow_le_pow_left₀ (by positivity) (inv_anti₀ hδ hs) (wCount I)
  have h₂ := pow_le_pow_left₀ (zero_le_one.trans (one_le_lam hp.le z.2.1 z.2.2))
    (cost_le (sub_le_self _ hz.1) z.2) (wCount I)
  refine (mul_le_mul h₁ (hb le_rfl I z.2) (abs_nonneg _) (by positivity)).trans ?_
  unfold weight initial
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₂ (P_pos _ _).le) hC) (by positivity)).trans_eq ?_
  rw [mul_pow, pow_mul]
  ring

/-- Continuity of spatial derivatives on the half-open time domain. -/
theorem continuousOn_word (hg : Controlled ε C g) {n : ℕ} (I : Word n) :
    ContinuousOn (fun z : Space => mixed I 1 (g z.1) z.2) domain := by
  intro z hz
  obtain ⟨T, hzT, hT⟩ := exists_between hz.1.2
  have hc := mixed_continuousOn (hg.joint T ⟨hz.1.1.trans hzT.le, hT⟩) I 1
  refine (hc z ⟨⟨hz.1.1, hzT.le⟩, mem_univ _⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin,
    (continuous_fst.continuousWithinAt (x := z) (s := domain)).eventually (gt_mem_nhds hzT)]
    with y hy hyt using ⟨⟨hy.1.1, le_of_lt hyt⟩, mem_univ _⟩

/-- Base case of the time regularity induction. -/
theorem spatial_zero (hg : Controlled ε C g) : Spatial 0 initial g :=
  ⟨hg.smooth, fun I => .base (continuousOn_word hg I) (growth_word hg I)⟩

end Landau.Joint
