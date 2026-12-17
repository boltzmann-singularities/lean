module

public import Landau.Data.FocusTrace
public import Landau.Singularity.TraceLimit

/-!
# Differentiating the terminal mixed limits

The uniform convergence of pure velocity words in §4.3 and of words
with one spatial letter in §4.4 allows differentiation at time one.
Every pure velocity word has a jointly continuously differentiable
limit on phase space. Differentiating this limit amounts to adjoining
one more letter to the word.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Landau
open Bernstein

/-- Uniform control of increments of the differentials identifies
the derivative of a limit and gives uniform convergence in operator norm. -/
theorem Singularity.trace_c1_of_increment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → ℝ} {T : E → ℝ} {A : ℝ}
    (hs : ∀ t ∈ Ico (0 : ℝ) 1, ContDiff ℝ ∞ (F t))
    (hu : TendstoUniformly F T (𝓝[<] 1))
    (hd : ∀ a ∈ Ico (0 : ℝ) 1, ∀ b ∈ Ico (0 : ℝ) 1, ∀ q,
      dist (fderiv ℝ (F a) q) (fderiv ℝ (F b) q) ≤ A * |rateTime a - rateTime b|) :
    ContDiff ℝ 1 T ∧
      TendstoUniformly (fun t => fderiv ℝ (F t)) (fderiv ℝ T) (𝓝[<] 1) := by
  let G := fun q => limUnder (𝓝[<] (1 : ℝ)) (fun t => fderiv ℝ (F t) q)
  have hG : TendstoUniformly (fun t => fderiv ℝ (F t)) G (𝓝[<] 1) :=
    uniformLimit_of_increment hd
  have hD (q : E) : HasFDerivAt T (G q) q := by
    refine hasFDerivAt_of_tendstoUniformlyOnFilter
      (f := F) (x := q) (hG.tendstoUniformlyOnFilter.mono_right le_top) ?_
      (Eventually.of_forall fun y => hu.tendsto_at y)
    filter_upwards [tendsto_fst.eventually Singularity.eventually_preFocus] with p hp
    exact ((hs p.1 hp).differentiable (by simp) p.2).hasFDerivAt
  have he : fderiv ℝ T = G := funext fun q => (hD q).fderiv
  rw [contDiff_one_iff_fderiv, he]
  refine ⟨⟨fun q => (hD q).differentiableAt, hG.continuous (Eventually.frequently ?_)⟩, hG⟩
  filter_upwards [Singularity.eventually_preFocus] with t ht
  exact (hs t ht).continuous_fderiv (by simp)

namespace Controlled

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g) {n : ℕ}
include hg

/-- Uniform convergence in the full first differential of any pure
velocity word, including its spatial components. -/
theorem mixedTrace_differential (I : Word n) (hI : wCount I = 0) :
    ContDiff ℝ 1 (mixedTrace I g) ∧ TendstoUniformly
      (fun t => fderiv ℝ (mixed I 1 (g t))) (fderiv ℝ (mixedTrace I g)) (𝓝[<] 1) := by
  refine Singularity.trace_c1_of_increment
    (A := 6 * (spatialWordConst C (n + 1) * ε))
    (fun t ht => mixed_smooth I 1 (hg.smooth t ht))
    (hg.mixedTrace_tendsto I (by omega)) ?_
  intro a ha b hb q
  rw [dist_eq_norm_sub, mul_assoc]
  refine norm_phase_linear_le
    (mul_nonneg (mul_pos (spatialWordConst_pos hg _) hg.pos).le (abs_nonneg _)) fun d => ?_
  have hj : wCount (prepend d I) ≤ 1 := by
    rw [wCount_prepend, hI, add_zero]
    exact cost_le_one _
  have hd := hg.mixed_dist (prepend d I) hj ha hb q
  rw [mixed_cons _ _ _ (hg.smooth a ha), mixed_cons _ _ _ (hg.smooth b hb),
    Real.dist_eq] at hd
  exact hd

/-- A derivative of a pure velocity limit in either a spatial or a velocity
basis direction is the corresponding terminal mixed word. -/
theorem fderiv_mixedTrace_dir (I : Word n) (hI : wCount I = 0) (q : Phase) (d : Direction) :
    fderiv ℝ (mixedTrace I g) q (dir 1 d) = mixedTrace (prepend d I) g q := by
  have hj : wCount (prepend d I) ≤ 1 := by
    rw [wCount_prepend, hI, add_zero]
    exact cost_le_one _
  have hc : Continuous (fun A : Phase →L[ℝ] ℝ => A (dir 1 d)) :=
    continuous_id.clm_apply continuous_const
  refine tendsto_nhds_unique ((hc.tendsto _).comp
    ((hg.mixedTrace_differential I hI).2.tendsto_at q))
    (((hg.mixedTrace_tendsto (prepend d I) hj).tendsto_at q).congr' ?_)
  filter_upwards [Singularity.eventually_preFocus] with t ht
  rw [mixed_cons d I 1 (hg.smooth t ht)]
  rfl

end Controlled
end Landau
