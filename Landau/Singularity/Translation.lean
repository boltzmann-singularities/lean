module

public import Landau.Singularity.CoefficientError
public import Landau.Singularity.TraceCurvature
public import Landau.Data.SpatialRhs

/-!
# Translation of the trace asymptotic to the focusing region

The initial matrix has a third spatial derivative controlled by H₃*.
Its Hessian therefore varies by at most C |x| H₃* between the centre
and x. After normalization this is C |x| D(M). Combining that estimate
with the uniform error for g−P gives `eq:k` throughout the region
s → 0, |x|D(M) → 0.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology
open scoped ContDiff

namespace Landau.Singularity

open Bernstein

/-- Mean value estimate on a spatial line from coordinate derivatives. -/
theorem spatial_increment_of_coordinate {F : Phase → ℝ} (hF : Differentiable ℝ F)
    {A : ℝ} (hA : ∀ q : Phase, ∀ i : Fin 3, |fderiv ℝ F q (dir 1 (true, i))| ≤ A)
    (x : Vel) : |F (x, 0) - F 0| ≤ ‖x‖ * (3 * A) := by
  by_cases hx : x = 0
  · subst x
    change |F 0 - F 0| ≤ _
    simp
  have hp := norm_pos_iff.mpr hx
  let e := ‖x‖⁻¹ • x
  have he : ‖e‖ ≤ 1 := by
    rw [show e = ‖x‖⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have h (r : ℝ) := line_hasDerivAt hF 0 (e, 0) r
  have hc : ContinuousOn (fun r : ℝ => F (0 + r • (e, 0))) (Icc 0 ‖x‖) :=
    fun a _ => (h a).continuousAt.continuousWithinAt
  obtain ⟨a, _, ha⟩ := exists_hasDerivAt_eq_slope _ _ hp hc (fun r _ => h r)
  have h₁ := spatial_le_of_coordinate (hA (0 + a • (e, 0))) e he
  rw [ha, zero_smul, zero_add, zero_add, sub_zero, abs_div, abs_of_pos hp, div_le_iff₀ hp] at h₁
  have hxe : ‖x‖ • (e, (0 : Vel)) = (x, 0) := by
    simp [e, smul_inv_smul₀ hp.ne']
  rwa [hxe, mul_comm (3 * A)] at h₁

/-- Translating one matrix entry along the spatial slice costs one higher
derivative, bounded by H₃*. -/
theorem initial_Aword_translate {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (i j k : Fin 3) (x : Vel) :
    |Aword s initial (xx k k) i j (x, 0) - Aword s initial (xx k k) i j 0| ≤
      ‖x‖ * (3 * (initialCost 3 * Hstar 3 s)) := by
  have hf := initial_Aword_smooth hs (xx k k) i j
  refine spatial_increment_of_coordinate (hf.differentiable (by simp)) ?_ x
  intro q l
  let I := prepend (true, l) (xx k k)
  have hI : wCount I = 3 := by simp [I, cost]
  have h := initial_Aword_le hs I (by rw [hI]; decide) q i j
  rw [hI, Aword, show I = _ from rfl, mixed_cons _ _ 1 (initial_matrix_smooth hs i j)] at h
  exact h

/-- Translation of the trace, normalized by H₂*. -/
theorem initial_trWord_translate {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (i : Fin 3) (x : Vel) :
    |(trWord s initial (xx i i) (x, 0) - trWord s initial (xx i i) 0) / Hstar 2 s| ≤
      9 * initialCost 3 * (‖x‖ * D (M s)) := by
  have hp := Hstar_pos 2 s
  rw [trWord, trWord, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  refine (abs_sum_three (fun j => initial_Aword_translate hs j j i x)).trans_eq ?_
  rw [show Hstar 3 s = D (M s) * Hstar 2 s from Hstar_succ 2 s]
  ring

variable {α : Type*} {l : Filter α} {t : α → ℝ} {x : α → Vel}

/-- Convergence in the shrinking focusing region implies ordinary
convergence to the centre. -/
theorem tendsto_focus_space (ht : Tendsto t l (𝓝[<] 1))
    (hx : Tendsto (fun a => ‖x a‖ * D (M (1 - t a))) l (𝓝 0)) :
    Tendsto x l (𝓝 0) := by
  have h := hx.mul ((tendsto_D.comp (tendsto_M_one.comp ht)).inv_tendsto_atTop)
  rw [zero_mul] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact h.congr fun a => mul_inv_cancel_right₀ (D_pos (M_pos (1 - t a))).ne' _

/-- The incoming trace asymptotic holds along all focusing paths. -/
theorem tendsto_trWord_initial (ht : Tendsto t l (𝓝[<] 1))
    (hx : Tendsto (fun a => ‖x a‖ * D (M (1 - t a))) l (𝓝 0)) (i : Fin 3) :
    Tendsto (fun a => trWord (1 - t a) initial (xx i i) (x a, 0) / Hstar 2 (1 - t a))
      l (𝓝 (-k₀)) := by
  have h := hx.const_mul (9 * initialCost 3)
  rw [mul_zero] at h
  have he : Tendsto (fun a => (trWord (1 - t a) initial (xx i i) (x a, 0) -
      trWord (1 - t a) initial (xx i i) 0) / Hstar 2 (1 - t a)) l (𝓝 0) := by
    refine tendsto_zero_of_abs_le h ?_
    filter_upwards [ht.eventually eventually_preFocus] with a ha
    exact initial_trWord_translate ⟨sub_pos.mpr ha.2, sub_le_self _ ha.1⟩ i (x a)
  have h₀ := (tendsto_trWord_initial_center i).comp (tendsto_remaining_time.comp ht)
  simpa only [Function.comp_apply, sub_div, sub_add_cancel, zero_add] using he.add h₀

/-- Equation `eq:k` for the actual diffusion matrix, throughout the
shrinking region and with the explicit constant −105π²/32. -/
theorem tendsto_trWord {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}
    (hg : Controlled ε C g) (ht : Tendsto t l (𝓝[<] 1))
    (hx : Tendsto (fun a => ‖x a‖ * D (M (1 - t a))) l (𝓝 0)) (i : Fin 3) :
    Tendsto (fun a => trWord (1 - t a) (g (t a)) (xx i i) (x a, 0) /
      Hstar 2 (1 - t a)) l (𝓝 (-k₀)) := by
  have he := tendsto_trWord_error hg (xx i i) (count_xx _ _) ht (fun a => (x a, 0))
  simpa only [sub_div, sub_add_cancel, zero_add] using he.add (tendsto_trWord_initial ht hx i)

end Landau.Singularity
