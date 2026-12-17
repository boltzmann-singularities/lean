module

public import Landau.Sharp.Norms
public import Landau.Data.TraceC1
public import Landau.Singularity.ScaleLimits
public import Landau.Singularity.TraceLimit

/-!
# Uniform upper bounds for the time derivatives

The empty word in `eq:rhs` and the change to physical units give the
material derivative bound. The Λ loss is equivalent to the fourth
root of log M after taking the indicated power. The streaming estimate
`Controlled.transport_le` then bounds the partial time derivative.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Landau

open Singularity

/-- The precise scale in the two-sided estimate diverges at fixed amplitude. -/
theorem tendsto_sharpScale {ε : ℝ} (hε : 0 < ε) :
    Tendsto (sharpScale ε) (𝓝[<] 1) atTop :=
  tendsto_traceScale.const_mul_atTop (pow_pos hε 2)

/-- Comparison between the two fourth-root logarithms occurring in the proof. -/
theorem eventually_quarter_le :
    ∀ᶠ t in 𝓝[<] (1 : ℝ), Lambda (1 - t) ^ (1 / 4 : ℝ) ≤ 4 * traceScale t := by
  have hr := tendsto_log_inv_div_log_M.comp tendsto_remaining_time
  have hL := tendsto_log_atTop.comp tendsto_M_one
  filter_upwards [eventually_preFocus, hr.eventually_lt_const (by norm_num : (2 : ℝ) < 3),
    hL.eventually_gt_atTop 1] with t ht hratio hlarge
  simp only [Function.comp_apply] at hratio hlarge
  have hs : 1 - t ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
  have hlog := (div_lt_iff₀ (zero_lt_one.trans hlarge)).mp hratio
  have he : Lambda (1 - t) ≤ 4 * log (M (1 - t)) := by
    rw [Lambda, log_div (exp_pos _).ne' hs.1.ne', log_exp]
    rw [log_div one_ne_zero hs.1.ne', log_one] at hlog
    linarith
  refine (rpow_le_rpow (zero_le_one.trans (Kernel.one_le_Lambda hs)) he
    (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans ?_
  rw [mul_rpow (by norm_num) (zero_lt_one.trans hlarge).le]
  exact mul_le_mul_of_nonneg_right
    (rpow_le_self_of_one_le (by norm_num) (by norm_num))
    (rpow_nonneg (zero_lt_one.trans hlarge).le _)

namespace Controlled

variable {ε t : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
  (hs : ContDiffOn ℝ ∞ (fun p : ℝ × Phase => physical ε g p.1 p.2.1 p.2.2)
    (Ico 0 1 ×ˢ univ))

include hg

/-- The uniform transport bound in the paragraph following Theorem 1. -/
theorem streaming_sup (ht : t ∈ Ico (0 : ℝ) 1) :
    phaseSup (streaming (physical ε g) t) ≤ 6 * mixedConst C 1 * ε :=
  phaseSup_le (hg.transport_le ht)

include hs

/-- The pointwise bound on the material derivative from (3.2). -/
theorem material_le (ht : t ∈ Ico (0 : ℝ) 1) (x v : Vel) :
    |transportDerivative (physical ε g) t x v| ≤ C 0 * ε ^ 2 * Lambda (1 - t) ^ (1 / 4 : ℝ) := by
  have ht' : 1 - t ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
  have hc := hg.const_pos 0
  have he := hg.pos
  let y := x + (1 - t) • v
  have hr : P y v * Rate (1 - t) v ≤ Lambda (1 - t) ^ (1 / 4 : ℝ) := by
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (P_pos y v).le).trans ?_
    exact mul_le_of_le_one_left
      (rpow_nonneg (zero_le_one.trans (Kernel.one_le_Lambda ht')) _)
      ((P_le_B y v).trans (B_le_one (one_le_bracket _)))
  have hh := hg.rhs (n := 0) Fin.elim0 t ht (y, v)
  simp only [Bernstein.mixed_zero, Bernstein.wCount_empty, weight, pow_zero, mul_one] at hh
  rw [transportDerivative, hg.landau.pointwise hs ht, collision_physical (hg.smooth _ ht),
    abs_mul, abs_of_pos hg.pos]
  refine (mul_le_mul_of_nonneg_left hh he.le).trans ?_
  exact (show ε * (C 0 * ε * P y v * Rate (1 - t) v) =
      C 0 * ε ^ 2 * (P y v * Rate (1 - t) v) by ring).trans_le
    (mul_le_mul_of_nonneg_left hr (by positivity))

/-- The material bound passes to the ordinary time derivative with a
bounded additive correction. -/
theorem partialTime_le (ht : t ∈ Ico (0 : ℝ) 1) (x v : Vel) :
    |partialTime (physical ε g) t x v| ≤
      C 0 * ε ^ 2 * Lambda (1 - t) ^ (1 / 4 : ℝ) + 6 * mixedConst C 1 * ε := by
  have he := hg.material_le hs ht x v
  have hd : |streaming (physical ε g) t x v| ≤ _ := hg.transport_le ht x v
  rw [transportDerivative_eq] at he
  simpa only [add_sub_cancel_right] using (abs_sub _ _).trans (add_le_add he hd)

/-- Finiteness of all the supremum norms in the sharp estimate. -/
theorem derivative_bounded (ht : t ∈ Ico (0 : ℝ) 1) :
    PhaseBounded (partialTime (physical ε g) t) ∧
    PhaseBounded (transportDerivative (physical ε g) t) ∧
    PhaseBounded (streaming (physical ε g) t) :=
  ⟨phaseBounded_of_le (hg.partialTime_le hs ht), phaseBounded_of_le (hg.material_le hs ht),
    phaseBounded_of_le (hg.transport_le ht)⟩

/-- A common upper constant for both derivatives, eventually at fixed ε. -/
theorem eventual_derivative_upper :
    ∀ᶠ t in 𝓝[<] (1 : ℝ),
      phaseSup (partialTime (physical ε g) t) ≤ (4 * C 0 + 1) * sharpScale ε t ∧
      phaseSup (transportDerivative (physical ε g) t) ≤ (4 * C 0 + 1) * sharpScale ε t := by
  filter_upwards [eventually_preFocus, eventually_quarter_le,
    (tendsto_sharpScale hg.pos).eventually_ge_atTop (6 * mixedConst C 1 * ε)] with t ht hq he
  have hC := hg.const_pos 0
  have hm : C 0 * ε ^ 2 * Lambda (1 - t) ^ (1 / 4 : ℝ) ≤ 4 * C 0 * sharpScale ε t :=
    (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ C 0 * ε ^ 2)).trans_eq
      (by unfold sharpScale traceScale; ring)
  have ha := mixedConst_pos hg 1
  have hp := hg.pos
  constructor
  · exact (phaseSup_le (hg.partialTime_le hs ht)).trans ((add_le_add hm he).trans_eq (by ring))
  · exact (phaseSup_le (hg.material_le hs ht)).trans
      (hm.trans (by linarith [show 0 ≤ 6 * mixedConst C 1 * ε by positivity]))

end Controlled

end Landau
