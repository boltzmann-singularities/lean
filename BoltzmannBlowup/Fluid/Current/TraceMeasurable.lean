module

public import BoltzmannBlowup.Fluid.Current.TraceRiesz
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# A jointly measurable choice of the weak velocity

Remark 4 of `sec:conclude` uses both space-time integrals and
individual time slices. The approximants below converge almost
everywhere in space for **each** time, including exceptional times
and the terminal time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.LerayEntropy.Trace

open TopologicalSpace

/-- Spatial Hilbert space of velocities, with no incompressibility constraint. -/
abbrev H : Type := Lp Vel 2 (volume : Measure Vel)

variable {v : ℝ → H}

private theorem closed_near (hv : ∀ y, Continuous (fun t => ⟪v t,y⟫))
    {r : ℝ} (hr : 0 < r) (x : H) : IsClosed {t | ‖x - v t‖ ≤ r} := by
  have h : {t | ‖x - v t‖ ≤ r} = ⋂ y : H, {t | ⟪x - v t,y⟫ ≤ r * ‖y‖} := by
    ext t
    simp only [mem_ofPred_eq,mem_iInter]
    constructor
    · intro ht y
      exact (le_abs_self _).trans ((norm_inner_le_norm (𝕜 := ℝ) _ y).trans
        (mul_le_mul_of_nonneg_right ht (norm_nonneg _)))
    intro ht
    by_contra! h
    have hh := ht (x - v t)
    rw [real_inner_self_eq_norm_sq,sq] at hh
    exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_right h (hr.trans h))
  rw [h]
  apply isClosed_iInter
  intro y
  simp_rw [inner_sub_left]
  exact isClosed_le (continuous_const.sub (hv y)) continuous_const

private theorem approx (hv : ∀ y, Continuous (fun t => ⟪v t,y⟫))
    {r : ℝ} (hr : 0 < r) :
    ∃ f : ℝ → H, Measurable (fun z : ℝ × Vel => f z.1 z.2) ∧ ∀ t, ‖f t - v t‖ ≤ r := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let p (t : ℝ) (k : ℕ) := ‖denseSeq H k - v t‖ ≤ r
  have ha (t : ℝ) : ∃ k, p t k := by
    obtain ⟨k,hk⟩ := (denseRange_denseSeq H).exists_dist_lt (v t) hr
    rw [dist_comm,dist_eq_norm] at hk
    exact ⟨k,hk.le⟩
  classical
  let j (t : ℝ) := Nat.find (ha t)
  have hj : Measurable j := measurable_find ha fun k => (closed_near hv hr _).measurableSet
  have hm : Measurable (fun a : ℕ × Vel => denseSeq H a.1 a.2) :=
    measurable_from_prod_countable_right fun k => (Lp.stronglyMeasurable (denseSeq H k)).measurable
  exact ⟨fun t => denseSeq H (j t),hm.comp ((hj.comp measurable_fst).prodMk measurable_snd),
    fun t => Nat.find_spec (ha t)⟩

private theorem fast_pointwise {f : ℕ → H} {g : H}
    (hb : ∀ n, ‖f n - g‖ ≤ (1/2:ℝ)^n) :
    ∀ᵐ x ∂volume, Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
  have hs : Summable (fun n => ‖f n - g‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have he : ∑' n, eLpNorm (⇑(f n - g)) 2 volume ≠ ⊤ := by
    simpa only [Lp.eNorm_def] using (tsum_eNorm_ne_top_iff_summable_norm.mpr hs)
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (show (1 : ℝ≥0∞) ≤ 2 by norm_num) he,
    ae_all_iff.mpr (fun n => Lp.coeFn_sub (f n) g)] with x hx hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact hx.tendsto_atTop_zero.congr' (.of_forall fun n => congrArg norm (hh n))

/-- A Borel representative of a weakly continuous Hilbert trajectory, with the right
equivalence class in space at every time. -/
theorem measurable_realization (hv : ∀ y, Continuous (fun t => ⟪v t,y⟫)) :
    ∃ w : Field, Measurable (Function.uncurry w) ∧ ∀ t, w t =ᵐ[volume] ⇑(v t) := by
  choose f hf hb using fun n : ℕ => approx hv (show 0 < (1/2:ℝ)^n by positivity)
  refine ⟨fun t x => limUnder atTop (fun n => f n t x),
    (StronglyMeasurable.limUnder (fun n => (hf n).stronglyMeasurable)).measurable,fun t => ?_⟩
  filter_upwards [fast_pointwise (fun n => hb n t)] with x hx
  exact hx.limUnder_eq

end BoltzmannBlowup.Fluid.LerayEntropy.Trace
