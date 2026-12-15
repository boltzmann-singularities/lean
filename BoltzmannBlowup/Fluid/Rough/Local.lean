module

public import BoltzmannBlowup.Fluid.Rough.Paths
public import BoltzmannBlowup.Fluid.Quotient.Local

/-!
# Stability of local H¹ convergence

Hölder on a fixed ball upgrades convergence to zero in the rough X
norm of `eq:match` to local H¹ convergence in `th:main` (iv). We use
the weak derivative identities for each member of the family.

Remark 2 after Theorem 1. Main declarations
`local_of_x`, `Local.add`, `local_classical`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Rough

open Velocity (ballMeasure)

variable {T t : ℝ} {A B : Data} {f g : ℝ → Data}

/-- The sum of two weak derivative graphs is a weak derivative graph. -/
theorem Weak.add (ha : Weak A) (hb : Weak B) : Weak (A + B) := by
  intro i φ hs hc
  obtain ⟨ha₁, ha₂, ha₃⟩ := ha i φ hs hc
  obtain ⟨hb₁, hb₂, hb₃⟩ := hb i φ hs hc
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add]
  refine ⟨ha₁.add hb₁, ha₂.add hb₂, ?_⟩
  rw [integral_add ha₁ hb₁, integral_add ha₂ hb₂, ha₃, hb₃, neg_add]

/-- Local L² estimate on the value component of a rough pair. -/
theorem FiniteX.on_ball (hm : FiniteX A) (R : ℝ) :
    MemLp A.1 2 (ballMeasure R) ∧ Velocity.lp R 2 A.1 ≤
      Velocity.lp R 3 (fun _ => (1 : ℝ)) * size A := by
  have hr : MemLp A.1 6 (ballMeasure R) := hm.value.restrict _
  have he : (fun _ : Vel => (1 : ℝ)) • A.1 = A.1 := by funext; simp
  have h := holder_three_six_bound (Velocity.local_mem (continuous_const (y := (1 : ℝ))) R 3) hr
  rw [he] at h
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left
    ((Velocity.lp_restrict hm.value R).trans (value_le_size A)) ENNReal.toReal_nonneg)⟩

/-- Vanishing in X implies vanishing in H¹ on every bounded ball. -/
theorem local_of_x (hT : 0 < T) (hm : ∀ t ∈ Ico 0 T, FiniteX (f t))
    (hw : ∀ t ∈ Ico 0 T, Weak (f t))
    (hx : Tendsto (fun t => size (f t)) (𝓝[<] T) (𝓝 0)) : Local T f := by
  refine ⟨hw, fun R _ => ⟨fun t ht => ⟨((hm t ht).on_ball R).1,
    fun i => ((hm t ht).column i).restrict _⟩, ?_, fun i => ?_⟩⟩
  · have h := hx.const_mul (Velocity.lp R 3 (fun _ => (1 : ℝ)))
    rw [mul_zero] at h
    refine squeeze_zero' (.of_forall fun _ => ENNReal.toReal_nonneg) ?_ h
    filter_upwards [eventually_time hT] with t ht using ((hm t ht).on_ball R).2
  · refine squeeze_zero' (.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hx
    filter_upwards [eventually_time hT] with t ht
    exact (Velocity.lp_restrict ((hm t ht).column i) R).trans (column_le_size _ _)

private theorem sum_zero {μ : Measure Vel} {u v : Field} (hT : 0 < T)
    (hu : ∀ t ∈ Ico 0 T, MemLp (u t) 2 μ) (hv : ∀ t ∈ Ico 0 T, MemLp (v t) 2 μ)
    (h₁ : Tendsto (fun t => (eLpNorm (u t) 2 μ).toReal) (𝓝[<] T) (𝓝 0))
    (h₂ : Tendsto (fun t => (eLpNorm (v t) 2 μ).toReal) (𝓝[<] T) (𝓝 0)) :
    Tendsto (fun t => (eLpNorm (u t + v t) 2 μ).toReal) (𝓝[<] T) (𝓝 0) := by
  have h := h₁.add h₂
  rw [zero_add] at h
  refine squeeze_zero' (.of_forall fun _ => ENNReal.toReal_nonneg) ?_ h
  filter_upwards [eventually_time hT] with t ht
  have hm := (hu t ht).eLpNorm_ne_top
  have hn := (hv t ht).eLpNorm_ne_top
  rw [← ENNReal.toReal_add hm hn]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hm, hn⟩) (eLpNorm_add_le (by norm_num))

/-- Closure under addition of vanishing errors with weak derivatives. -/
theorem Local.add (hf : Local T f) (hg : Local T g) (hT : 0 < T) : Local T (f + g) := by
  refine ⟨fun t ht => (hf.1 t ht).add (hg.1 t ht), fun R hR => ?_⟩
  obtain ⟨hm, h₁, h₂⟩ := hf.2 R hR
  obtain ⟨hn, h₃, h₄⟩ := hg.2 R hR
  exact ⟨fun t ht => ⟨(hm t ht).1.add (hn t ht).1,
    fun i => ((hm t ht).2 i).add ((hn t ht).2 i)⟩,
    sum_zero (u := fun t => (f t).1) (v := fun t => (g t).1) hT
      (fun t ht => (hm t ht).1) (fun t ht => (hn t ht).1) h₁ h₃,
    fun i => sum_zero (u := fun t => (f t).2 i) (v := fun t => (g t).2 i) hT
      (fun t ht => (hm t ht).2 i) (fun t ht => (hn t ht).2 i) (h₂ i) (h₄ i)⟩

/-- Agreement throughout the physical time interval suffices to
transport local convergence and weak differentiation. -/
theorem Local.congr (hf : Local T f) (hT : 0 < T) (he : EqOn f g (Ico 0 T)) : Local T g := by
  refine ⟨fun t ht => he ht ▸ hf.1 t ht, fun R hR => ?_⟩
  obtain ⟨hm, h₁, h₂⟩ := hf.2 R hR
  refine ⟨fun t ht => ?_, h₁.congr' ?_, fun i => (h₂ i).congr' ?_⟩
  · rw [← he ht]
    exact hm t ht
  · filter_upwards [eventually_time hT] with t ht
    rw [he ht]
  · filter_upwards [eventually_time hT] with t ht
    rw [he ht]

/-- Classical local convergence gives the weak form of local convergence. -/
theorem local_classical {v : Field} (hv : LocalH1 T v) : Local T (fun t => classical (v t)) := by
  refine ⟨fun t ht => weak_classical (((hv 1 zero_lt_one).1 t ht).1), fun R hR => ?_⟩
  exact ⟨fun t ht => ((hv R hR).1 t ht).2, (hv R hR).2⟩

end BoltzmannBlowup.Fluid.Rough
