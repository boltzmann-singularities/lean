module

public import BoltzmannBlowup.Fluid.LerayEntropy.Basic
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Weak sequential compactness in real L²

For the compactness step of Remark 4, `sec:conclude`, represent
bounded vectors as elements of the weak dual and apply sequential
Banach–Alaoglu. `weak_compact` returns an actual measurable
representative and convergence of all integral pairings.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.LerayEntropy

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {C : ℝ}

/-- Weak subsequence extraction for a real separable Hilbert space. -/
theorem hilbert_compact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    {x : ℕ → E} (h : ∀ i, ‖x i‖ ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ y : E, ‖y‖ ≤ C ∧
      ∀ z : E, Tendsto (fun i => ⟪x (σ i),z⟫) atTop (𝓝 ⟪y,z⟫) := by
  let J := InnerProductSpace.toDual ℝ E
  let d (i : ℕ) := StrongDual.toWeakDual (J (x i))
  have hh (i : ℕ) : WeakDual.toStrongDual (d i) ∈ Metric.closedBall 0 C := by
    rw [Metric.mem_closedBall,dist_zero_right]
    change ‖J (x i)‖ ≤ C
    rw [J.norm_map]
    exact h i
  obtain ⟨φ,hφ,σ,hσ,hc⟩ := WeakDual.isSeqCompact_closedBall ℝ E 0 C (x := d) hh
  let y := J.symm (WeakDual.toStrongDual φ)
  refine ⟨σ,hσ,y,?_,fun z => ?_⟩
  · change WeakDual.toStrongDual φ ∈ Metric.closedBall 0 C at hφ
    rw [Metric.mem_closedBall,dist_zero_right] at hφ
    rwa [show ‖y‖ = _ from J.symm.norm_map (WeakDual.toStrongDual φ)]
  · rw [show ⟪y,z⟫ = WeakDual.toStrongDual φ z from InnerProductSpace.toDual_symm_apply]
    exact ((WeakDual.eval_continuous z).tendsto φ).comp hc

/-- Inner product of representatives is the integral of their product. -/
theorem pairing {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [Real.inner_apply,hx,hy]

/-- Squared L² norm of a representative. -/
theorem norm_square {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ z, f z ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,pairing]
  simp only [sq]

/-- Weakly convergent subsequence in L², with the same integral bound
on its measurable limit. -/
theorem weak_compact [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    {f : ℕ → α → ℝ} (hi : ∀ n, MemLp (f n) 2 μ)
    (hb : ∀ n, (∫ z, f n z ^ 2 ∂μ) ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g, Measurable g ∧ Weak μ (f ∘ σ) g ∧
      (∫ z, g z ^ 2 ∂μ) ≤ C := by
  have hn (n : ℕ) : ‖(hi n).toLp (f n)‖ ≤ Real.sqrt C :=
    Real.le_sqrt_of_sq_le (by rw [norm_square]; exact hb n)
  obtain ⟨σ,hσ,g,hg,ht⟩ := hilbert_compact hn
  have he : (Lp.memLp g).toLp (g : α → ℝ) = g := by simp
  refine ⟨σ,hσ,g,(Lp.stronglyMeasurable g).measurable,
    ⟨fun n => hi (σ n),Lp.memLp g,fun ψ hψ => ?_⟩,?_⟩
  · have hh := ht (hψ.toLp ψ)
    simp_rw [pairing] at hh
    rw [← he,pairing] at hh
    exact hh
  · rw [← norm_square (Lp.memLp g),he]
    have hC := (integral_nonneg fun _ => sq_nonneg _).trans (hb 0)
    exact (pow_le_pow_left₀ (norm_nonneg _) hg 2).trans_eq (Real.sq_sqrt hC)

/-- Passing to a subsequence preserves all the test limits. -/
theorem Weak.subseq {f : ℕ → α → ℝ} {g : α → ℝ} (h : Weak μ f g)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) : Weak μ (f ∘ σ) g :=
  ⟨fun n => h.seq (σ n),h.limit,fun _ hψ => (h.test _ hψ).comp hσ.tendsto_atTop⟩

end BoltzmannBlowup.Fluid.LerayEntropy
