module

public import BoltzmannBlowup.Fluid.LerayMicro.Local
public import BoltzmannBlowup.Fluid.LerayEntropy.Flow

/-!
# Local errors tested on an entire time slab

In the weak momentum balance of Remark 4 after `sec:conclude`,
`SlabLimit.of_local` turns local space-time L¹ convergence into
convergence against smooth compactly supported spatial tests.
The finite component sums can then be taken on the full spatial slab.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Spectral

open Averaging LerayAveraging LerayEntropy

/-- Integrability of tested sequences on the full spatial slab together
with convergence of their integrals. -/
structure SlabLimit (U : ℝ) (g : ℕ → ST → ℝ) (f : ST → ℝ) : Prop where
  /-- Every tested sequence member is integrable. -/
  seq : ∀ n, Integrable (g n) (slab U)
  /-- The limiting tested expression is integrable. -/
  finite : Integrable f (slab U)
  /-- Convergence after space-time integration. -/
  tends : Tendsto (fun n => ∫ z, g n z ∂slab U) atTop (𝓝 (∫ z, f z ∂slab U))

namespace SlabLimit

variable {U : ℝ} {g g' : ℕ → ST → ℝ} {f f' : ST → ℝ} {ψ : Vel → ℝ}

/-- Add two tested contributions. -/
theorem add (h : SlabLimit U g f) (h' : SlabLimit U g' f') :
    SlabLimit U (fun n z => g n z + g' n z) (fun z => f z + f' z) := by
  refine ⟨fun n => (h.seq n).add (h'.seq n),h.finite.add h'.finite,?_⟩
  simp_rw [integral_add (h.seq _) (h'.seq _),integral_add h.finite h'.finite]
  exact h.tends.add h'.tends

/-- Finite sums preserve the tested convergence. -/
theorem sum {G : Fin 3 → ℕ → ST → ℝ} {H : Fin 3 → ST → ℝ}
    (h : ∀ i, SlabLimit U (G i) (H i)) :
    SlabLimit U (fun n z => ∑ i, G i n z) (fun z => ∑ i, H i z) := by
  refine ⟨fun n => integrable_finsetSum _ fun i _ => (h i).seq n,
    integrable_finsetSum _ fun i _ => (h i).finite,?_⟩
  simp_rw [integral_finsetSum _ (fun i _ => (h i).seq _),
    integral_finsetSum _ (fun i _ => (h i).finite)]
  exact tendsto_finsetSum _ fun i _ => (h i).tends

/-- Pointwise rewriting of the two tested expressions. -/
theorem congr (h : SlabLimit U g f) (h₁ : ∀ n z, g n z = g' n z) (h₂ : ∀ z, f z = f' z) :
    SlabLimit U g' f' :=
  (funext (fun n => funext (h₁ n)) : g = g') ▸ ((funext h₂ : f = f') ▸ h)

/-- Multiply a locally vanishing error by a compactly supported spatial test. -/
theorem of_local (hψ : Korn.Kernel ψ)
    (hc : ∀ R > (0:ℝ), (∀ n, Integrable (g n) (box U R)) ∧
      Tendsto (fun n => ∫ z, |g n z| ∂box U R) atTop (𝓝 0)) :
    SlabLimit U (fun n z => ψ z.2 * g n z) (fun _ => 0) := by
  obtain ⟨R,B,hb⟩ := LerayMicro.MomentBalance.localise hψ
  obtain ⟨hi,ht⟩ := hc R hb.radius
  refine ⟨fun n => (hb.slab (hi n)).1,integrable_zero _ _ _,?_⟩
  rw [integral_zero]
  have hlim := ht.const_mul B
  rw [mul_zero] at hlim
  refine squeeze_zero_norm (fun n => ?_) hlim
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [Real.norm_eq_abs] using (hb.slab (hi n)).2

/-- A fixed integrable expression contributes the same value to each integral. -/
theorem fixed (hi : Integrable f (slab U)) :
    SlabLimit U (fun _ => f) f :=
  ⟨fun _ => hi,hi,tendsto_const_nhds⟩

end SlabLimit

end BoltzmannBlowup.Fluid.Spectral
