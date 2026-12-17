module

public import Boltzmann.Fast.Time
public import Boltzmann.Fast.Pair

/-!
# Separating transport from the time derivative

Section 5 starts with a characteristic equation and continuity of phase
derivatives. A small spatial displacement at varying time contributes the
usual drift. This identifies the derivative at fixed phase point without
assuming prior joint differentiability in time.

Section 5 (`sec:limit`). See `Fast.Jets.slide` and `Fast.Along.time`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast

open Set Filter Topology MeasureTheory
open scoped ContDiff

/-- Classical characteristic identity in the interior, away from time one.
The source profile F is separate so the same rule applies to f − free. -/
def Along (a b γ : ℝ) (μ : Measure ℝ) (F f : Gas) : Prop :=
  ∀ t ∈ Ioo a b, t ≠ 1 → ∀ x v,
    HasDerivAt (fun u => f u (x + (u - t) • v) v) (pair γ μ F F t x v) t

variable {a b t γ : ℝ} {μ : Measure ℝ} {f g F : Gas}

/-- The characteristic identity follows from the equation on the slab. -/
theorem along_solves {g₀ : Vel → Vel → ℝ} (h : Solves γ μ g₀ f)
    (ha : 0 ≤ a) (hb : b ≤ 2) : Along a b γ μ f f := by
  intro t ht ht' x v
  have ht₀ : 0 < t := ha.trans_lt ht.1
  have ht₂ : t < 2 := ht.2.trans_le hb
  exact (h.classical t ⟨ht₀.le, ht₂.le⟩ ht' x v).transport.hasDerivAt (Icc_mem_nhds ht₀ ht₂)

/-- Subtracting a freely transported profile leaves the source unchanged. -/
theorem Along.sub_free (h : Along a b γ μ F f)
    (hg : ∀ t y v, g t (y + t • v) v = g 0 y v) :
    Along a b γ μ F (f - g) := by
  intro t ht ht' x v
  have he (u) : g u (x + (u - t) • v) v = g 0 (x - t • v) v := by
    rw [show x + (u - t) • v = x - t • v + u • v by module, hg]
  simpa only [Pi.sub_apply, he] using (h t ht ht' x v).sub_const (g 0 (x - t • v) v)

/-- The displaced term in a characteristic increment contributes exactly
the drift, using continuity of the latter on a neighbourhood. -/
theorem Jets.slide (hf : Jets (Icc a b) f) (ht : t ∈ Ioo a b) (x v : Vel) :
    HasDerivAt (fun u => f u (x + (u - t) • v) v - f u x v) (Fast.drift f t x v) t := by
  let p : ℝ × Vel × Vel → ℝ × Vel × Vel := fun y => (y.1, x, v)
  let d := ContinuousLinearMap.fst ℝ ℝ (Vel × Vel)
  have hd (y : ℝ × Vel × Vel) : ‖d y‖ ≤ ‖y‖ := by
    rw [Prod.norm_def]
    exact le_max_left _ _
  have hc := hf.drift.continuous (t, x, v) ⟨Ioo_subset_Icc_self ht, mem_univ _⟩
  have hs := coordinate_step (F := jointGas f) (e := (0, v, 0)) (p := p)
    d hd hc (by unfold p; fun_prop) rfl
    (by intro y hy r _; exact ⟨by simpa [p] using hy.1, mem_univ _⟩)
    (by
      intro y hy r _
      let c := y.1 - t
      have h₁ : HasDerivAt (fun b : ℝ => x + (b * c) • v) (c • v) r := by
        simpa using (((hasDerivAt_id' r).mul_const c).smul_const v).const_add x
      have h₂ := ((hf.smooth y.1 hy.1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
        (h₁.prodMk (hasDerivAt_const r v))
      have he : (c • v, (0 : Vel)) = c • (v, (0 : Vel)) := by simp
      rw [he, map_smul, smul_eq_mul] at h₂
      unfold atTime at h₂
      simpa [p, d, c, Function.comp_def, jointGas, Fast.drift, mul_comm] using h₂.hasDerivWithinAt
        (s := Icc 0 1))
  have h₀ : Icc a b ×ˢ (univ : Set (Vel × Vel)) ∈ 𝓝 (t, x, v) :=
    prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem
  have h := (hs.hasFDerivAt h₀).comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (x,v)))
  simpa [Function.comp_def, jointGas, d, p] using h

/-- Differentiate the equation once at fixed phase point. This already
includes both boundaries and the focus. -/
theorem Along.time (h : Along a b γ μ F f) (hf : Jets (Icc a b) f)
    (hq : Joint (Icc a b) (pair γ μ F F)) :
    TimeOn (Icc a b) f (pair γ μ F F - drift f) := by
  refine timeOn_across_one hf.continuous (ContinuousOn.sub hq hf.drift.continuous) ?_
  intro t ht ht' x v
  simpa only [Pi.sub_def, Pi.sub_apply, sub_sub_cancel] using (h t ht ht' x v).sub (hf.slide ht x v)

end Boltzmann.Fast
