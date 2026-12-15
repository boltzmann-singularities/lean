module

public import BoltzmannBlowup.Fluid.Renormalized.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Passage of integrated balance laws under strong convergence

In the global construction of Remark 4 (`sec:conclude`), strong convergence
at every time is used for the endpoints. The rates converge strongly in
space-time so that we also obtain the laws on all subintervals.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Global.Passage

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
  {f g : ℕ → X → ℝ} {u v : X → ℝ}

/-- Convergence in the integrated absolute difference. Integrability is
recorded for both the sequence and its limit. -/
structure Strong (μ : Measure X) (f : ℕ → X → ℝ) (u : X → ℝ) : Prop where
  /-- Integrability before the limit. -/
  terms : ∀ i, Integrable (f i) μ
  /-- Integrability after the limit. -/
  limit : Integrable u μ
  /-- Strong convergence in L¹. -/
  convergence : Tendsto (fun i => ∫ x, |f i x - u x| ∂μ) atTop (𝓝 0)

/-- Integrals converge under strong convergence. -/
theorem Strong.integral (h : Strong μ f u) :
    Tendsto (fun i => ∫ x, f i x ∂μ) atTop (𝓝 (∫ x, u x ∂μ)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.convergence
    (fun _ => dist_nonneg) (fun i => ?_)
  rw [Real.dist_eq, ← integral_sub (h.terms i) h.limit]
  exact abs_integral_le_integral_abs

/-- Strong convergence on the full slab also holds on any smaller slab. -/
theorem Strong.mono (h : Strong μ f u) (hle : ν ≤ μ) : Strong ν f u := by
  refine ⟨fun i => (h.terms i).mono_measure hle,h.limit.mono_measure hle,?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.convergence
    (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun i => ?_)
  exact integral_mono_measure hle (Eventually.of_forall fun _ => abs_nonneg _)
    ((h.terms i).sub h.limit).abs

/-- Add two rates converging strongly. -/
theorem Strong.add (h : Strong μ f u) (k : Strong μ g v) :
    Strong μ (fun i x => f i x + g i x) (fun x => u x + v x) := by
  refine ⟨fun i => (h.terms i).add (k.terms i),h.limit.add k.limit,?_⟩
  have ht := h.convergence.add k.convergence
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun i => ?_)
  have hi := ((h.terms i).sub h.limit).abs
  have hj := ((k.terms i).sub k.limit).abs
  refine le_trans ?_ (integral_add hi hj).le
  refine integral_mono (((h.terms i).add (k.terms i)).sub (h.limit.add k.limit)).abs
    (hi.add hj) (fun x => ?_)
  change |f i x + g i x - (u x + v x)| ≤ |f i x - u x| + |g i x - v x|
  rw [add_sub_add_comm]
  exact abs_add_le _ _

/-- Transfer the two boundary terms and the integrated balance
simultaneously on all closed subintervals. -/
theorem strong_balance {U : ℝ} {R W : ℕ → ℝ → Phase → ℝ} {r w : ℝ → Phase → ℝ}
    (h : ∀ i, Renormalized.Balance 0 U (R i) (W i))
    (hr : ∀ t ∈ Icc 0 U, Strong (volume.prod volume) (fun i => R i t) (r t))
    (hw : Strong (Renormalized.slab 0 U) (fun i => Function.uncurry (W i)) (Function.uncurry w)) :
    Renormalized.Balance 0 U r w := by
  refine ⟨fun t ht => (hr t ht).limit,hw.limit,?_⟩
  intro a ha b hb hab
  have hμ : Renormalized.slab a b ≤ Renormalized.slab 0 U :=
    Measure.prod_mono (Measure.restrict_mono (Icc_subset_Icc ha.1 hb.2) le_rfl) le_rfl
  have hs := hw.mono hμ
  have h₁ := (hr b hb).integral.sub (hr a ha).integral
  have h₂ := hs.integral
  rw [integral_prod _ hs.limit] at h₂
  refine tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall fun i => ?_))
  rw [integral_prod _ (hs.terms i)]
  exact ((h i).identity a ha b hb hab).symm

end BoltzmannBlowup.Fluid.Global.Passage
