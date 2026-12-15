module

public import BoltzmannBlowup.Fluid.Current.Comparison
public import BoltzmannBlowup.Fluid.MatrixNorm.Basic

/-!
# The cost of replacing the nonlinear current by the compensated pulse

The estimate after (6.1), before `eq:match` is deduced in §6.1.
The constant depends on the uniform gradient bound and the spatial
Sobolev constant. Both conventions for the matrix norm are included.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid.Current

open Perturb

/-- The square-root power of the length scale, uniform on gradient-bounded sets. -/
theorem rescaled_error {D : ℝ} (hD : 0 < D) : ∃ C > (0 : ℝ), ∀ {r : ℝ} {f : Vel → Vel},
    0 < r → MemX f → gradNorm f ≤ D →
    MatrixNorm.full (Rough.classical (rescale r f)) ≤ xNorm (rescale r f) ∧
      xNorm (rescale r f) ≤ C * Real.sqrt r := by
  obtain ⟨K,hK,hk⟩ := sobolev_X
  refine ⟨K * D, mul_pos hK hD, fun {r f} hr hf hg =>
    ⟨MatrixNorm.full_le_size (Rough.finite_classical (hf.rescale hr)),?_⟩⟩
  rw [xNorm_rescale hf hr, mul_comm (K * D)]
  exact mul_le_mul_of_nonneg_left ((hk _ hf).trans
    (mul_le_mul_of_nonneg_left hg hK.le)) (Real.sqrt_nonneg _)

/-- The printed inequality for the full current error in the Euclidean matrix norm. -/
theorem Output.rescaled_of_free {ε T : ℝ} {F H : Gas} {u : Field}
    (h : Output ε T u H F) (hmem : ∀ t ∈ Ico 0 T, MemX (current ε H t)) :
    ∃ C > (0 : ℝ), ∀ t ∈ Ico 0 T,
      let f := rescale (ell T t) (current ε F t - leading ε T t • current ε H t)
      MemX f ∧ MatrixNorm.full (Rough.classical f) ≤ C * Real.sqrt (ell T t) := by
  obtain ⟨D,hD,hd⟩ := h.gradient
  obtain ⟨C,hC,hc⟩ := rescaled_error hD
  refine ⟨C,hC,fun t ht => ?_⟩
  have hr : 0 < ell T t := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  have hm := (h.mem t ht).sub ((hmem t ht).smul (leading ε T t))
  obtain ⟨h₁,h₂⟩ := hc hr hm (hd t ht)
  exact ⟨hm.rescale hr,h₁.trans h₂⟩

/-- The printed inequality for the full current error in the Euclidean matrix norm. -/
theorem Output.rescaled {ε T δ : ℝ} {F H : Gas} {u : Field} {b : Bool}
    (h : Output ε T u H F) (hh : Pulse.Output ε T u b δ H) :
    ∃ C > (0 : ℝ), ∀ t ∈ Ico 0 T,
      let f := rescale (ell T t) (current ε F t - leading ε T t • current ε H t)
      MemX f ∧ MatrixNorm.full (Rough.classical f) ≤ C * Real.sqrt (ell T t) :=
  h.rescaled_of_free (fun _ ht => hh.current_mem _ ht.2)

end BoltzmannBlowup.Fluid.Current
