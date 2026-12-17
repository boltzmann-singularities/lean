module

public import BoltzmannSoft.Angular.Euclidean

/-!
# Null sets of collision cosines

Section 1.1, `eq:be` (1.1), and Remark 4. In both dimensions the angular
projection is the same at each incoming axis. Applying Fubini away from
the null velocity diagonal gives `collision_cosine_quasiMeasurePreserving`.
This permits changing representatives of the angular density in the
original product integral.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace

namespace BoltzmannSoft.Isotropy

variable {n : ℕ} [NeZero n]
local notation "E" => Space n
local notation "U" => Direction n

/-- A null set of cosines for every unit axis pulls back to a null set
of collision pairs for each test velocity. -/
theorem collision_cosine_quasiMeasurePreserving
    {ν : Measure U} [SFinite ν] {ρ : Measure ℝ}
    (hν : ∀ e : E, ‖e‖ = 1 → ν.map (fun σ : U => ⟪e, σ.val⟫) ≪ ρ) (v : E) :
    QuasiMeasurePreserving
      (fun z : E × U => ⟪‖v - z.1‖⁻¹ • (v - z.1), z.2.val⟫)
      ((volume : Measure E).prod ν) ρ := by
  let c := fun z : E × U => ⟪‖v - z.1‖⁻¹ • (v - z.1), z.2.val⟫
  have hm : Measurable c := by unfold c; fun_prop
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk (fun s hs h0 => ?_)⟩
  change ((volume : Measure E).prod ν).map c s = 0
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), ← lintegral_zero_fun]
  refine lintegral_congr_ae ?_
  filter_upwards [volume.ae_ne v] with w hw
  let e := ‖v - w‖⁻¹ • (v - w)
  have he : ‖e‖ = 1 := by
    rw [show e = ‖v - w‖⁻¹ • (v - w) from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw.symm))]
  have hσ : Measurable (fun σ : U => ⟪e, σ.val⟫) := by fun_prop
  change ν ((fun σ : U => ⟪e, σ.val⟫) ⁻¹' s) = 0
  rw [← Measure.map_apply hσ hs]
  exact hν e he h0

end BoltzmannSoft.Isotropy
