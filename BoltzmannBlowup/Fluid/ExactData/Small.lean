module

public import BoltzmannBlowup.Fluid.ExactData.Taylor

/-!
# Spatial Sobolev bound for the exact initial discrepancy

For the comparison in §2 (`sec:regular`, `eq:approx`), we integrate
the squared jet errors on six-dimensional phase space and choose a
single bound through the sixth spatial derivative.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Thermal.ExactData

open BoltzmannBlowup.Fluid.Regular BoltzmannBlowup.Fluid.Energy
open scoped SchwartzMap

/-- The compensating weight is integrable on the six-dimensional
phase space. -/
theorem weight_integrable : Integrable (fun z : Phase => (1+‖z‖)^(-(8:ℝ))) :=
  integrable_one_add_norm (E := Phase) (μ := volume.prod volume)
    (by norm_num [Phase,Vel,Module.finrank_prod])

/-- Integrate the decaying square on all of phase space. -/
theorem square_integral {g : Phase → ℝ} (hg : Continuous g) {ε C : ℝ}
    (hb : ∀ z, |g z| ≤ C / (1+‖z‖)^4 * ε) :
    Integrable (fun z => g z ^ 2) ∧ (∫ z, g z ^ 2) ≤
      (C ^ 2 * ∫ z : Phase, (1+‖z‖)^(-(8:ℝ))) * ε ^ 2 := by
  have hle (z : Phase) : g z ^ 2 ≤ (C ^ 2 * ε ^ 2) * (1+‖z‖)^(-(8:ℝ)) := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hb z) 2
    rw [sq_abs] at h
    refine h.trans (le_of_eq ?_)
    rw [Real.rpow_neg (by positivity),Real.rpow_ofNat,← inv_pow,div_eq_mul_inv,← inv_pow]
    ring
  have hi := weight_integrable.const_mul (C ^ 2 * ε ^ 2)
  have hs : Integrable (fun z => g z ^ 2) := by
    refine hi.mono' (hg.pow 2).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle z
  refine ⟨hs,(integral_mono hs hi hle).trans (le_of_eq ?_)⟩
  rw [integral_const_mul]
  ring

variable {u : Vel → Vel} {ψ : Vel → ℝ} {r a ε : ℝ} {F : 𝓢(Domain,ℝ)}

/-- Uniform comparison with the leading mode in phase L² for all
spatial derivatives through order six. -/
theorem Extension.small_initial (h : Extension u ψ r F) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ε a, 0 < ε → ε ≤ r → |a| ≤ 1 →
      SmallInitial (D * ε ^ 2) (datum ε u ψ a)
        (fun x v => sqrtM v * Expansion.lead (u x) (a*ψ x) v) := by
  choose C _ hC using h.error_bound
  let bound (l : List (Fin 3)) := C l ^ 2 * ∫ z : Phase, (1+‖z‖)^(-(8:ℝ))
  obtain ⟨B,hB⟩ := ((List.finite_length_le (Fin 3) 6).image bound).bddAbove
  refine ⟨max B 0,le_max_right _ _,fun ε a he hr ha l hl => ?_⟩
  let g (z : Phase) := xJet l (fun x v => datum ε u ψ a x v -
    sqrtM v * Expansion.lead (u x) (a*ψ x) v) z.1 z.2
  have hg : Continuous g := by
    have hs : |ε| ≤ r := by rwa [abs_of_pos he]
    simp only [g,h.error_jet hs ha]
    unfold point
    fun_prop
  obtain ⟨hi,hm⟩ := square_integral hg (hC l ε a he hr ha)
  have hb : bound l ≤ B := hB (mem_image_of_mem bound (show l ∈ {k | k.length ≤ 6} from hl))
  exact ⟨hi,hm.trans (mul_le_mul_of_nonneg_right (hb.trans (le_max_left _ _)) (sq_nonneg _))⟩


end BoltzmannBlowup.Fluid.Thermal.ExactData
