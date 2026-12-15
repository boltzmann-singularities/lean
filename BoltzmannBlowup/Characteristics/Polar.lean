module

public import BoltzmannBlowup.Conventions
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Bounding a cubic angular integral by the volume of a region

For the gain estimate (2.4), the reciprocal of the product of the
outgoing brackets gives a radial function on the sphere. The integral
of its cube against ordinary surface area is three times the volume
enclosed by that radial function. We only need an upper bound for this
volume, so it suffices to place all open radial segments inside a set C.

§2.2, `eq:angular` (2.4). Main declarations `polar_lintegral_le` and `polar_integral_le`.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace BoltzmannBlowup

/-- Compare the polar region cut out by R with any enclosing set. -/
theorem polar_lintegral_le {R : sphere (0 : Vel) 1 → ℝ}
    (hm : Measurable R) (hp : ∀ σ, 0 < R σ) {C : Set Vel}
    (hc : ∀ σ (r : ℝ), 0 < r → r < R σ → r • σ.val ∈ C) :
    (∫⁻ σ, ENNReal.ofReal (R σ ^ 3 / 3) ∂(volume : Measure Vel).toSphere) ≤
      volume C := by
  let s : Set (sphere (0 : Vel) 1 × Ioi (0 : ℝ)) :=
    {p | p.2.val < R p.1}
  have hs : MeasurableSet s :=
    measurableSet_lt (measurable_subtype_coe.comp measurable_snd) (hm.comp measurable_fst)
  have hμ := (volume : Measure Vel).measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ Vel - 1 = 2 by simp [Vel]] at hμ
  have he : ((volume : Measure Vel).toSphere.prod (Measure.volumeIoiPow 2)) s =
      ∫⁻ σ, ENNReal.ofReal (R σ ^ 3 / 3) ∂(volume : Measure Vel).toSphere := by
    rw [Measure.prod_apply hs]
    refine lintegral_congr fun σ => ?_
    change Measure.volumeIoiPow 2 (Iio (⟨R σ, hp σ⟩ : Ioi (0 : ℝ))) = _
    rw [Measure.volumeIoiPow_apply_Iio]
    norm_num
  rw [← he, ← hμ.measure_preimage hs.nullMeasurableSet,
    comap_subtype_coe_apply (measurableSet_singleton _).compl, ← Homeomorph.image_symm]
  apply measure_mono
  rintro _ ⟨_, ⟨⟨σ, r⟩, h, rfl⟩, rfl⟩
  rw [homeomorphUnitSphereProd_symm_apply_coe]
  exact hc σ r.val r.property h

/-- The resulting bound on the genuine surface integral, including
integrability of the cubic power. -/
theorem polar_integral_le {R : sphere (0 : Vel) 1 → ℝ}
    (hm : Measurable R) (hp : ∀ σ, 0 < R σ) {C : Set Vel}
    (hc : ∀ σ (r : ℝ), 0 < r → r < R σ → r • σ.val ∈ C)
    {c : ℝ} (h₀ : 0 ≤ c) (hv : volume C ≤ ENNReal.ofReal c) :
    Integrable (fun σ => R σ ^ 3) (volume : Measure Vel).toSphere ∧
      (∫ σ, R σ ^ 3 ∂(volume : Measure Vel).toSphere) ≤ 3 * c := by
  have hl := (polar_lintegral_le hm hp hc).trans hv
  have hnn : 0 ≤ᵐ[(volume : Measure Vel).toSphere] (fun σ => R σ ^ 3 / 3) :=
    ae_of_all _ fun σ => (div_pos (pow_pos (hp σ) 3) (by norm_num)).le
  have hm' : Measurable (fun σ => R σ ^ 3 / 3) := by fun_prop
  have hi := (lintegral_ofReal_ne_top_iff_integrable hm'.aestronglyMeasurable hnn).mp
    (ne_of_lt (hl.trans_lt ENNReal.ofReal_lt_top))
  constructor
  · have he (a : ℝ) : (3 : ℝ) * (a ^ 3 / 3) = a ^ 3 := by ring
    simpa only [he] using hi.const_mul (3 : ℝ)
  · rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, integral_div,
      ENNReal.ofReal_le_ofReal_iff h₀] at hl
    linarith only [hl]

end BoltzmannBlowup
