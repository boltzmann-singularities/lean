module

public import Boltzmann.Uniqueness.Transport
public import Boltzmann.Geometry.LargeLine
public import Boltzmann.Parameters

/-!
# Time integrals of the comparison weight

For the cutoff argument of §6, `eq:large` is a bound on the whole
characteristic integral. Finiteness also justifies conversion from
positive integrals to ordinary integrals there.

Equation (3.3) (`eq:large`). See `Uniqueness.line_E` and `Uniqueness.line_cutoff`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Uniqueness
open Geometry Set MeasureTheory Filter
open scoped ENNReal

/-- The explicit weight E satisfies the line bound with a common constant. -/
theorem line_E {η : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1) :
    LineBound (E η) (16 / (1 - η)) := by
  intro y v
  have h := E_line_integral_le hη₀ hη y v
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
    setIntegral_congr_set Ioc_ae_eq_Icc] at h
  exact ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le
    (by norm_num : (0 : ℝ) ≤ 2)).mp (E_line_integrable hη₀ hη y v), h⟩

/-- A positive integral bound can be used directly in the comparison
theorem for the cutoff case of §6. -/
theorem line_cutoff {p γ s C : ℝ} (hp : Parameters p γ s false) (A : AngularLaw s false)
    (hC : 0 < C) (h : ∀ y v, (∫⁻ t in Icc (0 : ℝ) 2,
      large A.μ 0 p γ (ell p γ s) t (y + t • v) v) ≤ ENNReal.ofReal C) :
    LineBound (collisionWeight p γ s A) (16 / (1 - eta p γ s) + C) := by
  intro y v
  obtain ⟨hi, hb⟩ := line_E hp.eta_nonneg hp.eta_lt_one y v
  let G := fun t => large A.μ 0 p γ (ell p γ s) t (y + t • v) v
  have hm : Measurable G := measurable_large_line _ _ _ _ _ _ _
  have ht : (∫⁻ t in Icc (0 : ℝ) 2, G t) ≠ ∞ :=
    (lt_of_le_of_lt (h y v) ENNReal.ofReal_lt_top).ne
  have hfin := ae_lt_top hm ht
  have hiG := (integrable_toReal_iff hm.aemeasurable
    (hfin.mono fun _ h => h.ne)).mpr ht
  have hbG : (∫ t in Icc (0 : ℝ) 2, (G t).toReal) ≤ C := by
    rw [integral_toReal hm.aemeasurable hfin]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h _ _)).trans_eq (ENNReal.toReal_ofReal hC.le)
  refine ⟨hi.add hiG, ?_⟩
  change (∫ t in Icc (0 : ℝ) 2, E (eta p γ s) t (y + t • v) v + (G t).toReal) ≤ _
  rw [integral_add hi hiG]
  exact add_le_add hb hbG

end Boltzmann.Uniqueness
