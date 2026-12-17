module

public import Boltzmann.Geometry.Broad
public import Boltzmann.Geometry.SpatialDrop
public import Boltzmann.Geometry.VelocityDrop

/-!
# Large jumps for the non-cutoff law

Section 3, `lem:geometry`, equation `eq:large`. Put together the ordinary
estimate, the spatial drop estimate on a plane disk and the velocity
drop estimate after perpendicular exchange. The numerical version allows
the small perturbations of the tail exponent used in uniqueness.

Lemma 2 (`lem:geometry`). See `Geometry.large_noncutoff_bound` and `Geometry.large_noncutoff`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Set
open scoped ENNReal

/-- Assemble three nonnegative estimates with the same characteristic weight. -/
theorem combine_large {s p γ δ t B S V Z : ℝ} {l : ℕ} {N : Bool} {x v : Vel}
    (A : AngularLaw s N) (hp : 0 ≤ p) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hV : 0 ≤ V) (hZ : 0 ≤ Z)
    (hb : jumpIntegral A.μ v (broadTerm δ p γ l t x v) ≤ ENNReal.ofReal (B * Z))
    (hs : jumpIntegral A.μ v (spatialTerm p γ l t x v) ≤ ENNReal.ofReal (S * Z))
    (hv : jumpIntegral A.μ v (velocityJump p γ l t x v) ≤ ENNReal.ofReal (V * Z)) :
    large A.μ δ p γ l t x v ≤ ENNReal.ofReal ((1 + B + S + V) * Z) := by
  apply (large_split hp A δ γ l t x v).trans
  apply (add_le_add hb (add_le_add hs hv)).trans
  rw [← ENNReal.ofReal_add (mul_nonneg hS hZ) (mul_nonneg hV hZ),
    ← ENNReal.ofReal_add (mul_nonneg hB hZ) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Large jumps for a non-cutoff law with freely specified degree and singularity
exponent. The two strict tail inequalities are stable under a small decrease of p. -/
theorem large_noncutoff_bound {p γ s σ η δ : ℝ} {l : ℕ} (A : AngularLaw s true)
    (hδ : 0 < δ) (hp : 5 < p) (hγ : -3 < γ) (hγ' : γ ≤ 1)
    (hs : s ≤ σ) (hσ : 0 < σ) (hσ' : σ < 1) (hη₀ : 0 ≤ η) (hη : η < 1)
    (hd : degree p γ σ l < η) (ha : 3 < p - γ - (l : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 2, (t = 1 → η = 0) → ∀ x v,
      large A.μ δ p γ l t x v ≤ ENNReal.ofReal (C * E η t x v) := by
  obtain ⟨D, hD, hμ⟩ := A.density_upper hs
  obtain ⟨C, hC, htail⟩ := tail_bound_noncutoff A hs hσ hδ
  have hB := mul_nonneg (mul_nonneg (broadCoeff_nonneg p) hC.le)
    (ordinaryCoeff_nonneg p γ σ η l)
  have hS := mul_nonneg (spatialConstant_nonneg hD.le p) (kineticCoeff_nonneg p γ l)
  have hV := velocityCoeff_nonneg hD.le hp hd hη

  refine ⟨1 + broadCoeff p * C * ordinaryCoeff p γ σ η l +
    spatialConstant D p * kineticCoeff p γ l + velocityCoeff D σ p γ η l, by positivity,
    fun t ht ht' x v => ?_⟩
  have hu := abs_le.mpr (show -1 ≤ 1 - t ∧ 1 - t ≤ 1 from
    ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have hz := zero_le_one.trans (one_le_E η t x v)
  apply combine_large A (by linarith) hB hS hV hz
  · rw [mul_assoc (broadCoeff p * C)]
    have he : 3 < farIndex p γ σ η l := by
      unfold farIndex
      unfold degree at hd
      linarith
    exact broad_estimate hC.le htail (ordinary_bound hp hγ hγ' hσ.le hσ' hη₀ hη he hu ht' x v)
  · rw [mul_assoc (spatialConstant D p)]
    exact spatial_estimate hμ hD.le hp hσ' hη₀ hγ hγ' ha t x v
  · exact velocity_estimate hμ hD.le hσ.le hp hγ' hd hη₀ hη hu
      (or_iff_not_imp_left.mpr fun h e => h (ht' e)) x v

/-- Equation `eq:large` for (N), including all times on the slab if k ≥ 1.
The proof works for every positive δ. -/
theorem large_noncutoff {p γ s : ℝ} (hp : Parameters p γ s true) (A : AngularLaw s true)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 2, (k p γ s = 0 → t ≠ 1) → ∀ x v,
      large A.μ δ p γ (ell p γ s) t x v ≤ ENNReal.ofReal (C * E (eta p γ s) t x v) := by
  have hs : s ≤ sigma p γ s true := by
    unfold sigma
    split
    · rename_i h
      linarith [h.2, hp.alpha_lt_one]
    · exact le_rfl
  have hd : degree p γ (sigma p γ s true) (ell p γ s) < eta p γ s := by
    unfold degree
    have h := hp.delta_lt_eta
    unfold delta at h
    linarith
  obtain ⟨C, hC, h⟩ := large_noncutoff_bound A hδ hp.p_gt hp.γ_gt hp.γ_le hs
    (hp.sigma_pos rfl) hp.sigma_lt_one hp.eta_nonneg hp.eta_lt_one hd
    (by linarith [hp.far_degree_neg])
  exact ⟨C, hC, fun t ht ht' => h t ht (fun e => ite_eq_right (fun hk => ht' hk e))⟩

end Boltzmann.Geometry
