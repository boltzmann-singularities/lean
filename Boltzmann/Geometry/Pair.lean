module

public import Boltzmann.Geometry.PairSpatial
public import Boltzmann.Geometry.PairKinetic

/-!
# Integrable majorant for the symmetric weak formulation

Section 5 (`sec:limit`), the weak formulation of `eq:boltz`.
In `integrable_pairCost` the two spatial tails are integrated together
over the whole space and the full time slab. The resulting inverse
relative-speed gain suffices for a quadratic averaged Taylor bound,
which also covers every angular order below one.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry
open MeasureTheory Set Filter
open scoped ENNReal

/-- Majorant for a pair tested by an increment of order 1 + r². -/
def pairCost (p γ t : ℝ) (x v w : Vel) : ℝ :=
  ‖v - w‖ ^ γ * (1 + ‖v - w‖ ^ 2) * W p t x v * W p t x w

/-- Nonnegativity of the pair majorant. -/
theorem pairCost_nonneg (p γ t : ℝ) (x v w : Vel) : 0 ≤ pairCost p γ t x v w := by
  have hv := bracket_pos v
  have hw := bracket_pos w
  have hv' : 0 < H t x v := bracket_pos _
  have hw' : 0 < H t x w := bracket_pos _
  unfold pairCost W
  positivity

/-- Joint measurability of the pair majorant. -/
theorem measurable_pairCost (p γ : ℝ) :
    Measurable (fun a : ℝ × Vel × Vel × Vel => pairCost p γ a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  unfold pairCost W H Y bracket
  fun_prop

/-- Pointwise estimate after the integrals in x and t. -/
theorem pairCost_spatial {p γ : ℝ} (hp : 5 < p) (hγ : γ ≤ 1) (v w : Vel) :
    (∫⁻ t in Icc (0 : ℝ) 2, ∫⁻ x, ENNReal.ofReal (pairCost p γ t x v w)) ≤
      ENNReal.ofReal (2 * pairSpatialCoeff (m p) * pairKinetic p γ v w) := by
  let c := ‖v - w‖ ^ γ * (1 + ‖v - w‖ ^ 2) * (bracket v ^ (-p) * bracket w ^ (-p))
  have hv := bracket_pos v
  have hw := bracket_pos w
  have hc : 0 ≤ c := by unfold c; positivity
  have he : (∫⁻ t in Icc (0 : ℝ) 2, ∫⁻ x, ENNReal.ofReal (pairCost p γ t x v w)) =
      ENNReal.ofReal c * pairSpatial (m p) v w := by
    rw [pairSpatial, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun t => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul hc]
    unfold c pairCost W
    congr 1
    ring

  rw [he]
  apply (mul_le_mul_right (pairSpatial_bound (by unfold m; linarith : 3 < m p) v w) _).trans
  rw [← ENNReal.ofReal_mul hc]
  apply ENNReal.ofReal_le_ofReal
  have hi := mul_le_mul_of_nonneg_left (pairKinetic_bound (by linarith : 0 ≤ p) hγ v w)
    (pairSpatialCoeff_nonneg (m p))
  unfold c
  simp only [div_eq_mul_inv] at hi ⊢
  linarith only [hi]

/-- Tonelli in an order adapted to the weak pair estimate. -/
theorem lintegral_space_time_last {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (ν : Measure ℝ) [SFinite ν]
    {f : ℝ × Vel × α → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ a, f a ∂ν.prod (volume.prod μ)) = ∫⁻ z, ∫⁻ t, ∫⁻ x, f (t, x, z) ∂volume ∂ν ∂μ := by
  have hm : Measurable (fun p : ℝ × α => ∫⁻ x, f (p.1, x, p.2)) :=
    (hf.comp (show Measurable (fun p : (ℝ × α) × Vel => (p.1.1, p.2, p.1.2))
      by fun_prop)).lintegral_prod_right'
  rw [lintegral_prod _ hf.aemeasurable]
  apply Eq.trans _ (lintegral_lintegral_swap
    (f := fun t z => ∫⁻ x, f (t, x, z)) hm.aemeasurable)
  refine lintegral_congr fun t => ?_
  exact lintegral_prod_symm' _ (hf.comp (show Measurable
    (fun p : Vel × α => (t, p)) by fun_prop))


/-- Absolute integrability of the quadratic Taylor majorant on the full slab.
No compact support in x is necessary. -/
theorem integrable_pairCost {p γ : ℝ} (hp : 5 < p) (hγ : -3 < γ) (hγ' : γ ≤ 1) :
    Integrable (fun a : ℝ × Vel × Vel × Vel => pairCost p γ a.1 a.2.1 a.2.2.1 a.2.2.2)
      ((volume.restrict (Icc (0 : ℝ) 2)).prod (volume.prod (volume.prod volume))) := by
  let f (a : ℝ × Vel × Vel × Vel) := pairCost p γ a.1 a.2.1 a.2.2.1 a.2.2.2
  let μ := (volume : Measure Vel).prod (volume : Measure Vel)
  let ν := volume.restrict (Icc (0 : ℝ) 2)
  have hm : Measurable f := measurable_pairCost p γ
  have hn : 0 ≤ᵐ[ν.prod (volume.prod μ)] f :=
    ae_of_all _ (fun a => pairCost_nonneg p γ a.1 a.2.1 a.2.2.1 a.2.2.2)
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
  rw [lintegral_space_time_last μ ν hm.ennreal_ofReal]
  let g := fun a : Vel × Vel => 2 * pairSpatialCoeff (m p) * pairKinetic p γ a.1 a.2
  have hi : Integrable g μ := (integrable_pairKinetic hp hγ).const_mul (2 * pairSpatialCoeff (m p))
  have hgn : 0 ≤ᵐ[μ] g := ae_of_all _ fun a =>
    mul_nonneg (mul_nonneg (by norm_num) (pairSpatialCoeff_nonneg (m p)))
      (pairKinetic_nonneg p γ a.1 a.2)
  apply lt_of_le_of_lt _ ((hasFiniteIntegral_iff_ofReal hgn).mp hi.hasFiniteIntegral)
  exact lintegral_mono fun a => pairCost_spatial hp hγ' a.1 a.2

/-- Set-integral formulation of the full spacetime estimate. -/
theorem integrableOn_pairCost {p γ : ℝ} (hp : 5 < p) (hγ : -3 < γ) (hγ' : γ ≤ 1) :
    IntegrableOn (fun a : ℝ × Vel × Vel × Vel => pairCost p γ a.1 a.2.1 a.2.2.1 a.2.2.2)
      (Icc (0 : ℝ) 2 ×ˢ univ) := by
  have h := integrable_pairCost hp hγ hγ'
  rw [Measure.restrict_prod_eq_prod_univ] at h
  exact h

end Boltzmann.Geometry
