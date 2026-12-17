module

public import Boltzmann.Angular.WeightedCost
public import Boltzmann.Construction.Bilinear

/-!
# The commutator with N−2 derivatives on the second factor

Section 4, choice of constants. The estimate is stated for an arbitrary
positive coefficient ζ of the highest two word derivatives. This is
obtained by first choosing the small-jump radius, before estimating
the complementary region. All constants are independent of n.

Equation (4.9) (`eq:bootstrap`). See `exists_small_radius` and `regularQ_absorption`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Set MeasureTheory Geometry
open scoped ContDiff

variable {p γ s : ℝ}

/-- Choice of the splitting radius that reduces a coefficient at the
rate δ^(2−2σ). -/
theorem exists_small_radius {σ ζ C : ℝ} (hσ : σ < 1) (hζ : 0 < ζ) (hC : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 16 ∧ C * δ ^ (2 - 2 * σ) ≤ ζ := by
  have he : 0 < 2 - 2 * σ := by linarith
  have h : 0 < ζ / C := div_pos hζ hC
  let D := (ζ / C) ^ (2 - 2 * σ)⁻¹
  have hD : 0 < D := by unfold D; positivity
  refine ⟨min (1 / 16) D, by positivity, min_le_left _ _, ?_⟩
  rw [← le_div_iff₀' hC]
  exact (Real.rpow_le_rpow (by positivity) (min_le_right _ D) he.le).trans_eq
    (Real.rpow_inv_rpow h.le he.ne')

/-- Arbitrarily small top-order coefficient in the N−2 case of
`eq:bootstrap`. The bound M is only used on the velocity Hessian. -/
theorem regularQ_absorption (hp : Parameters p γ s true) (A : AngularLaw s true) (j : ℕ)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Measure ℝ}, μ ≤ A.μ → ∀ {n : ℝ}, 0 < n →
      ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 2 → (k p γ s = 0 → t ≠ 1) →
      ∀ {Cg Ch M : ℝ} {g h : Gas}, 0 ≤ Cg → 0 ≤ Ch → 0 ≤ M → SliceBound p t Cg g →
      SliceBound p t Ch h → ContDiff ℝ ∞ (fun z : Vel × Vel => h t z.1 z.2) →
      (∀ I : List TransportField, I.length ≤ 2 → SliceBound p t M (word I h)) → ∀ x v,
      |regularQ γ μ n j g h t x v| ≤
        (C * Ch + ζ * M) * Cg * E (eta p γ s) t x v * W p t x v := by
  obtain ⟨K, hK, ha⟩ := radialWord_control hp.γ_gt hp.γ_le j
  obtain ⟨D, hD, hd⟩ := velocity_hessian_bound (show 0 ≤ p by linarith [hp.p_gt]) 0
  obtain ⟨B, hB, hb⟩ := Absorption.split_cost hp A
  obtain ⟨δ, hδ, hδ', hζ'⟩ := exists_small_radius hp.sigma_lt_one hζ
    (show 0 < B * D * K by positivity)
  obtain ⟨C, hC, hc⟩ := hb hδ hδ'
  refine ⟨C * K, by positivity, ?_⟩
  intro μ hμ n hn t ht ht' Cg Ch M g h hg hh hM hgb hhb hf hZ x v
  have h₀ : VelocityBound p 0 t x Cg (fun z => |g t x z|) :=
    ⟨hg, fun _ => abs_nonneg _, fun z => by simpa using hgb x z⟩
  have h₁ : VelocityBound p 0 t x Ch (fun z => ‖h t x z‖) :=
    ⟨hh, fun _ => norm_nonneg _, fun z => by simpa using hhb x z⟩
  have hv : ContDiff ℝ 2 (h t x) := (hf.of_le (by simp)).comp
    (contDiff_const.prodMk contDiff_id)
  have h₂ (w : Vel) (hw : ‖w - v‖ ≤ L x v / 16) :
      ‖iteratedFDeriv ℝ 2 (h t x) w‖ ≤ D * M * W p t x v / L x v ^ 2 := by
    simpa only [pow_zero, mul_one] using hd ht hf x v hM
      (fun I hI z => by simpa using hZ I hI x z) w hw
  have hE : 0 < E (eta p γ s) t x v := zero_lt_one.trans_le (one_le_E _ _ _ _)
  have hW := W_pos p t x v
  apply abs_carleman_le (by positivity)
  apply (hc hμ (ha n hn) ht ht' h₀ h₁ hv (by positivity) h₂).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ hW.le
  apply mul_le_mul_of_nonneg_right _ hE.le
  apply mul_le_mul_of_nonneg_right _ hg
  linarith only [mul_le_mul_of_nonneg_right hζ' hM]

end Boltzmann
