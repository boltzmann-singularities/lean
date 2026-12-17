module

public import Boltzmann.Angular.WeightedJump
public import Boltzmann.Construction.Masks
public import Boltzmann.Geometry.Ordinary

/-!
# Weighted cost of the lower-order commutator

Section 4, choice of constants. For a splitting radius δ, the coefficient
of the Hessian in the integrated bound decreases like δ^(2−2σ). Only
the lower derivatives pay the large-jump constant.

Equation (4.5) (`eq:small`). See `Absorption.small_cost` and `Absorption.split_cost`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Absorption
open Set MeasureTheory Geometry Filter
open scoped ENNReal

variable {p γ s σ t K Cg Ch M δ ρ : ℝ} {l : ℕ} {x v z : Vel}
  {μ : Measure ℝ} {a : ℝ → ℝ} {G h : Vel → ℝ}

/-- The small-jump part after integrating in the angular variable. -/
theorem small_cost (A : AngularLaw s true) (hσ : s ≤ σ) (hσ' : σ < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 16 →
    ∀ {μ : Measure ℝ}, μ ≤ A.μ → ∀ {a : ℝ → ℝ} {γ K : ℝ}, RadialControl a γ K →
    ∀ {p t : ℝ} {x v : Vel} {Cg Ch M : ℝ} {G h : Vel → ℝ},
    VelocityBound p 0 t x Cg G → VelocityBound p 0 t x Ch (fun w => ‖h w‖) →
    ContDiff ℝ 2 h → 0 ≤ M →
    (∀ w : Vel, ‖w - v‖ ≤ L x v / 16 →
      ‖iteratedFDeriv ℝ 2 h w‖ ≤ M * W p t x v / L x v ^ 2) → ∀ (l : ℕ) z,
      (∫⁻ ρ in smallAngles δ x v z, ENNReal.ofReal (G z * ‖angularDifference a h v z ρ‖) ∂μ) ≤
        ENNReal.ofReal (bilinearScale K Cg 1 0 p t x v *
          (Ch * (∫ ρ, ρ ^ 2 ∂A.μ) + M * (B * δ ^ (2 - 2 * σ))) *
            ordinary γ σ l p t x v z) := by
  obtain ⟨B, hB, hb⟩ := moment_bound A hσ hσ'
  refine ⟨B, hB, ?_⟩
  intro δ hδ hδ' μ hμ a γ K ha p t x v Cg Ch M G h hg hh hc hM h₂ l z
  have hs := bilinearScale_nonneg ha.nonneg hg.nonneg zero_le_one 0 p t x v
  have hw := lossWeight_nonneg p γ l t x v z
  have hCh := hh.nonneg
  have hi := (hb hδ hμ hCh hM x v z).const_mul (mul_nonneg hs hw)
  apply lintegral_ofReal_le_bound (hi.trans ?_) (fun _ => by positivity)
  · have hρ := A.ae_mem.filter_mono
      (ae_mono ((Measure.restrict_le_self (μ := μ) (s := smallAngles δ x v z)).trans hμ))
    filter_upwards [hρ, ae_restrict_mem (measurableSet_smallAngles δ x v z)] with ρ hρ hq
    exact jump_bound ha hg hh hc hM h₂ hδ' hρ hq l
  · rw [ordinary, ← lossWeight_eq]
    exact le_of_eq (by ring)

/-- Carleman cost with a separate Hessian contribution. -/
theorem split_cost (hp : Parameters p γ s true) (A : AngularLaw s true) :
    ∃ B : ℝ, 0 < B ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 16 →
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Measure ℝ}, μ ≤ A.μ →
    ∀ {a : ℝ → ℝ} {K : ℝ}, RadialControl a γ K →
    ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 2 → (k p γ s = 0 → t ≠ 1) →
    ∀ {x v : Vel} {Cg Ch M : ℝ} {G h : Vel → ℝ},
    VelocityBound p 0 t x Cg G → VelocityBound p 0 t x Ch (fun w => ‖h w‖) →
    ContDiff ℝ 2 h → 0 ≤ M →
    (∀ w : Vel, ‖w - v‖ ≤ L x v / 16 →
      ‖iteratedFDeriv ℝ 2 h w‖ ≤ M * W p t x v / L x v ^ 2) →
      carlemanCost a μ G h v ≤ ENNReal.ofReal
        ((C * Ch + B * δ ^ (2 - 2 * sigma p γ s true) * M) *
          K * Cg * E (eta p γ s) t x v * W p t x v) := by
  let σ := sigma p γ s true
  let l := ell p γ s
  let η := eta p γ s
  let F := ordinaryCoeff p γ σ η l
  have hF : 0 ≤ F := ordinaryCoeff_nonneg _ _ _ _ _
  let R := ∫ ρ, ρ ^ 2 ∂A.μ
  have hR : 0 ≤ R := integral_nonneg sq_nonneg
  obtain ⟨B, hB, hb⟩ := small_cost A (s_le_sigma hp) hp.sigma_lt_one
  refine ⟨2 * B * F + 1, by positivity, ?_⟩
  intro δ hδ hδ'
  obtain ⟨D, hD, hd⟩ := large_noncutoff hp A hδ
  refine ⟨2 * (R * F + D), by positivity, ?_⟩
  intro μ hμ a K ha t ht ht' x v Cg Ch M G h hg hh hc hM h₂
  have hρ := A.ae_mem.filter_mono (ae_mono hμ)
  let S := bilinearScale K Cg 1 0 p t x v
  let Q := Ch * R + M * (B * δ ^ (2 - 2 * σ))
  have hK := ha.nonneg
  have hCg := hg.nonneg
  have hCh := hh.nonneg
  have hs : 0 ≤ S := bilinearScale_nonneg hK hCg zero_le_one 0 p t x v
  have hq : 0 ≤ Q := by unfold Q; positivity
  have hW := W_pos p t x v
  have hE : 0 < E η t x v := zero_lt_one.trans_le (one_le_E _ _ _ _)
  have hm : Measurable (fun z => ENNReal.ofReal (S * Q * ordinary γ σ l p t x v z)) :=
    (measurable_const.mul (measurable_ordinary _ _ _ _ _ _ _)).ennreal_ofReal
  apply (carlemanCost_split ha hρ hc.continuous hg.positive δ x v hm
    (hb hδ hδ' hμ ha hg hh hc hM h₂ l)).trans
  have hi := (ordinary_estimate hp ht ht' x v).const_mul (mul_nonneg hs hq)
  have hsmall := hi.lintegral (fun z => mul_nonneg (mul_nonneg hs hq)
    (ordinary_nonneg _ _ _ _ _ _ _ z))
  have hlarge := (absoluteLarge_le hρ hg hh (Nat.zero_le l) hK δ γ v).trans
    (mul_le_mul_right ((large_mono hμ _ _ _ _ _ _ _).trans (hd t ht ht' x v)) _)
  apply (add_le_add hsmall hlarge).trans
  have hs' := bilinearScale_nonneg hK hCg hCh (0 + 0) p t x v
  rw [← ENNReal.ofReal_mul hs', ← ENNReal.ofReal_add
    (mul_nonneg (mul_nonneg hs hq) (mul_nonneg hF hE.le))
    (mul_nonneg hs' (mul_nonneg hD.le hE.le))]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [S, Q, F, σ, η, l, bilinearScale, Nat.add_zero, pow_zero]
  have hex : 0 ≤ δ ^ (2 - 2 * sigma p γ s true) * M * K * Cg *
      E (eta p γ s) t x v * W p t x v := by positivity
  linarith only [hex]

end Boltzmann.Absorption
