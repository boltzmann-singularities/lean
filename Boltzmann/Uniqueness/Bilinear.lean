module

public import Boltzmann.Construction.SmallJump
public import Boltzmann.Construction.Weight
public import Boltzmann.Geometry.LargeNoncutoff
public import Boltzmann.Geometry.Ordinary

/-!
# General weighted bilinear estimate

Section 4, `eq:bilin`, and its use in §6. The quantitative estimate keeps
absolute values outside the azimuthal average and inside both remaining
integrals. It is uniform over all angular submeasures, including the
regularisations, hard restrictions and the limiting law.

Equation (4.4) (`eq:bilin`). See `large_le_collisionWeight` and `carlemanCost_bound`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Geometry Set MeasureTheory Filter
open scoped ENNReal

variable {p γ s t : ℝ} {N : Bool}

/-- For a finite angular law, at any fixed phase point the large-angle
cost is finite. The constant here need not be uniform in the point. -/
theorem large_finite_of_ordinary {μ : Measure ℝ} [IsFiniteMeasure μ] {δ σ D : ℝ}
    {l : ℕ} {x v : Vel} (hp : 0 ≤ p)
    (ho : IntegralBound (ordinary γ σ l p t x v) D volume) :
    large μ δ p γ l t x v < ∞ := by
  let R := 1 + 1 / W p t x v
  have hW := W_pos p t x v
  have hR : 0 ≤ R := by unfold R; positivity
  let F := fun z => ENNReal.ofReal (R * ordinary γ σ l p t x v z)
  have hi : (∫⁻ z, F z) < ∞ :=
    lt_of_le_of_lt ((ho.const_mul hR).lintegral
      (fun z => mul_nonneg hR (ordinary_nonneg _ _ _ _ _ _ _ _))) ENNReal.ofReal_lt_top
  apply lt_of_le_of_lt (b := ∫⁻ z, F z * μ univ)
  · unfold large jumpIntegral
    apply lintegral_mono
    intro z
    dsimp only
    rw [← lintegral_const]
    apply lintegral_mono
    intro ρ
    dsimp only
    conv_rhs => rw [show F z = ∫⁻ _ : Vel, F z ∂azimuth (z - v) by simp]
    apply lintegral_mono
    intro ω
    dsimp only
    split
    · apply ENNReal.ofReal_le_ofReal
      have hq := add_le_add_right
        (div_le_div_of_nonneg_right (W_le_one hp t x (v + jump v z ρ ω)) hW.le) (1 : ℝ)
      have hl : lossWeight p γ l t x v z ≤ ordinary γ σ l p t x v z := by
        rw [ordinary, ← lossWeight_eq]
        exact le_mul_of_one_le_right (lossWeight_nonneg _ _ _ _ _ _ _)
          (le_add_of_nonneg_right (Real.rpow_nonneg
            (div_nonneg (norm_nonneg _) (L_pos _ _).le) _))
      rw [← lossWeight_eq, mul_comm]
      exact mul_le_mul hq hl (lossWeight_nonneg _ _ _ _ _ _ _) hR
    · exact zero_le
  · rw [lintegral_mul_const' _ _ (measure_ne_top _ _)]
    exact ENNReal.mul_lt_top hi (measure_lt_top _ _)

/-- The geometric cost at cutoff is bounded by the line-integrable
weight itself. Finiteness justifies cancelling the conversion to ℝ. -/
theorem large_le_collisionWeight (hp : Parameters p γ s false) (A : AngularLaw s false)
    (ht : t ∈ Icc (0 : ℝ) 2) (ht' : k p γ s = 0 → t ≠ 1) (x v : Vel) :
    large A.μ 0 p γ (ell p γ s) t x v ≤ ENNReal.ofReal (collisionWeight p γ s A t x v) := by
  have h := large_finite_of_ordinary (δ := 0) (μ := A.μ) (by linarith [hp.p_gt] : 0 ≤ p)
    (ordinary_estimate hp ht ht' x v)
  rw [← ENNReal.ofReal_toReal h.ne]
  apply ENNReal.ofReal_le_ofReal
  exact le_add_of_nonneg_left (zero_le_one.trans (one_le_E _ _ _ _))

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

private theorem sigma_ge_noncutoff (hp : Parameters p γ s true) :
    s ≤ sigma p γ s true := by
  unfold sigma
  split
  · rename_i h
    linarith [h.2, hp.alpha_lt_one]
  · exact le_rfl

/-- Weighted bilinear estimate for every submeasure and every radial
coefficient obeying `eq:coeff`. It applies to scalar and vector profiles
with a common argument and no dependence on the dimension of the output. -/
theorem carlemanCost_bound [CompleteSpace B] (hp : Parameters p γ s N) (A : AngularLaw s N) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Measure ℝ}, μ ≤ A.μ →
      ∀ {a : ℝ → ℝ} {K : ℝ}, RadialControl a γ K →
      ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 2 → (k p γ s = 0 → t ≠ 1) →
      ∀ {x v : Vel} {i j : ℕ} {Cg Ch : ℝ} {G : Vel → ℝ} {h : Vel → B},
      VelocityBound p i t x Cg G → VelocityBound p j t x Ch (fun w => ‖h w‖) →
      Continuous h → (N = true → VelocityTaylor p j t x v Ch h) → i + j ≤ ell p γ s →
      carlemanCost a μ G h v ≤ ENNReal.ofReal
        (C * K * Cg * Ch * collisionWeight p γ s A t x v * bracket v ^ (i+j) * W p t x v) := by
  cases N with
  | false =>
    refine ⟨2, by norm_num, ?_⟩
    intro μ hμ a K ha t ht ht' x v i j Cg Ch G h hg hh hc _ hij
    have hρ := A.ae_mem.filter_mono (ae_mono hμ)
    have hs := bilinearScale_nonneg ha.nonneg hg.nonneg hh.nonneg (i+j) p t x v
    have hL := (large_mono hμ 0 p γ (ell p γ s) t x v).trans
      (large_le_collisionWeight hp A ht ht' x v)
    apply (carlemanCost_cutoff ha hρ hg hh hc hij v).trans
    refine (mul_le_mul_right hL _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hs]
    congr 1
    unfold bilinearScale
    ring
  | true =>
    obtain ⟨D, hD, he⟩ := large_noncutoff hp A (show (0 : ℝ) < 1 / 16 by norm_num)
    obtain ⟨C, hC, hc⟩ := carlemanCost_noncutoff (B := B) A
      (sigma_ge_noncutoff hp) hp.sigma_lt_one (by norm_num : (0 : ℝ) < 1 / 16) le_rfl
    let F := ordinaryCoeff p γ (sigma p γ s true) (eta p γ s) (ell p γ s)
    have hF : 0 ≤ F := ordinaryCoeff_nonneg _ _ _ _ _
    refine ⟨2 * (C * F + D), by positivity, ?_⟩
    intro μ hμ a K ha t ht ht' x v i j Cg Ch G h hg hh _ hT hij
    have hs := bilinearScale_nonneg ha.nonneg hg.nonneg hh.nonneg (i+j) p t x v
    have hE : 0 < E (eta p γ s) t x v := zero_lt_one.trans_le (one_le_E _ _ _ _)
    have hsum : 0 ≤ C * (F * E (eta p γ s) t x v) := by positivity
    apply (hc hμ ha hg (hT rfl) hij (ordinary_estimate hp ht ht' x v)).trans
    refine (mul_le_mul_right (add_le_add le_rfl (he t ht ht' x v)) _).trans_eq ?_
    rw [← ENNReal.ofReal_add hsum (mul_nonneg hD.le hE.le), ← ENNReal.ofReal_mul hs,
      collisionWeight_noncutoff]
    congr 1
    unfold bilinearScale F
    ring

end Boltzmann
