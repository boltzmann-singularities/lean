module

public import Boltzmann.Construction.Bilinear
public import Boltzmann.Construction.Masks

/-!
# Real velocity powers in the bilinear estimate

For (4.4) `eq:bilin`, allow the exponents of the two incoming
velocity brackets to be arbitrary nonnegative reals whose sum is at
most ℓ. Bounding their product before averaging gives the same
integral estimates as for the integer orders of differentiation.

Main declarations
* `paired_brackets_real`
* `PowerBound.large`
* `PowerBound.small`
* `PowerBound.cost`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set MeasureTheory Filter Geometry
open scoped ENNReal

variable {p γ t K Cg Ch i j : ℝ} {l : ℕ} {x v z q : Vel}

/-- The two velocity powers in (4.4) may have fractional orders. -/
theorem paired_brackets_real (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hij : i + j ≤ (l : ℝ)) (hq : ‖q‖ ≤ ‖z-v‖) :
    bracket z ^ i * bracket (v+q) ^ j ≤
      bracket v ^ (i+j) * (1 + ‖z-v‖ / bracket v) ^ l := by
  have hV := bracket_pos v
  have hU := bracket_pos z
  have hV' := bracket_pos (v+q)
  have h₁ : bracket z ≤ bracket v + ‖z-v‖ := by simpa using bracket_add v (z-v)
  have h₂ := (bracket_add v q).trans (add_le_add_right hq (bracket v))
  have he : bracket v + ‖z-v‖ = bracket v * (1 + ‖z-v‖ / bracket v) := by field_simp
  have hA : 1 ≤ 1 + ‖z-v‖ / bracket v := le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ (bracket v + ‖z-v‖) ^ i * (bracket v + ‖z-v‖) ^ j :=
      mul_le_mul (Real.rpow_le_rpow hU.le h₁ hi) (Real.rpow_le_rpow hV'.le h₂ hj)
        (by positivity) (by positivity)
    _ = bracket v ^ (i+j) * (1 + ‖z-v‖ / bracket v) ^ (i+j) := by
      rw [← Real.rpow_add (by positivity), he, Real.mul_rpow hV.le (by positivity)]
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA hij) (by positivity)

/-- Pointwise control with a real exponent on the velocity bracket. -/
structure PowerBound (p i t : ℝ) (x : Vel) (C : ℝ) (G : Vel → ℝ) : Prop where
  /-- The exponent is nonnegative. -/
  exponent : 0 ≤ i
  /-- The scale is nonnegative. -/
  nonneg : 0 ≤ C
  /-- The bounded function is nonnegative. -/
  positive : ∀ z, 0 ≤ G z
  /-- Its envelope incorporates the velocity bracket. -/
  le : ∀ z, G z ≤ C * bracket z ^ i * W p t x z

namespace PowerBound

variable {G H h : Vel → ℝ} {μ : Measure ℝ} {a : ℝ → ℝ}

private theorem pair (hg : PowerBound p i t x Cg G) (hCh : 0 ≤ Ch)
    (hj : 0 ≤ j) (hij : i + j ≤ (l : ℝ)) (hq : ‖q‖ ≤ ‖z-v‖) (hK : 0 ≤ K) (γ : ℝ) :
    G z * (2 * K * ‖z-v‖ ^ γ * (Ch * bracket (v+q) ^ j * W p t x (v+q))) ≤
      (2 * K * Cg * Ch * bracket v ^ (i+j) * W p t x v) *
        (lossWeight p γ l t x v z * (W p t x (v+q) / W p t x v)) := by
  have hW := W_pos p t x v
  have hW' := W_pos p t x (v+q)
  have hWz := W_pos p t x z
  have hCg := hg.nonneg
  have hV' := bracket_pos (v+q)
  have hb := paired_brackets_real hg.exponent hj hij hq
  have hu : 0 ≤ 2 * K * Cg * Ch * ‖z-v‖ ^ γ * W p t x z * W p t x (v+q) := by positivity
  refine (mul_le_mul_of_nonneg_right (hg.le z) (by positivity :
    0 ≤ 2 * K * ‖z-v‖ ^ γ * (Ch * bracket (v+q) ^ j * W p t x (v+q)))).trans ?_
  rw [lossWeight_eq]
  convert mul_le_mul_of_nonneg_left hb hu using 1
  · ring
  · field_simp

/-- Control the large-jump term uniformly in the fractional orders. -/
theorem large (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1)
    (hg : PowerBound p i t x Cg G) (hh : PowerBound p j t x Ch H)
    (hij : i + j ≤ (l : ℝ)) (hK : 0 ≤ K) (δ γ : ℝ) (v : Vel) :
    absoluteLarge μ δ K γ G H x v ≤
      ENNReal.ofReal (2 * K * Cg * Ch * bracket v ^ (i+j) * W p t x v) *
        Geometry.large μ δ p γ l t x v := by
  have hW := W_pos p t x v
  have hV := bracket_pos v
  have hCg := hg.nonneg
  have hCh := hh.nonneg
  rw [Geometry.large, ← jumpIntegral_const_mul]
  apply lintegral_mono
  intro z
  apply lintegral_mono_ae
  filter_upwards [hμ] with ρ hρ
  apply lintegral_mono_ae
  filter_upwards [ae_jump v z hρ.1.le] with ω hω
  split_ifs
  · rw [← ENNReal.ofReal_mul (by positivity), ← lossWeight_eq]
    apply ENNReal.ofReal_le_ofReal
    have hle (q : Vel) (hq : ‖q‖ ≤ ‖z-v‖) := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hh.le (v+q))
        (show 0 ≤ 2 * K * ‖z-v‖ ^ γ by positivity)) (hg.positive z)).trans
      (hg.pair hCh hh.exponent hij hq hK γ)
    have h₀ := hle 0 (by simp)
    rw [add_zero, div_self hW.ne', mul_one] at h₀
    rw [absolutePair, mul_add, mul_add, mul_add, mul_one, mul_add]
    exact add_le_add h₀ (hle _ (hω.1.trans_le (mul_le_of_le_one_right (norm_nonneg _) hρ.2)))
  · exact zero_le

/-- Integrate the quadratic Taylor bound with the same real exponents. -/
theorem small {s : ℝ} (hp : Parameters p γ s true) (A : AngularLaw s true) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Measure ℝ}, μ ≤ A.μ →
      ∀ {a : ℝ → ℝ} {K : ℝ}, RadialControl a γ K →
      ∀ {t : ℝ} {x v : Vel} {i j Cg Ch : ℝ} {G h : Vel → ℝ},
      PowerBound p i t x Cg G → PowerBound p j t x Ch (fun w => ‖h w‖) →
      ContDiff ℝ 2 h → (∀ w : Vel, ‖w-v‖ ≤ L x v / 16 →
        ‖iteratedFDeriv ℝ 2 h w‖ ≤ Ch * bracket v ^ j * W p t x v / L x v ^ 2) →
      i + j ≤ (ell p γ s : ℝ) → ∀ z,
      (∫⁻ ρ in smallAngles (1/16) x v z,
        ENNReal.ofReal (G z * ‖angularDifference a h v z ρ‖) ∂μ) ≤
      ENNReal.ofReal ((2 * K * Cg * Ch * bracket v ^ (i+j) * W p t x v) * C *
        ordinary γ (sigma p γ s true) (ell p γ s) p t x v z) := by
  obtain ⟨C,hC,h⟩ := smallAngles_moments A (s_le_sigma hp) hp.sigma_lt_one
    (show (0 : ℝ) < 1/16 by norm_num)
  refine ⟨C,hC,?_⟩
  intro μ hμ a K ha t x v i j Cg Ch G f hg hh hf h₂ hij z
  have hW := W_pos p t x v
  have hV := bracket_pos v
  have hK := ha.nonneg
  have hCg := hg.nonneg
  have hCh := hh.nonneg
  have hw := lossWeight_nonneg p γ (ell p γ s) t x v z
  have hs : 0 ≤ 2 * K * Cg * Ch * bracket v ^ (i+j) * W p t x v := by positivity
  have hb := (h hμ x v z).const_mul (mul_nonneg hs hw)
  apply lintegral_ofReal_le_bound (hb.trans ?_) (fun _ => by positivity)
  · have hρ := A.ae_mem.filter_mono
      (ae_mono ((Measure.restrict_le_self (μ := μ) (s := smallAngles (1/16) x v z)).trans hμ))
    filter_upwards [hρ, ae_restrict_mem (measurableSet_smallAngles _ _ _ _)] with ρ hρ hq
    have ht := angularDifference_small (L_pos x v) ha hρ hf (hh.le v)
      (fun w hw => h₂ w (hw.trans (hq.2.trans_eq (by ring))))
    refine (mul_le_mul_of_nonneg_left ht (hg.positive z)).trans ?_
    rw [← mul_assoc (G z)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h₀ := hg.pair hCh hh.exponent hij (show ‖(0 : Vel)‖ ≤ ‖z-v‖ by simp) hK γ
    simpa only [add_zero, div_self hW.ne', mul_one] using h₀
  · rw [ordinary, lossWeight_eq]
    exact le_of_eq (by ring)

/-- Absolute compensated angular integral for both regimes. At cutoff only
continuity of the second velocity profile is used. -/
theorem cost {s : ℝ} {N : Bool} (hp : Parameters p γ s N) (A : AngularLaw s N) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Measure ℝ}, μ ≤ A.μ →
    ∀ {a : ℝ → ℝ} {K : ℝ}, RadialControl a γ K →
    ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 2 → (k p γ s = 0 → t ≠ 1) →
    ∀ {x v : Vel} {i j Cg Ch : ℝ} {G h : Vel → ℝ},
    PowerBound p i t x Cg G → PowerBound p j t x Ch (fun w => ‖h w‖) →
    Continuous h → (N = true → ContDiff ℝ 2 h ∧ ∀ w : Vel, ‖w-v‖ ≤ L x v / 16 →
      ‖iteratedFDeriv ℝ 2 h w‖ ≤ Ch * bracket v ^ j * W p t x v / L x v ^ 2) →
    i + j ≤ (ell p γ s : ℝ) →
    carlemanCost a μ G h v ≤ ENNReal.ofReal
      (C * K * Cg * Ch * collisionWeight p γ s A t x v * bracket v ^ (i+j) * W p t x v) := by
  cases N with
  | false =>
    refine ⟨2, by norm_num, ?_⟩
    intro μ hμ a K ha t ht ht' x v i j Cg Ch G f hg hh hf _ hij
    have hρ := A.ae_mem.filter_mono (ae_mono hμ)
    have hm : carlemanCost a μ G f v ≤ absoluteLarge μ 0 K γ G (fun w => ‖f w‖) x v := by
      rw [absoluteLarge_zero hρ]
      apply lintegral_mono
      intro z
      apply lintegral_mono_ae
      filter_upwards [hρ] with ρ hρ
      exact angularDifference_cost ha hρ hf (hg.positive z) v
    have hK := ha.nonneg
    have hCg := hg.nonneg
    have hCh := hh.nonneg
    have hV := bracket_pos v
    have hW := W_pos p t x v
    have he := (large_mono hμ 0 p γ (ell p γ s) t x v).trans
      (large_le_collisionWeight hp A ht ht' x v)
    refine (hm.trans (hg.large hρ hh hij hK 0 γ v)).trans ((mul_le_mul_right he _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact congrArg ENNReal.ofReal (by ring)
  | true =>
    obtain ⟨D,hD,hd⟩ := large_noncutoff hp A (show (0 : ℝ) < 1/16 by norm_num)
    obtain ⟨C,hC,hc⟩ := small hp A
    let F := ordinaryCoeff p γ (sigma p γ s true) (eta p γ s) (ell p γ s)
    have hF : 0 ≤ F := ordinaryCoeff_nonneg _ _ _ _ _
    refine ⟨2 * (C * F + D), by positivity, ?_⟩
    intro μ hμ a K ha t ht ht' x v i j Cg Ch G f hg hh hf hT hij
    have hρ := A.ae_mem.filter_mono (ae_mono hμ)
    have hK := ha.nonneg
    have hCg := hg.nonneg
    have hCh := hh.nonneg
    have hV := bracket_pos v
    have hW := W_pos p t x v
    have hE := zero_lt_one.trans_le (one_le_E (eta p γ s) t x v)
    let S := 2 * K * Cg * Ch * bracket v ^ (i+j) * W p t x v
    have hS : 0 ≤ S := by unfold S; positivity
    have hm : Measurable (fun z => ENNReal.ofReal (S * C *
        ordinary γ (sigma p γ s true) (ell p γ s) p t x v z)) :=
      (measurable_const.mul (measurable_ordinary _ _ _ _ _ _ _)).ennreal_ofReal
    obtain ⟨h₁,h₂⟩ := hT rfl
    refine (carlemanCost_split ha hρ hf hg.positive (1/16) x v hm
      (hc hμ ha hg hh h₁ h₂ hij)).trans ?_
    have hu := (ordinary_estimate hp ht ht' x v).const_mul (mul_nonneg hS hC.le)
    have hi := lintegral_ofReal_le_bound hu
      (fun z => mul_nonneg (mul_nonneg hS hC.le) (ordinary_nonneg _ _ _ _ _ _ _ z))
      (Eventually.of_forall fun _ => le_rfl)
    have hj := (hg.large hρ hh hij hK (1/16) γ v).trans
      (mul_le_mul_right ((large_mono hμ _ _ _ _ _ _ _).trans (hd t ht ht' x v)) _)
    refine (add_le_add hi hj).trans_eq ?_
    rw [← ENNReal.ofReal_mul hS, ← ENNReal.ofReal_add (by
        change 0 ≤ S * C * (F * E (eta p γ s) t x v)
        positivity) (by positivity), collisionWeight_noncutoff]
    exact congrArg ENNReal.ofReal (by unfold S F; ring)

end PowerBound
end Boltzmann
