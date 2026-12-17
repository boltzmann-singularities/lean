module

public import Boltzmann.Construction.Regular
public import Boltzmann.Limit.Kernel
public import Boltzmann.Uniqueness.Bilinear
public import Boltzmann.Uniqueness.Hessian

/-!
# Weighted bilinear estimate for transport words

In (4.4) `eq:bilin` the first two orders of transport words in the second
argument supply the velocity Taylor bound. The constants are independent of all
regularisations. For finite angular mass the proof drops the hypothesis on
positive orders of words.

Main declarations
* `bilinear_radial`
* `bilinear_bound`
* `regularQ_bilinear`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open MeasureTheory Set Geometry
open scoped ContDiff

variable {p γ s : ℝ} {N : Bool}

/-- The uniform bilinear inequality at fixed second-slot weight order,
including absolute convergence after angular compensation. -/
theorem bilinear_cost (hp : Parameters p γ s N) (A : AngularLaw s N) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Measure ℝ}, μ ≤ A.μ →
      ∀ {a : ℝ → ℝ} {K : ℝ}, RadialControl a γ K →
      ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 2 → (k p γ s = 0 → t ≠ 1) →
      ∀ {x v : Vel} {i : ℕ} {Cg Ch : ℝ} {g : Vel → ℝ} {h : Gas},
      0 ≤ Cg → 0 ≤ Ch → (∀ z, |g z| ≤ Cg * bracket z ^ i * W p t x z) →
      ContDiff ℝ ∞ (fun z : Vel × Vel => h t z.1 z.2) →
      (∀ I : List TransportField, I.length ≤ (if N then 2 else 0) → ∀ w : Vel,
        |word I h t x w| ≤ Ch * bracket w ^ j * W p t x w) →
      i + j ≤ ell p γ s →
      carlemanCost a μ (fun z => |g z|) (h t x) v ≤ ENNReal.ofReal
        (C * K * Cg * Ch * collisionWeight p γ s A t x v * bracket v ^ (i+j) * W p t x v) := by
  obtain ⟨C, hC, hc⟩ := carlemanCost_bound (B := ℝ) hp A
  obtain ⟨D, hD, hd⟩ := velocity_hessian_bound (show 0 ≤ p by linarith [hp.p_gt]) j
  refine ⟨C * (1+D), by positivity, ?_⟩
  intro μ hμ a K ha t ht ht' x v i Cg Ch g h hg hh hb hf hZ hij
  have h₀ : VelocityBound p i t x Cg (fun z => |g z|) := ⟨hg, fun _ => abs_nonneg _, hb⟩
  have h₁ : VelocityBound p j t x ((1+D)*Ch) (fun w => ‖h t x w‖) := by
    refine ⟨by positivity, fun _ => norm_nonneg _, fun w => ?_⟩
    have hW := W_pos p t x w
    have hV := bracket_pos w
    refine (hZ [] (Nat.zero_le _) w).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hh (by linarith : 1 ≤ 1+D)) (by positivity)) hW.le
  have hv : ContDiff ℝ 2 (h t x) := (hf.of_le (by simp)).comp
    (contDiff_const.prodMk contDiff_id)
  have h₂ : N = true → VelocityTaylor p j t x v ((1+D)*Ch) (h t x) := by
    intro hN
    simp only [hN, ↓reduceIte] at hZ
    refine ⟨h₁, hv, fun w hw => (hd ht hf x v hh hZ w hw).trans ?_⟩
    have hV := bracket_pos v
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) hh) (by positivity)) (W_pos _ _ _ _).le) (sq_nonneg _)
  exact (hc hμ ha ht ht' h₀ h₁ hv.continuous h₂ hij).trans_eq (congrArg ENNReal.ofReal (by ring))

/-- The scalar form of `eq:bilin`, for any controlled radial coefficient. -/
theorem bilinear_radial (hp : Parameters p γ s N) (A : AngularLaw s N) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Measure ℝ}, μ ≤ A.μ →
      ∀ {a : ℝ → ℝ} {K : ℝ}, RadialControl a γ K →
      ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 2 → (k p γ s = 0 → t ≠ 1) →
      ∀ {x v : Vel} {i : ℕ} {Cg Ch : ℝ} {g : Vel → ℝ} {h : Gas},
      0 ≤ Cg → 0 ≤ Ch → (∀ z, |g z| ≤ Cg * bracket z ^ i * W p t x z) →
      ContDiff ℝ ∞ (fun z : Vel × Vel => h t z.1 z.2) →
      (∀ I : List TransportField, I.length ≤ (if N then 2 else 0) → ∀ w : Vel,
        |word I h t x w| ≤ Ch * bracket w ^ j * W p t x w) →
      i + j ≤ ell p γ s →
      |carleman a μ g (h t x) v| ≤
        C * K * Cg * Ch * collisionWeight p γ s A t x v * bracket v ^ (i+j) * W p t x v := by
  obtain ⟨C,hC,h⟩ := bilinear_cost hp A j
  refine ⟨C,hC,?_⟩
  intro μ hμ a K ha t ht ht' x v i Cg Ch g f hg hf hb hc hZ hij
  have hK := ha.nonneg
  have hW := W_pos p t x v
  have hE := zero_lt_one.trans_le (one_le_collisionWeight p γ s A t x v)
  have hV := bracket_pos v
  exact abs_carleman_le (by positivity) (h hμ ha ht ht' hg hf hb hc hZ hij)

/-- The limiting power-kernel bound at arbitrary weight order. -/
theorem bilinear_bound (hp : Parameters p γ s N) (A : AngularLaw s N) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Measure ℝ}, μ ≤ A.μ →
      ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 2 → (k p γ s = 0 → t ≠ 1) →
      ∀ {x v : Vel} {i : ℕ} {Cg Ch : ℝ} {g : Vel → ℝ} {h : Gas},
      0 ≤ Cg → 0 ≤ Ch → (∀ z, |g z| ≤ Cg * bracket z ^ i * W p t x z) →
      ContDiff ℝ ∞ (fun z : Vel × Vel => h t z.1 z.2) →
      (∀ I : List TransportField, I.length ≤ (if N then 2 else 0) → ∀ w : Vel,
        |word I h t x w| ≤ Ch * bracket w ^ j * W p t x w) →
      i + j ≤ ell p γ s →
      |carleman (fun r => r ^ γ) μ g (h t x) v| ≤
        C * Cg * Ch * collisionWeight p γ s A t x v * bracket v ^ (i+j) * W p t x v := by
  obtain ⟨C,hC,h⟩ := bilinear_radial hp A j
  obtain ⟨K,hK,ha⟩ := power_control hp.γ_gt hp.γ_le
  exact ⟨C*K, mul_pos hC hK, fun {_} hμ => h hμ ha⟩

/-- Uniform estimate for each radial order. The expression is in the
unweighted phase order needed in the proof of `prop:uniform`. -/
theorem regularQ_bilinear (hp : Parameters p γ s N) (A : AngularLaw s N) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Measure ℝ}, μ ≤ A.μ → ∀ {n : ℝ}, 0 < n →
      ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 2 → (k p γ s = 0 → t ≠ 1) →
      ∀ {Cg Ch : ℝ} {g h : Gas}, 0 ≤ Cg → 0 ≤ Ch → SliceBound p t Cg g →
      ContDiff ℝ ∞ (fun z : Vel × Vel => h t z.1 z.2) →
      (∀ I : List TransportField, I.length ≤ (if N then 2 else 0) →
        SliceBound p t Ch (word I h)) → ∀ x v,
      |regularQ γ μ n j g h t x v| ≤
        C * Cg * Ch * collisionWeight p γ s A t x v * W p t x v := by
  obtain ⟨C,hC,h⟩ := bilinear_radial hp A 0
  obtain ⟨K,hK,ha⟩ := radialWord_control hp.γ_gt hp.γ_le j
  refine ⟨C*K, mul_pos hC hK, ?_⟩
  intro μ hμ n hn t ht ht' Cg Ch g f hg hf hb hc hZ x v
  have hg' (w : Vel) : |g t x w| ≤ Cg * bracket w ^ (0 : ℕ) * W p t x w := by
    simpa using hb x w
  have hf' (I : List TransportField) (hI : I.length ≤ (if N then 2 else 0)) (w : Vel) :
      |word I f t x w| ≤ Ch * bracket w ^ (0 : ℕ) * W p t x w := by
    simpa using hZ I hI x w
  simpa only [Nat.add_zero, pow_zero, mul_one, regularQ] using
    h hμ (ha n hn) ht ht' (v := v) hg hf hg' hc hf' (Nat.zero_le _)

end Boltzmann
