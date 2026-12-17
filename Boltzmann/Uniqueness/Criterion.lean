module

public import Boltzmann.Uniqueness.Exclusion

/-!
# The uniqueness criterion

Section 6 reduces the initial-value uniqueness problem to the order-zero
bilinear estimate and the geometric integral along characteristics. This
module exhibits a common amplitude threshold for a whole family of
solutions satisfying the first estimate of `eq:uniform`.

Equation (4.6) (`eq:uniform`). See `Uniqueness.unique_of_estimates` and
`Uniqueness.unique_family`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Uniqueness
open Geometry Set

variable {p ξ γ s ε A B C : ℝ} {N : Bool} {L : AngularLaw s N} {f : Gas} {d : Vel → Vel → ℝ}

/-- Two explicit smallness conditions suffice for a solution with the
indicated first two word bounds. Neither depends on a competing solution. -/
theorem unique_of_estimates (hp : Parameters (p - ξ) γ s N) (hξ : 0 < ξ)
    (hC : 0 < C) (hbil : Bilinear (p - ξ) γ s L C)
    (hline : LineBound (collisionWeight (p - ξ) γ s L) B) (hA : 0 ≤ A)
    (hε : 0 < ε) (hf : Solves γ L.μ d f)
    (hreg : ∀ u ∈ Icc (0 : ℝ) 2, ∀ y w, RegularProfile N p u y w (A * ε) (f u y))
    (h₁ : comparisonConstant (p - ξ) A C * ε * B < 1)
    (h₂ : comparisonStrength (comparisonConstant (p - ξ) A C) (eta (p - ξ) γ s) * ε ≤ 1) :
    UniqueSolution p γ L.μ N d f := by
  intro T hT g hg
  have hb (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 2) (y w : Vel) :
      |f u y w| ≤ A * ε * W p u y w := (hreg u hu y w).bound w
  have hreg' (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 2) (y w : Vel) :=
    (hreg u hu y w).weaken hξ.le
  cases N with
  | false =>
    apply eq_of_no_contact hf hg (mul_nonneg hA hε.le) hb hT hξ hp.eta_lt_one hε
      (le_refl 0) (by simp)
    exact fun _ _ _ _ _ hc => exclude_cutoff hp hC hbil hline hA hε hT.2 hf hg hreg' h₁ hc
  | true =>
    have hk := comparisonStrength_pos (comparisonConstant_pos (p - ξ) hA hC).le hp.eta_lt_one
    apply eq_of_no_contact hf hg (mul_nonneg hA hε.le) hb hT hξ hp.eta_lt_one hε hk.le h₂
    exact fun _ _ _ _ _ hc => exclude_noncutoff hp hC hbil hA hε hT.2 hf hg hreg' h₂ hc

/-- The same threshold works for all initial data and all competitors in
the class in §6, including families with a further truncation parameter. -/
theorem unique_family {α : Type*} {F : α → Gas} {ε : α → ℝ} {d : α → Vel → Vel → ℝ}
    (hp : Parameters p γ s N) (hξ : 0 < ξ) (hξp : ξ < p - 5)
    (hC : 0 < C) (hbil : Bilinear (p - ξ) γ s L C)
    (hB : 0 < B) (hline : LineBound (collisionWeight (p - ξ) γ s L) B)
    (hε : ∀ a, 0 < ε a) (hwords : WordEstimates p ε F)
    (hf : ∀ a, Solves γ L.μ (d a) (F a)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ a, ε a ≤ ε₀ → UniqueSolution p γ L.μ N (d a) (F a) := by
  obtain ⟨A, hA, hreg⟩ := profiles_of_words N (by linarith [hp.p_gt]) hwords (fun a => (hε a).le)
  let R := comparisonConstant (p - ξ) A C
  let K := comparisonStrength R (eta (p - ξ) γ s)
  have hq := hp.weaken hξp
  have hR : 0 < R := comparisonConstant_pos _ hA hC
  have hK : 0 < K := comparisonStrength_pos hR.le hq.eta_lt_one
  refine ⟨min (1 / (2 * R * B)) (1 / K), by positivity, fun a ha => ?_⟩
  apply unique_of_estimates hq hξ hC hbil hline hA (hε a) (hf a) (hreg a)
  · have h := (le_div_iff₀ (by positivity : 0 < 2 * R * B)).mp (ha.trans (min_le_left _ _))
    change R * ε a * B < 1
    linarith only [h]
  · exact (le_div_iff₀' hK).mp (ha.trans (min_le_right _ _))

end Boltzmann.Uniqueness
