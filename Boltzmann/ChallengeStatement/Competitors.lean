module

public import Boltzmann.ChallengeStatement.Main

/-!
# Competitors in the physical scattering variables

The proposition in §6 (`sec:consequences`) assumes the weighted bound
and the equation (1.1) away from time one. The absolute convergence
clause of the challenge follows from the bound on each velocity
slice. The singular kernel only requires this convergence at positive
angular truncations.

See `finiteCollision_of_envelope`, `collisionValue_iff_of_envelope` and
`eq_of_physical_characteristics`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Set Filter Topology
open scoped Real

variable {p γ s : ℝ} {N : Bool} {β : ℝ → ℝ}
    (hp : Parameters p γ s N) (hm : AEMeasurable β angleVolume)
    (hβ : ∀ᵐ θ ∂angleVolume, 0 ≤ β θ)
    (hn : N = true → BoltzmannChallenge.AngularNoncutoff β s)
    (hc : N = false → BoltzmannChallenge.AngularCutoff β)

include hp hm hβ hn hc

/-- Absolute convergence of the gain and loss follows from the envelope
and continuity. This argument needs no derivatives of the competitor. -/
theorem finiteCollision_of_envelope {t A : ℝ} {x : Vel} {g : Vel → ℝ}
    (hg : Continuous g) (hA : 0 ≤ A)
    (hW : ∀ w, |g w| ≤ A * BoltzmannChallenge.W p t x w) (v : Vel) :
    if N then ∀ h ∈ Ioc (0 : ℝ) (π / 2),
      BoltzmannChallenge.FiniteCollision γ ((BoltzmannChallenge.angular β).restrict (Ici h)) g v
    else BoltzmannChallenge.FiniteCollision γ (BoltzmannChallenge.angular β) g v := by
  obtain ⟨L, he, _, _⟩ := AngularLaw.exists_representative hp hm hβ hn hc
  have hprof : Uniqueness.Profile p t x A g := ⟨hA, hg, hW⟩
  rw [← angular_congr he]
  cases N with
  | true =>
    rw [ite_eq_left rfl]
    intro h hh
    apply (finiteScattering_angle γ hg v (ae_restrict_of_ae L.ae_theta_mem)).mpr
    change FiniteScattering _ (L.truncatedAngle h) _ _ _
    rw [L.truncatedAngle_eq hh]
    let : IsFiniteMeasure (L.μ.restrict (Icc (rho h) 1)) := by
      constructor
      rw [Measure.restrict_apply_univ]
      exact L.finite_outer_closed (rho_mem hh).1
    exact hprof.finite hprof hp v
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    apply (finiteScattering_angle γ hg v L.ae_theta_mem).mpr
    exact hprof.finite hprof hp v (μ := L.μ)

/-- On the stated class of profiles the collision predicate is equivalent
to the angular limit in (N) and to the full integral in (C). -/
theorem collisionValue_iff_of_envelope {t A : ℝ} {x : Vel} {g : Vel → ℝ}
    (hg : Continuous g) (hA : 0 ≤ A)
    (hW : ∀ w, |g w| ≤ A * BoltzmannChallenge.W p t x w) (v : Vel) (q : ℝ) :
    BoltzmannChallenge.CollisionValue γ N β g v q ↔
      if N then Tendsto (fun b => BoltzmannChallenge.Q γ
        ((BoltzmannChallenge.angular β).restrict (Ici b)) g v) (𝓝[>] 0) (𝓝 q)
      else BoltzmannChallenge.Q γ (BoltzmannChallenge.angular β) g v = q := by
  have hf := finiteCollision_of_envelope hp hm hβ hn hc hg hA hW v
  unfold BoltzmannChallenge.CollisionValue
  cases N with
  | true =>
    rw [ite_eq_left rfl] at hf
    rw [ite_eq_left rfl, ite_eq_left rfl, and_iff_right hf]
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at hf
    rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, and_iff_right hf]

/-- The uniqueness conclusion of §6 for the physical equation alone.
The bound may depend on the competitor. Neither absolute convergence
nor an identity with a transformed integral is an input. -/
theorem eq_of_physical_characteristics {d : Vel → Vel → ℝ} {f g : Gas} {T : ℝ}
    (hu : BoltzmannChallenge.UniqueSolution p γ N β d f)
    (hT : T ∈ Icc (0 : ℝ) 2) (hi : ∀ x v, g 0 x v = d x v)
    (h₀ : ∀ t ∈ Icc (0 : ℝ) T, ∀ x v, 0 ≤ g t x v)
    (hg : ContinuousOn (fun z : ℝ × Vel × Vel => g z.1 z.2.1 z.2.2) (Icc 0 T ×ˢ univ))
    (he : ∀ t ∈ Ioo (0 : ℝ) T, t ≠ 1 → ∀ x v, ∃ q : ℝ,
      HasDerivAt (fun u => g u (x + (u - t) • v) v) q t ∧
      if N then Tendsto (fun b => BoltzmannChallenge.Q γ
        ((BoltzmannChallenge.angular β).restrict (Ici b)) (g t x) v) (𝓝[>] 0) (𝓝 q)
      else BoltzmannChallenge.Q γ (BoltzmannChallenge.angular β) (g t x) v = q)
    (hv : N = true → ∀ t ∈ Ioo (0 : ℝ) T, t ≠ 1 → ∀ x, ContDiff ℝ 2 (g t x))
    (hb : ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x v,
      g t x v ≤ A * BoltzmannChallenge.W p t x v) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x v, g t x v = f t x v := by
  refine hu T hT g hi h₀ hg ?_ hv hb
  obtain ⟨A, hA, hW⟩ := hb
  intro t ht ht' x v
  obtain ⟨q, hd, hq⟩ := he t ht ht' x v
  have htc := Ioo_subset_Icc_self ht
  have hcont := Uniqueness.OnSlab.velocity hg htc x
  have hbound (w : Vel) : |g t x w| ≤ A * BoltzmannChallenge.W p t x w := by
    rw [abs_of_nonneg (h₀ t htc x w)]
    exact hW t htc x w
  exact ⟨q, (collisionValue_iff_of_envelope hp hm hβ hn hc hcont hA hbound v q).mpr hq, hd⟩

end Boltzmann
