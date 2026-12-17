module

public import Boltzmann.Data.Conclusions
public import Boltzmann.Data.Strong

/-!
# Integral estimates for the entire regularising family

The assertion `eq:mom` (5.1) holds at every index, before selecting the diagonal
subsequence for the limit. Here the index type can include all angular cutoffs,
amplitudes, and velocity radii. The spatial coefficient is uniform in these
parameters. For the velocity moment estimate of §6 it may depend on the radius. We
also record the three conservation laws of Theorem 1 (`theo:main` (i)) for each
regularisation.

The results are `UniformWords.moment_estimates` and `Regularized.conservative`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Set Filter Geometry Povzner

variable {p γ s η : ℝ} {N : Bool}

/-- The actual regularised dynamics conserve all collision invariants
used in Theorem 1, without requiring bounds on higher moments. -/
theorem Regularized.conservative {j : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {g : Vel → Vel → ℝ} {f : Gas}
    (h : Regularized p (radialApprox γ j) μ g 2 f) (hp : Parameters p γ s N)
    (hj : 0 < j) (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1) : Conservative f := by
  obtain ⟨B, hB, hb⟩ := h.weightedSlab.bound
  have hs := h.for_moments hp hj hμ hB hb
  have hc {ψ : Vel → ℝ} (hψ : Invariant ψ) : Conserves f ψ :=
    fun _ ht => ⟨integrable_moment_of_W hp.p_gt hB ht (hs.slice _ ht).measurable
      (hb _ ht) hψ.quadratic, hs.conserve hψ ht⟩
  exact ⟨hc invariant_mass, fun i => hc (invariant_momentum i), hc invariant_energy⟩

variable {α : Type*} {ε : α → ℝ} {F : α → Gas} {D : Gas} {J : α → ℕ}
  {g : α → Vel → Vel → ℝ}

/-- A family satisfying the first word estimate of `eq:uniform` (4.6)
propagates the real moments in `eq:mom` over the full index set.
The use of a constant sequence for each index lets us use the same
moment estimates for approximants and limits. -/
theorem UniformWords.moment_estimates (hu : UniformWords p η ε F D)
    (hp : Parameters p γ s N) (L : AngularLaw s N) (he : ∀ a, 0 < ε a)
    (he' : ∀ a, ε a ≤ 1) (hj : ∀ a, 0 < J a)
    (hr : ∀ a, Regularized p (radialApprox γ (J a)) (L.μn (J a)) (g a) 2 (F a)) (b : ℝ) :
    (∃ C : ℝ, 0 < C ∧ ∀ a, (∀ x v, g a x v ≤ datum p (ε a) x v) →
      ∀ t ∈ Icc (0 : ℝ) 2, IntegralBound (fun z : Vel × Vel =>
        H t z.1 z.2 ^ b * F a t z.1 z.2) (C * ε a) volume) ∧
    ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧ ∀ a, (∀ x v, g a x v ≤ truncated p (ε a) R 0 x v) →
      ∀ t ∈ Icc (0 : ℝ) 2, IntegralBound (fun z : Vel × Vel =>
        bracket z.2 ^ b * F a t z.1 z.2) (C * ε a) volume := by
  obtain ⟨A, hA, hb⟩ := hu.words []
  have hf (a : α) : Family p γ A (ε a) L.μ (fun _ => F a) (F a) := by
    refine ⟨he' a, he a, hA, L.integrable_sq, fun _ => ?_, fun _ _ _ _ => tendsto_const_nhds⟩
    have hn : 0 < (J a : ℝ) := by exact_mod_cast hj a
    refine ⟨J a, L.μn (J a), regularQ γ (L.μn (J a)) (J a) 0 (F a) (F a),
      inferInstance, L.μn_le _, (hr a).for_moments hp hn (L.ae_mem_n _) (mul_nonneg hA
        (he a).le) (fun t ht x v => ?_)⟩
    rw [mul_assoc]
    exact hb a t ht x v
  have hle (C : ℝ) (a : α) : C * ε a ≤ (|C| + 1) * ε a :=
    mul_le_mul_of_nonneg_right ((le_abs_self C).trans
      (le_add_of_nonneg_right zero_le_one)) (he a).le
  constructor
  · let C := propagated p γ A (spatialCoeff p (2 * ⌈b⌉₊ + 4) * weightMass p)
      L.μ .spatial ⌈b⌉₊
    refine ⟨|C| + 1, by positivity, fun a ha t ht => ?_⟩
    exact ((hf a).spatial_moment (fun _ x v => ((hr a).initial x v).trans_le (ha x v))
      b ht).trans (hle C a)
  · intro R hR
    let C := propagated p γ A (Povzner.velocityCoeff p R (2 * ⌈b⌉₊ + 4) * weightMass p)
      L.μ .velocity ⌈b⌉₊
    refine ⟨|C| + 1, by positivity, fun a ha t ht => ?_⟩
    exact ((hf a).velocity_moment hR (fun _ x v => ((hr a).initial x v).trans_le (ha x v))
      b ht).trans (hle C a)

end Boltzmann
