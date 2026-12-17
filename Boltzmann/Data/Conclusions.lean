module

public import Boltzmann.Data.Consequences
public import Boltzmann.Data.Datum
public import Boltzmann.Main

/-!
# Integral clauses of the main theorem

Here the bounds from §5 are put in the form of Theorem 1 (`theo:main` (i)) for one
member of the common approximating family. The conserved moments are absolutely
integrable at each time including time one.

The main declarations are `analyticData`, `UniformPhaseLimit.conservative`,
`UniformPhaseLimit.integrals` and `UniformPhaseLimit.densities`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Set

/-- The initial datum of Theorem 1 is positive and real analytic. -/
theorem analyticData (p : ℝ) {ε : ℝ} (hε : 0 < ε) : AnalyticData p ε :=
  ⟨datum_pos p hε, datum_analytic p ε⟩

namespace UniformPhaseLimit

variable {α : Type*} {ε : α → ℝ} {F : α → ℕ → Gas} {G f : α → Gas} {φ : α → ℕ → ℕ}
  {p γ s η : ℝ} {N : Bool} {D : Gas} (h : UniformPhaseLimit p ε F G φ f)

include h

/-- Absolute integrability of any velocity observable dominated by 1 + |v|². -/
theorem integrable_moments (hp : 5 < p) {a : α} (he : 0 ≤ ε a)
    {ψ : Vel → ℝ} (hψ : QuadraticObservable ψ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    Integrable (fun z : Vel × Vel => ψ z.2 * f a t z.1 z.2) := by
  obtain ⟨C, hC, hb⟩ := h.words []
  refine integrable_moment_of_W hp (mul_nonneg hC he) ht
    (h.phase_smooth a t ht).continuous.measurable (fun x v => ?_) hψ
  rw [mul_assoc]
  exact hb a t ht x v

/-- The spatial second moment and the absolute entropy stay bounded. -/
theorem integrals (hp : 5 < p) {a : α} (he : 0 ≤ ε a) : IntegralEstimates (f a) := by
  obtain ⟨C, _, hb⟩ := h.integral_bounds hp
  exact ⟨_, _, hb a he⟩

/-- The local mass and kinetic energy densities stay bounded. -/
theorem densities (hp : 5 < p) {a : α} (he : 0 ≤ ε a) : DensityEstimates (f a) := by
  obtain ⟨C, _, hb⟩ := h.density_bounds hp
  exact ⟨_, _, hb a he⟩

/-- All the conservation laws of Theorem 1, with absolute convergence. -/
theorem conservative (hp : Parameters p γ s N) (L : AngularLaw s N)
    (he : ∀ a, 0 < ε a) (he' : ∀ a, ε a ≤ 1)
    {J : ℕ → ℕ} (hJ : ∀ i, 0 < J i)
    (hu : UniformWords p η (fun a : α × ℕ => ε a.1) (fun a => F a.1 a.2) D)
    (hr : ∀ a i, Regularized p (radialApprox γ (J i)) (L.μn (J i)) (G a 0) 2 (F a i))
    (a : α) : Conservative (f a) := by
  have hc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) := h.conservation hp L he he' hJ hu hr a ht
  exact ⟨fun _ ht => ⟨h.integrable_moments hp.p_gt (he a).le mass_observable ht, (hc ht).1⟩,
    fun i _ ht => ⟨h.integrable_moments hp.p_gt (he a).le (momentum_observable i) ht,
      (hc ht).2.1 i⟩,
    fun _ ht => ⟨h.integrable_moments hp.p_gt (he a).le energy_observable ht, (hc ht).2.2⟩⟩

end UniformPhaseLimit
end Boltzmann
