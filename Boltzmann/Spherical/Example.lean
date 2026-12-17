module

public import Boltzmann.Spherical.HardSpheres
public import Boltzmann.Spherical.Main

/-!
# The full hard sphere equation at the focus

For p = 6 the equation `eq:boltz` (1.1) is classical on the
entire slab. Its characteristic derivative is given by a single
absolutely convergent integral with kernel |v − w|/2. The third
time derivative nevertheless diverges at the logarithmic rate of
`eq:blow` (1.4).

See `full_sphere_focusing` and `classical_focusing`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.HardSpheres
open MeasureTheory Set Filter Spherical
open scoped Topology

/-- Theorem 1 and the two consequences in §6 for the full hard sphere kernel. -/
theorem full_sphere_focusing :
    Spherical.Focusing 6 1 0 false crossSection ∧
      Spherical.SchwartzApproximation 6 1 0 false crossSection :=
  Spherical.finite_time_focusing 6 1 0 false crossSection (by norm_num)
    (by norm_num) le_rfl le_rfl zero_lt_one measurable_crossSection
    crossSection_nonnegative (fun h => Bool.noConfusion h) (fun _ => ⟨rfl, angularCutoff⟩)

/-- The direct characteristic equation, with no angular coordinates or
exceptional times. The integral of the sum of the absolute values of
the two terms is finite. -/
def Classical (f : Gas) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v : Vel,
    Integrable (fun z : Vel × Direction => ‖v - z.1‖ / 2 *
      (|f t x (postW v z.1 z.2.val) * f t x (postV v z.1 z.2.val)| +
        |f t x z.1 * f t x v|)) events ∧
    HasDerivWithinAt (fun a => f a (x + (a - t) • v) v)
      (∫ z : Vel × Direction, ‖v - z.1‖ / 2 *
        (f t x (postW v z.1 z.2.val) * f t x (postV v z.1 z.2.val) -
          f t x z.1 * f t x v) ∂events) (Icc 0 2) t

/-- Recover the classical integral formula directly from the full-sphere
collision predicate on the slab. -/
theorem classical_of_solution {f : Gas} {g : Vel → Vel → ℝ}
    (hf : Spherical.Solution 1 false crossSection g f (Icc 0 2)) : Classical f := by
  obtain ⟨_, _, _, q, _, hq⟩ := hf
  intro t ht x v
  obtain ⟨hv, hd⟩ := hq t ht x v
  obtain ⟨hi, he⟩ := (value_iff _ _ _).mp hv
  exact ⟨hi, he.symm ▸ hd⟩

/-- The same solution obeys the full hard sphere equation through time one,
is unique in the class of Proposition 4 and exhibits third-order blow-up. -/
theorem classical_focusing :
    ∃ ε₀ δ c C : ℝ, 0 < ε₀ ∧ 0 < δ ∧ 0 < c ∧ 0 < C ∧
      ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∃ f : Gas,
        AnalyticData 6 ε ∧
        Spherical.Solution 1 false crossSection (datum 6 ε) f (Icc 0 2) ∧
        Spherical.UniqueSolution 6 1 false crossSection (datum 6 ε) f ∧
        Classical f ∧ BoltzmannChallenge.PhaseRegular 2 f ∧
        (∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ x v : Vel, ‖x‖ + ‖v‖ ≤ δ →
          c * ε ^ 2 * Real.log (1 / u) ≤ -iteratedDeriv 3 (fun t => f t x v) (1 - u) ∧
          -iteratedDeriv 3 (fun t => f t x v) (1 - u) ≤ C * ε ^ 2 * Real.log (1 / u)) := by
  obtain ⟨r, δ, c, C, A, hr, hδ, hc, hC, _, h⟩ := full_sphere_focusing.1
  refine ⟨r, δ, c, C, hr, hδ, hc, hC, fun ε hε => ?_⟩
  obtain ⟨hp, ha, f, hf, _, _, _, hj, _, _, hd, hu⟩ := h ε hε
  have hk : BoltzmannChallenge.k 6 1 0 = 2 := k_eq_two
  simp only [hk, show (1 : ℕ) ≤ 2 by decide, or_true, sep_true] at hf hj
  refine ⟨f, ⟨hp, ha⟩, hf, hu, classical_of_solution hf, hj, ?_⟩
  change Blowup (alpha 6 1 0) (nu false 0) (k 6 1 0) ε δ c C f at hd
  simpa only [Blowup, k_eq_two, rate_eq_log, timeD] using hd

end Boltzmann.HardSpheres
