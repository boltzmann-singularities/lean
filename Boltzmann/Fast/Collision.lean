module

public import Boltzmann.Fast.Errors
public import Boltzmann.Angular.Sign

/-!
# Growth of the differentiated Boltzmann collision integral

This gives the collision part of Theorem 1 (`theo:main`) (iii), equation (1.4)
`eq:blow`, before the transport term is subtracted. Applying §2
(2.2)–(2.4) to the solution bounds (1.3) `eq:approx`, we obtain
`collision_blowup` for the datum (1.2) and
`collision_blowup_truncated` for the approximations of §6.
The common theorem `collision_blowup_reference` has a time neighbourhood
independent of ε, since the collision term itself has no linear error.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast
open MeasureTheory Set Filter Topology

variable {p γ s : ℝ} {N : Bool}

/-- The range of velocities and positions in which both signs are valid,
and the upper constants, can be chosen independently of the time, amplitude
and choice of comparison profile. -/
theorem exists_principal (hp : Parameters p γ s N) (L : AngularLaw s N) (C : ℕ → ℝ) :
    ∃ ε₀ δ D c R : ℝ, 0 < ε₀ ∧ 0 < δ ∧ 0 < D ∧ 0 < c ∧ 4 ≤ R ∧
      ∀ {u ε : ℝ} {f g : Gas}, u ∈ Ioo (0 : ℝ) 1 → 2 ≤ 1 / u → 0 < ε → ε ≤ ε₀ →
        PhaseRegular (k p γ s) f → Approximation p ε (k p γ s) C f g → Reference p ε u g →
        ∀ x v : Vel, ‖x‖ + ‖v‖ ≤ δ → Principal p γ s N L.μ D ε c R u f g x v := by
  obtain ⟨D, hD, hD', hB⟩ := exists_bounds hp L C
  obtain ⟨ε₀, δ₀, R₀, c, hε₀, hδ₀, hδ, _, hc, hJ⟩ := Angular.slow_sign L hp (k p γ s) C
  let R := max 4 (max (tilt p ^ 2) (R₀ + 1))
  have hR : 4 ≤ R := le_max_left _ _
  have hR' : tilt p ^ 2 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR₀ : R₀ + 1 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨ε₀, min δ₀ (1 / tilt p), D, c, R, hε₀,
    lt_min hδ₀ (one_div_pos.mpr (tilt_pos p)), hD, hc, hR, ?_⟩
  intro u ε f g hu hu' hε hε' hf ha hg x v hxv
  have hsmall := (le_min_iff.mp hxv).1
  have hx : ‖x‖ ≤ 1 := by linarith [norm_nonneg v]
  have hv : ‖v‖ ≤ 1 := by linarith [norm_nonneg x]
  have hx' : ‖x‖ ≤ 1 / tilt p := by linarith [(le_min_iff.mp hxv).2, norm_nonneg v]
  have ht := inside_before hu
  refine ⟨hB hε hf ha hx hv, hc, hR, hR', hx', hu, hg,
    hg.error_bound hf ha hε hD' le_rfl (inside_slab ht) x, ?_⟩
  intro z hz
  have hr : R₀ ≤ ‖z - v‖ := by linarith [norm_sub_norm_le z v]
  exact hJ hf ha (hg.imp_right (fun h => ⟨1 / u, hu', h⟩)) hε hε'
    (Ioo_subset_Icc_self ht) x v hsmall hr (z - v)

/-- Uniform comparison from §2 using either of the prescribed reference
profiles. A single threshold and both constants work for the two families. -/
theorem collision_blowup_reference (hp : Parameters p γ s N) (L : AngularLaw s N) (C : ℕ → ℝ) :
    ∃ ε₀ δ c D : ℝ, 0 < ε₀ ∧ 0 < δ ∧ 0 < c ∧ 0 < D ∧
      ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ → ∀ {f g : Gas},
        PhaseRegular (k p γ s) f → Approximation p ε (k p γ s) C f g →
        Reference p ε u g → ∀ x v : Vel, ‖x‖ + ‖v‖ ≤ δ →
        c * ε ^ 2 * rate (alpha p γ s) (nu N s) u ≤
          -iteratedDeriv (k p γ s) (fun t => collision γ L.μ (f t x) (f t x) v) (1 - u) ∧
        -iteratedDeriv (k p γ s) (fun t => collision γ L.μ (f t x) (f t x) v) (1 - u) ≤
          D * ε ^ 2 * rate (alpha p γ s) (nu N s) u := by
  obtain ⟨ε₁, δ, U, a, R, h₁, hδ, hU, ha, hR, hP⟩ := exists_principal hp L C
  obtain ⟨ε₂, c, D, h₂, hc, hD, h⟩ := Principal.comparison hp hU ha hR
  refine ⟨min ε₁ ε₂, δ, c, D, lt_min h₁ h₂, hδ, hc, hD, ?_⟩
  filter_upwards [h, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    tendsto_one_div_nhdsGT_zero.eventually (eventually_ge_atTop 2)] with u hQ hu hu'
  intro ε hε hε' f g hf happ hg x v hxv
  obtain ⟨hε₁, hε₂⟩ := le_min_iff.mp hε'
  exact hQ hε₂ (hP hu hu' hε hε₁ hf happ hg x v hxv)

/-- Signed growth of the k-th time derivative of the collision operator
under (1.3) `eq:approx`, uniformly in a fixed phase neighbourhood. -/
theorem collision_blowup (hp : Parameters p γ s N) (L : AngularLaw s N) (C : ℕ → ℝ) :
    ∃ ε₀ δ c D : ℝ, 0 < ε₀ ∧ 0 < δ ∧ 0 < c ∧ 0 < D ∧
      ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ → ∀ {f : Gas},
        PhaseRegular (k p γ s) f → Approximation p ε (k p γ s) C f (free p ε) →
        ∀ x v : Vel, ‖x‖ + ‖v‖ ≤ δ →
        c * ε ^ 2 * rate (alpha p γ s) (nu N s) u ≤
          -iteratedDeriv (k p γ s) (fun t => collision γ L.μ (f t x) (f t x) v) (1 - u) ∧
        -iteratedDeriv (k p γ s) (fun t => collision γ L.μ (f t x) (f t x) v) (1 - u) ≤
          D * ε ^ 2 * rate (alpha p γ s) (nu N s) u := by
  obtain ⟨ε₀, δ, c, D, hε₀, hδ, hc, hD, h⟩ := collision_blowup_reference hp L C
  refine ⟨ε₀, δ, c, D, hε₀, hδ, hc, hD, ?_⟩
  filter_upwards [h] with u hu
  intro ε hε hε' f hf ha
  exact hu hε hε' hf ha (Or.inl rfl)

/-- The same growth for the truncated profiles of §6, evaluated at the
time when the truncation radius is the reciprocal remaining time. -/
theorem collision_blowup_truncated (hp : Parameters p γ s N) (L : AngularLaw s N)
    (C : ℕ → ℝ) :
    ∃ ε₀ δ c D : ℝ, 0 < ε₀ ∧ 0 < δ ∧ 0 < c ∧ 0 < D ∧
      ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ → ∀ {f : Gas},
        PhaseRegular (k p γ s) f → Approximation p ε (k p γ s) C f (truncated p ε (1 / u)) →
        ∀ x v : Vel, ‖x‖ + ‖v‖ ≤ δ →
        c * ε ^ 2 * rate (alpha p γ s) (nu N s) u ≤
          -iteratedDeriv (k p γ s) (fun t => collision γ L.μ (f t x) (f t x) v) (1 - u) ∧
        -iteratedDeriv (k p γ s) (fun t => collision γ L.μ (f t x) (f t x) v) (1 - u) ≤
          D * ε ^ 2 * rate (alpha p γ s) (nu N s) u := by
  obtain ⟨ε₀, δ, c, D, hε₀, hδ, hc, hD, h⟩ := collision_blowup_reference hp L C
  refine ⟨ε₀, δ, c, D, hε₀, hδ, hc, hD, ?_⟩
  filter_upwards [h] with u hu
  intro ε hε hε' f hf ha
  exact hu hε hε' hf ha (Or.inr rfl)

end Boltzmann.Fast
