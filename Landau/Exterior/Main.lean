module

public import Landau.Exterior.Fields

/-!
# The moments before and at focusing

The conclusions of §4.2 supplement the asymptotics `eq:hydro`. They
refer to the same solution and physical trace, with no choice of a
subsequence. The unnormalised moment limits apply to both scalar and
vector tests bounded by 1 + |v|².
-/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory

namespace Landau

/-- Bounds through order two, locally uniform convergence off the origin,
and divergence of density and temperature at the origin. -/
structure ExteriorFields (f : Gas) (F : Phase → ℝ) : Prop where
  /-- Uniform absolute bound on a closed time slab. -/
  slab : ∀ T : ℝ, T < 1 → ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
    Integrable (fun v => (1 + ‖v‖ ^ 2) * |f t x v|) ∧
    (∫ v, (1 + ‖v‖ ^ 2) * |f t x v|) ≤ B
  /-- The trace has well-defined positive density and temperature away from zero. -/
  trace : ∀ x ≠ 0, FiniteVelocityMoments (fun v => F (x, v)) ∧
    0 < rho (fun v => F (x, v)) ∧ 0 < theta (fun v => F (x, v))
  /-- Moment convergence for every continuous test of at most quadratic growth. -/
  raw : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (W : Vel → E), Continuous W → (∀ v, ‖W v‖ ≤ 1 + ‖v‖ ^ 2) →
      TendstoLocallyUniformlyOn (fun t x => ∫ v, f t x v • W v)
        (fun x => ∫ v, F (x, v) • W v) (𝓝[<] 1) {x | x ≠ 0}
  /-- Local uniform convergence of the normalised fields. -/
  fields : TendstoLocallyUniformlyOn (fun t x => hydroFields (f t x))
    (fun x => hydroFields (fun v => F (x, v))) (𝓝[<] 1) {x | x ≠ 0}
  /-- Divergence of the density at the centre. -/
  density : Tendsto (fun t => rho (f t 0)) (𝓝[<] 1) atTop
  /-- Divergence of the temperature at the centre. -/
  temperature : Tendsto (fun t => theta (f t 0)) (𝓝[<] 1) atTop

/-- The moment conclusions for the controlled solution and its physical trace. -/
theorem Controlled.exterior {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}
    (hg : Controlled ε C g) : ExteriorFields (physical ε g) (focusTrace ε g) where
  slab := fun _ hT => ⟨_, fun _ ht x => hg.slab_moments hT ht x⟩
  trace := fun _ hx =>
    ⟨hg.exterior_moments hx, hg.exterior_rho_pos hx, hg.exterior_theta_pos hx⟩
  raw := by
    intro E _ _ _ W hW hW'
    exact hg.exterior_test_local hW hW'
  fields := hg.exterior_fields
  density := hg.rho_origin_atTop
  temperature := hg.theta_origin_atTop

end Landau
