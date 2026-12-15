module

public import BoltzmannBlowup.Fluid.GaussianPulse.Construction.Plane
public import BoltzmannBlowup.Fluid.Global.SmallEntropy

/-!
# Small entropy on the same sequence

For the assertion in the abstract and Theorem 1(i) (`th:main`), retain
the actual global solutions of Remark 4. Their initial entropies are
strictly positive on both singular branches. The smallness estimate also
bounds the entropy production for every later time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

variable {T : ℝ} {u w : Field} {e : ℕ → ℝ} {σ : ℕ → ℕ} {ψ : Vel → ℝ} {P : Packets}
    {R : ℕ → ℝ → Gas} {F G : Bool → ℕ → Gas} {L : ℕ → Gas}

/-- Both singular families begin with strictly positive entropy. -/
theorem ExactConstruction.entropy_pos (h : ExactConstruction e T u w σ ψ P R F G L)
    (b : Bool) (n : ℕ) : 0 < entropy (G b n 0) := by
  rw [(h.singular b).initial h.time_pos]
  have hr := h.realized b n
  exact hr.heavy.entropy_pos hr.initial (hr.trace.entropy_integrable 0 ⟨le_rfl,h.time_pos.le⟩)

/-- The common sequence gives arbitrarily small entropy and controls the
total production, uniformly over all future times and all three gases. -/
theorem ExactConstruction.small_entropy (h : ExactConstruction e T u w σ ψ P R F G L)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, e n ∈ Ioo (0:ℝ) δ ∧ (∀ b, 0 < entropy (G b n 0)) ∧
      ∀ H : Gas, H = L n ∨ (∃ b, H = G b n) → ∀ t ≥ (0:ℝ), 0 ≤ entropy (H t) ∧
        entropy (H t) + (e n ^ 2)⁻¹ * (∫ s in Icc 0 t, Moments.dissipation (H s)) < δ := by
  filter_upwards [h.diagonal.limit.eventually_lt_const hδ,
    h.regular.uniform_entropy h.time_pos hδ,
    eventually_all.mpr fun b => (h.singular b).uniform_entropy h.time_pos hδ] with n hn hl hg
  refine ⟨⟨h.diagonal.positive n,hn⟩,fun b => h.entropy_pos b n,?_⟩
  rintro H (rfl|⟨b,rfl⟩)
  · exact hl
  · exact hg b

end BoltzmannBlowup.Fluid.GaussianPulse
