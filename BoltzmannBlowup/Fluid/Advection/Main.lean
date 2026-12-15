module

public import BoltzmannBlowup.Fluid.Advection.Fixed

/-!
# Existence for the transported temperature profile

In §2 (`sec:regular`, `eq:approx`), `heat_exists` constructs the scalar
profile transported by the given viscosity-two fluid velocity and
diffusing with coefficient three. The series converges on the entire
closed interval. Its sum satisfies the classical equation at every
point, with one-sided time derivatives at the endpoints.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Thermal

open BoltzmannBlowup.Fluid.Regular
open Advection

variable {S : ℝ} {U : Field} {p : ℝ → Vel → ℝ} {ψ : Vel → ℝ}

/-- Existence of the transported temperature profile for any smooth
compactly supported nonnegative nonzero datum. The solution has the
spatial and time regularity required in the fluid approximation. -/
theorem heat_exists (hS : 0 < S) (hu : HydroSolution S U p) (hp : Seed ψ) :
    ∃ θ, Heat S U θ ∧ θ 0 = ψ := by
  let v := total (term U ψ)
  let f := source U v
  have hv : Bounded S v := (term_series hS hu hp).bounded
  have hf : HydroRegular S f := source_regular hu hv
  refine ⟨driven ψ f,⟨driven_component hS hp hf,fun t ht x => ?_⟩,driven_zero _ _⟩
  have he : v t = driven ψ f t := fixed hS hu hp ht
  have hs : f t x = -(∑ i, U t x i * xDeriv [i] (driven ψ f t) x) := by
    rw [← he]
    exact source_value hu hv ht x
  rw [driven_equation hS hp hf ht]
  change 3 * (∑ i : Fin 3, Pressure.D i (Pressure.D i (driven ψ f t))) x + f t x + _ = _
  rw [hs,Finset.sum_apply,neg_add_cancel_right]
  rfl

end BoltzmannBlowup.Fluid.Thermal
