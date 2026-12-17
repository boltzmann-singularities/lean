module

public import BoltzmannSoft.Spatial.Solution

/-!
# Forward difference at the two characteristic endpoints

Section 2.6, `eq:diff` (2.11). The iterated translation operator
`forwardSpatial` agrees with the explicit stencil used in the proof.
The theorem `IsMildFixedPoint.forward_difference_bound` expresses
the conclusion with the basepoints (tᵢ−t₀)v and mesh h = τ^b of
the manuscript, displaying a positive constant independent of d.
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace BoltzmannSoft

/-- The forward difference Δₕ in the first spatial coordinate. -/
def forwardSpatial (h : ℝ) (g : Vel → ℝ) (x : Vel) : ℝ :=
  g (x + firstAxis h) - g x

/-- Iteration of the forward difference agrees with the recursive
one-dimensional difference on each line parallel to the first axis. -/
theorem axisDelta_eq_forward (h : ℝ) (g : Vel → ℝ) (x : Vel) (n : ℕ) (r : ℝ) :
    axisDelta h (fun a => g (firstAxis a + x)) n r =
      (forwardSpatial h)^[n] g (firstAxis r + x) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [axisDelta, Function.iterate_succ_apply', forwardSpatial]
    simp only [ih, map_add, add_right_comm (firstAxis r)]

/-- Exact agreement of the moving stencil and Δₕᵐ at the moving basepoint. -/
theorem moving_stencil_eq_forward (k : Kernel) (f : Gas) (b τ t : ℝ) (v : Vel) :
    spatialDifference k (fun j => movingSamples f b τ v j t) =
      (forwardSpatial (τ ^ b))^[differenceOrder k] (fun x => f t x v) ((t - (1 - τ)) • v) := by
  let x := (t - (1 - τ)) • v
  let g := fun y => f t y v
  have h := spatial_difference_eq_axisDelta k (τ ^ b) (fun a => g (firstAxis a + x))
  rw [axisDelta_eq_forward, map_zero, zero_add] at h
  simpa only [firstAxis_apply, x, g, movingSamples, parallelPoint] using h

/-- The literal estimate (2.11) for the iterated forward difference.
The larger endpoint can depend on the observing velocity. The implicit
constant is `stencilCoefficient k b`, positive by `stencil_coefficient_pos`. -/
theorem IsMildFixedPoint.forward_difference_bound {k : Kernel} {f : Gas} {d b : ℝ}
    (hf : IsMildFixedPoint k d f) (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (hb : 0 < b) (hu : b < 1 / spatialIndex k) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ v : Vel, ‖v‖ ≤ 1 →
      let h := τ ^ b
      let t₀ := 1 - τ
      let t₁ := 1 - τ / 2
      stencilCoefficient k b * d ^ 2 * τ * Real.log (τ⁻¹) ^ (1 - 9 / 10 : ℝ) ≤
        max |(forwardSpatial h)^[differenceOrder k] (fun x => f t₀ x v) ((t₀ - t₀) • v)|
          |(forwardSpatial h)^[differenceOrder k] (fun x => f t₁ x v) ((t₁ - t₀) • v)| := by
  filter_upwards [hf.quantitative_difference_of_controls hd hs (hf.continuousAtFocus hd hs)
    (hf.characteristicEquation hd hs) hb hu] with τ h
  intro v hv
  specialize h v hv
  rw [moving_stencil_eq_forward, moving_stencil_eq_forward] at h
  exact h

end BoltzmannSoft
