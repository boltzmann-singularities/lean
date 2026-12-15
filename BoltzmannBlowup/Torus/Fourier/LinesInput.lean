module

public import BoltzmannBlowup.Torus.Fourier.LinesSum

/-!
# Lines and planes in frequency space (§4.3, `eq:four`)

The proof is in `Fourier.LinesSequence` (the sequences and the convolution lemma),
`Fourier.LinesGeometry` (geometry of planes, angular integrals and the projection
representation of the gain), `Fourier.LinesPair` (the estimates for one pair)
and `Fourier.LinesSum` (summation over the pairs and scaling). The time integral (4.6),
`eq:time`, controls the loss.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- The line, volume and `L²` estimates of §4.3 (lines and planes in
frequency space). If the inputs satisfy the four estimates (4.3) with
constant `M`, the source majorant satisfies the last three with constant
`C M²`: the loss by (4.6) and the convolution of `d` with `c, d, e`; the
gain by the projection representation `η⁺ = Π_ω η, η⁻ = P_ω η`, Hölder in the
angle, sweeping of planes with Jacobian `|K_p·ω|` and the interpolation
`b_p^{1/5} (d_p/|p|)^{4/5}`. -/
theorem bilinear_lines : ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℝ) (Ψ : Lattice → Vel → ℝ≥0∞),
    0 ≤ M → MajorantBounds M Ψ → ∀ k,
    (∀ a u : Vel, ‖u‖ = 1 →
      ∫⁻ r : ℝ, sourceMajorant Ψ k (a + r • u) ≤ ENNReal.ofReal (C * M ^ 2 * ck k)) ∧
    ∫⁻ ζ, sourceMajorant Ψ k ζ ≤ ENNReal.ofReal (C * M ^ 2 * dk k) ∧
    ∫⁻ ζ, sourceMajorant Ψ k ζ ^ 2 ≤ ENNReal.ofReal (C * M ^ 2 * ek k) ^ 2 :=
  freqLines_main

end BoltzmannBlowup.Torus
