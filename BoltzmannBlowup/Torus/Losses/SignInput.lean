module

public import BoltzmannBlowup.Torus.Fourier.Estimates
public import BoltzmannBlowup.Torus.Fourier.FreeCoeff
public import BoltzmannBlowup.Torus.Losses.VolumeGain
public import BoltzmannBlowup.Torus.Losses.Slice

/-!
# The leading coefficient: definitions and the two analytic inputs

Definitions for `eq:leading` (4.7) and `eq:sign` (4.9) in §4.5.

* `leadSignGainMaj Ψ k s η` is the gain half of `bobylevMajorant`, the
  majorant of the gain in Bobylev's formula `eq:bob` (4.1) when the inputs are
  majorised by `Ψ` in the moving frame.
* `leadSignJ j t v = J_j(t,v)` is the time integral of the free density
  coefficient in the moving frame,
  `J_j(t,v) = ∫₀ᵗ e^{-iτ(s)K_j·v} φ^fr_j(s,0) ds`. Since
  `φ^fr_j(s,0) = ∫ e^{iτ(s)K_j·w} F_j(w) dw` with `F_j = amp(π²|j|², ·)`
  (`fourierFree_xCoeff_free`), the substitution `r = τ(s)` gives the paper's
  `J_j(t,v) = ∫_τ^1 ∫ e^{irK_j·(w-v)} F_j(w) dw dr`.

The two analytic inputs, proved in `Losses.VolumeGain` and `Losses.Slice`:

* `leadSign_gain_volume`: the volume estimate for the gain, with the strict
  improvement `n_k^{-3/10}` over `d_k`;
* `leadSign_slice`: the slice bound `eq:slice` (4.8), `Re J_j(1,v) ≳ d_j` for
  `|v| ≤ 1` and `|j|` large.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- The gain half of `bobylevMajorant`. -/
def leadSignGainMaj (Ψ : Lattice → Vel → ℝ≥0∞) (k : Lattice) (s : ℝ) (η : Vel) : ℝ≥0∞ :=
  ∑' p : Lattice, ∫⁻ σ, Ψ p (postV η 0 σ.val - τ s • Kf p) *
      Ψ (k - p) (postW η 0 σ.val - τ s • Kf (k - p)) ∂scattering

/-- `J_j(t,v) = ∫₀ᵗ e^{-iτ(s)K_j·v} φ^fr_j(s,0) ds`, the free density coefficient
integrated along the backward characteristic in the moving frame. -/
def leadSignJ (j : Lattice) (t : ℝ) (v : Vel) : ℂ :=
  ∫ s in Icc 0 t, Complex.exp (-((τ s * ⟪Kf j, v⟫ : ℝ) : ℂ) * Complex.I) * coef (free 1) s j 0

/-- The volume estimate of §4.3 for the gain (proved in `Losses.VolumeGain`), with the strict improvement
over `d_k`. If the inputs satisfy the four estimates (4.3) with constant `M`,
the time and volume integral of the gain majorant is `O(M² d_k n_k^{-3/10})`.
Proof idea: by the symmetry `σ ↦ -σ` put the larger index `p` (`|p| ≥ |j|`,
`p + j = k`) at `η⁺`; write `η⁺ = Π_ω η`, `η⁻ = P_ω η` with density
`2|η̂·ω| ≤ 2`; for fixed `ω, s` the volume integral separates into a plane
integral of `Ψ_p` times a line integral of `Ψ_j` (`≤ M c_j`); the time integral
of the plane integral is `≤ C M min(b_p, d_p/|K_p·ω|)` (shifted supremum bound,
resp. sweeping of planes with Jacobian `|K_p·ω|`), whose angular average is
`≤ C M b_p^{1/5} (d_p/|p|)^{4/5} ≲ M d_p n_p^{-3/10}`; finally `n_p ≳ n_k` and
`∑ c_j < ∞` (`freqLines_conv`). -/
theorem leadSign_gain_volume : ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℝ) (Ψ : Lattice → Vel → ℝ≥0∞),
    0 ≤ M → MajorantBounds M Ψ → ∀ k : Lattice,
    ∫⁻ ζ, ∫⁻ s in Icc (0 : ℝ) 2, leadSignGainMaj Ψ k s (ζ + τ s • Kf k) ≤
      ENNReal.ofReal (C * M ^ 2 * dk k * nk k ^ (-(3 / 10 : ℝ))) :=
  volGain_gain_volume

/-- The slice bound (4.8). There are `c > 0` and `K` such that
`Re J_j(1,v) ≥ c d_j` for `|j| ≥ K` and `|v| ≤ 1`.
Proof (`lossSlice_main`, `Torus/Losses/Slice.lean`): `F_j = amp(π²|j|²,·)` is real, so
`Re J_j(1,v) = ∫₀¹ G_j` with `G_j(r) = ∫ F_j(w) cos(rK_j·(w-v)) dw`. Instead of
Fourier inversion, compare with `∫₀^∞ G_j(r) e^{-|K_j|²r²/4} dr` (error
`O(b_j/R_j²)` by the decay (4.4), `free_decay`), which by Fubini and the
Gaussian Fourier transform is `(√π/|K_j|) ∫ F_j(w) e^{-(K̂_j·(w-v))²} dw`; on
the part `|w| ≍ R_j` of this unit slab, of volume `≍ R_j²`,
`F_j(w) ≳ R_j^{-3} L_j^{-9/10} n_j^{-3}`, whence `≳ d_j`. -/
theorem leadSign_slice : ∃ c K : ℝ, 0 < c ∧ ∀ j : Lattice, K ≤ ‖lat j‖ → ∀ v : Vel, ‖v‖ ≤ 1 →
    c * dk j ≤ (leadSignJ j 1 v).re :=
  lossSlice_main

end BoltzmannBlowup.Torus
