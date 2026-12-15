module

public import BoltzmannBlowup.Torus.Fourier.Free
public import BoltzmannBlowup.Torus.Fourier.SignedClass
public import BoltzmannBlowup.Torus.Fourier.WeightedSup
public import BoltzmannBlowup.Torus.Fourier.BobylevSource

/-!
# Bobylev's formula and the weighted supremum estimate (§§4.1–4.2)

The two analytic inputs of the four Fourier estimates (4.3), `eq:four`, in the form used
by `Torus/Fourier/Estimates.lean`: Bobylev's formula (4.1), `eq:bob`, in integrated form
(`psi_source`, proved in `Fourier.BobylevSource` from the one-slice identity
`fourierBobylev_core` of `Fourier.BobylevSlice`), and the weighted supremum estimate of §4.2
with the convolution bound (4.5), `eq:conv` (`bilinear_sup`, proved in `Fourier.WeightedSup`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- Bobylev's formula (4.1) in integrated form. For a gas in a signed class
the moving-frame coefficient of the time-integrated collision operator
is the time integral of the right side of (4.1) at `η = ζ + τ(s) K_k`.
Proof: shift the cell along the free line (`x ↦ x - (t-s)v`), the product
formula on `𝕋³` for the spatial products, and the velocity identity
`fourierBobylev_velocity`; the time majorant is `C K(s)²`. -/
theorem psi_source {C : ℝ} {g : Gas} (hg : SignedClass C g) (k : Lattice) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 2) (ζ : Vel) :
    psi (source g) k t ζ = ∫ s in Icc 0 t, bobylevRhs (coef g) k s (ζ + τ s • Kf k) :=
  fourierBobylev_psi_source hg k ht ζ

/-- The explicit majorant `b_p ⟨ζ⟩^{-6}` of the weighted supremum. -/
def supWeight (p : Lattice) (ζ : Vel) : ℝ≥0∞ := ENNReal.ofReal (bk p * bracket ζ ^ (-6 : ℝ))

/-- The weighted supremum estimate of §4.2. For inputs `b_p ⟨ζ⟩^{-6}`
the source majorant integrated over any time interval of length
`0 < h ≤ 2` is at most `C √h b_k ⟨ζ⟩^{-6}`: Peetre's inequality for the two
shifted frequencies (which add up to `ζ`), the spherical average
`O(⟨η⟩^{-2})`, the time integrals `C √h n_k^{-1/2}`, `C √h n_j^{-1/2}` of the
gain and the loss, and the convolution bound (4.5). -/
theorem bilinear_sup : ∃ C : ℝ, 0 ≤ C ∧ ∀ t₀ h : ℝ, 0 < h → h ≤ 2 → ∀ k ζ,
    ∫⁻ s in Icc t₀ (t₀ + h), bobylevMajorant supWeight k s (ζ + τ s • Kf k) ≤
      ENNReal.ofReal (C * Real.sqrt h * bk k * bracket ζ ^ (-6 : ℝ)) :=
  fourierBobylev_bilinear_sup

end BoltzmannBlowup.Torus
