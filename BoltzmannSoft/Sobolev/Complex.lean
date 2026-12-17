module

public import BoltzmannSoft.Sobolev.ComplexNorm
public import BoltzmannSoft.Sobolev.Blowup

/-!
# Localised Sobolev blowup for complex cutoffs

Section 2.6. `ComplexMixedBlowup` gives `eq:sob` (1.4) for complex cutoffs.
In `complex_sobolev_blowup` the real part of χ is a real cutoff and
controls the same solution from below in mixed norm. Theorem
`spatial_sobolev_breakdown` applies this to all orders in Theorem 1.

Adapted from the focusing branch of boltzmann-singularities/lean.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ContDiff

namespace BoltzmannSoft

/-- Finiteness before time one and infinite upper limit of the L²_v H^s_x
norm of the product of a complex cutoff with a real density. -/
def ComplexMixedBlowup (f : Gas) (s : ℝ) (χ : Vel × Vel → ℂ) : Prop :=
  (∀ t ∈ Ico (0 : ℝ) 1, Integrable
    (complexSpatialEnergy s (fun p => χ p * (f t p.1 p.2 : ℂ))) (volume.prod volume)) ∧
  ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧
    M < complexMixedNorm s (fun p => χ p * (f t p.1 p.2 : ℂ))

/-- The real-cutoff conclusion of Theorem 1 and smoothness of the phase
slices imply the complex-cutoff version for the very same gas. -/
theorem complex_sobolev_blowup {k : Kernel} {f : Gas}
    (hloss : RealSpatialSobolevBreakdown k f)
    (hsm : ∀ t ∈ Ico (0 : ℝ) 1, ContDiff ℝ ∞ (fun p : Vel × Vel => f t p.1 p.2))
    {χ : Vel × Vel → ℂ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hone : ∀ᶠ p in 𝓝 (0 : Vel × Vel), χ p = 1)
    {s : ℝ} (hs : spatialIndex k + 3 / 2 < s) :
    ComplexMixedBlowup f s χ := by
  have hs₀ : 0 ≤ s := by linarith only [hs, (spatial_index_bounds k).1]
  have hreal : MixedBlowup f s (fun p => (χ p).re) := by
    refine hloss _ (Complex.reCLM.contDiff.comp hχ) (hc.comp_left (g := Complex.re) rfl)
      ?_ s hs
    filter_upwards [hone] with p hp
    change (χ p).re = 1
    simp only [hp, Complex.one_re]
  let g := fun (t : ℝ) (p : Vel × Vel) => χ p * (f t p.1 p.2 : ℂ)
  have hg (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ContDiff ℝ ∞ (g t) :=
    hχ.mul (Complex.ofRealCLM.contDiff.comp (hsm t ht))
  have hgc (t : ℝ) : HasCompactSupport (g t) := hc.mul_right
  have hfinite (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      Integrable (complexSpatialEnergy s (g t)) (volume.prod volume) :=
    complex_spatial_energy_integrable (hg t ht) (hgc t) hs₀
  refine ⟨hfinite, ?_⟩
  intro δ hδ M
  obtain ⟨t, ht, ht₀, hlarge⟩ := hreal.2 δ hδ M
  have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht₀.le, ht.2⟩
  have hi : Integrable (g t) (volume.prod volume) :=
    (hg t ht').continuous.integrable_of_hasCompactSupport (hgc t)
  have he : (fun p => (g t p).re) = fun p => (χ p).re * f t p.1 p.2 := by
    funext p
    simp [g, Complex.mul_re]
  have hr := hreal.1 t ht'
  rw [← he] at hr hlarge
  exact ⟨t, ht, ht₀, hlarge.trans_le (mixed_norm_re_le hi (hfinite t ht') hr)⟩

/-- The localised mixed Sobolev obstruction in Theorem 1 for every
complex cutoff equal to one near phase-space zero. -/
def SpatialSobolevBreakdown (k : Kernel) (f : Gas) : Prop :=
  ∀ χ : Vel × Vel → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
    (∀ᶠ p in 𝓝 (0 : Vel × Vel), χ p = 1) →
    ∀ s : ℝ, spatialIndex k + 3 / 2 < s → ComplexMixedBlowup f s χ

/-- The logarithmic difference bound (2.11) and pre-focus regularity
imply (1.4) for a single solution at every permitted exponent. -/
theorem spatial_sobolev_breakdown {k : Kernel} {f : Gas} (hd : LogDifference k f)
    (hsm : ∀ t ∈ Ico (0 : ℝ) 1, ContDiff ℝ ∞ (fun p : Vel × Vel => f t p.1 p.2)) :
    SpatialSobolevBreakdown k f :=
  fun _ hχ hc hone _ hs => complex_sobolev_blowup
    (real_spatial_sobolev_breakdown hd hsm) hsm hχ hc hone hs

end BoltzmannSoft
