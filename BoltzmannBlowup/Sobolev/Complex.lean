module

public import BoltzmannBlowup.Sobolev.ComplexNorm
public import BoltzmannBlowup.MainTheorem

/-!
# Remark 2 for complex phase cutoffs

`ComplexMixedBlowup` gives the mixed norm in (1.4), `eq:sobolev`, when
χ can take complex values. In `complex_sobolev_blowup` the real part of χ
is a real cutoff and controls the same solution from below in mixed norm.
`focused_complex_sobolev_loss` applies this observation to the solution
of Theorem 1 (`theo:main`) for all the exponents of Remark 2 (`rem:sobolev`).
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ContDiff

namespace BoltzmannBlowup

/-- Finiteness before time one and infinite upper limit of the L²_v H^s_x
norm of the product of a complex cutoff with a real density. -/
def ComplexMixedBlowup (f : Gas) (s : ℝ) (χ : Vel × Vel → ℂ) : Prop :=
  (∀ t ∈ Ico (0 : ℝ) 1, Integrable
    (complexSpatialEnergy s (fun p => χ p * (f t p.1 p.2 : ℂ))) (volume.prod volume)) ∧
  ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, 0 < t ∧
    M < complexMixedNorm s (fun p => χ p * (f t p.1 p.2 : ℂ))

/-- The real-cutoff conclusion of Remark 2 and smoothness of the phase
slices imply the complex-cutoff version for the very same gas. -/
theorem complex_sobolev_blowup {k : Kernel} {f : Gas}
    (hloss : SpatialSobolevBreakdown k f)
    (hsm : ∀ t ∈ Ico (0 : ℝ) 1, ContDiff ℝ ∞ (fun p : Vel × Vel => f t p.1 p.2))
    {χ : Vel × Vel → ℂ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hone : ∀ᶠ p in 𝓝 (0 : Vel × Vel), χ p = 1)
    {s : ℝ} (hs : spatialIndex k + 3 / 2 < s) :
    ComplexMixedBlowup f s χ := by
  have hs₀ : 0 ≤ s := by linarith only [hs, (spatial_index_bounds k).1]
  have hreal : MixedBlowup f s (fun p => (χ p).re) := by
    refine hloss.1 _ (Complex.reCLM.contDiff.comp hχ) (hc.comp_left (g := Complex.re) rfl)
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

/-- Remark 2, equation (1.4), for every complex-valued smooth compactly
supported phase cutoff identically one near the origin. The Picard solution
is independent of the cutoff and the Sobolev order. -/
theorem focused_complex_sobolev_loss (k : Kernel) {d : ℝ} (hd : 0 < d)
    (hs : d ≤ SmallData.threshold) (χ : Vel × Vel → ℂ) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hone : ∀ᶠ p in 𝓝 (0 : Vel × Vel), χ p = 1)
    (s : ℝ) (hs' : spatialIndex k + 3 / 2 < s) :
    ComplexMixedBlowup (focused k d) s χ :=
  complex_sobolev_blowup (focused_sobolev_loss k hd hs).1
    (fun _ ht => phase_slice_smooth (focused_solution k hd hs).smooth ht)
    hχ hc hone hs'

end BoltzmannBlowup
