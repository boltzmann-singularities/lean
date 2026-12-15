module

public import BoltzmannBlowup.Torus.Fourier.SignedClass
public import BoltzmannBlowup.Torus.Fourier.BobylevSlice
public import BoltzmannBlowup.Torus.Global.PhaseSource

/-!
# Bobylev's formula after time two

The time-integrated collision operator `localFourierSource t₀ g` along free
lines started at `t₀`, and Bobylev's formula `eq:bob` (4.1) in integrated form
for it on an interval `[t₀, T]` with `t₀ ≥ 2`. This is the analogue of
`psi_source` on the slab, used for the local extension of §5.1
(`sec:global`). The exchange of the time integral with the phase coefficient
and the shift by free transport are `localPhase_source_phi`. The identity at
each time is the one-slice Bobylev formula `fourierBobylev_core_coef`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- The time-integrated collision operator along the free line ending at
`(t,x,v)`, started at time `t₀`: `∫_{t₀}^t Q(g,g)(s, x-(t-s)v, v) ds`. -/
def localFourierSource (t₀ : ℝ) (g : Gas) (t : ℝ) (x v : Vel) : ℝ :=
  ∫ s in Icc t₀ t, collisionRhs κ g s (flight t s x v) v

/-- Bobylev's formula (4.1) in integrated form after time two. For a
Borel periodic gas bounded by `C W` on `[t₀, T]` with `t₀ ≥ 2`, the
moving-frame coefficient of the time-integrated collision operator started
at `t₀` is the time integral over `[t₀, t]` of the right side of (4.1) at
`η = ζ + τ(s) K_k`. After time two the density of `W` is bounded
(`localSol_density_late`), so `ρ_{|g(s)|} ≤ C Cd` and all integrals converge
absolutely, uniformly in `s ∈ [t₀, T]`. -/
theorem localFourier_psi_source {C t₀ T : ℝ} {g : Gas} (ht₀ : 2 ≤ t₀) (hb : BorelGas g)
    (hp : Periodic g) (hbd : ∀ s ∈ Icc t₀ T, ∀ x v, |g s x v| ≤ C * W s x v)
    (k : Lattice) {t : ℝ} (ht : t ∈ Icc t₀ T) (ζ : Vel) :
    psi (localFourierSource t₀ g) k t ζ = ∫ s in Icc t₀ t, bobylevRhs (coef g) k s (ζ + τ s • Kf k) := by
  have hC : 0 ≤ C := localPhase_C_nonneg hbd ht
  rw [show psi (localFourierSource t₀ g) k t ζ = psi (fun t x v =>
      ∫ s in Icc t₀ t, collisionRhs κ g s (flight t s x v) v) k t ζ from rfl,
    localPhase_source_phi ht₀ hb hp hbd k ht ζ]
  refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  have hsT : s ∈ Icc t₀ T := ⟨hs.1, hs.2.trans ht.2⟩
  exact fourierBobylev_core_coef (hb.comp (f := fun p : Vel × Vel => (s, p)) measurable_prodMk_left)
    (localPhase_rho_sq_finite (ht₀.trans hs.1) hC (hbd s hsT)) k _

end BoltzmannBlowup.Torus
