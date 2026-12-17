module

public import Landau.Galerkin.Frequencies

/-!
# Fourier convergence on the unit phase torus

The projection in §3.1 uses Euclidean balls in the integer frequency
lattice. These exhaust the finite subsets of the lattice, so the Hilbert
basis expansion in Mathlib converges along the same sequence of projections.
We express the limit for the integral of the squared error of the pointwise
finite sums. This formulation transfers to the physical cube directly.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Topology UnitAddTorus
open scoped ComplexConjugate

namespace Landau.Galerkin

/-- Normalised Haar measure in the torus convergence theorem. -/
local instance torusLimitCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local notation "Torus" => UnitAddTorus Direction
local notation "L²T" => Lp ℂ 2 (volume : Measure Torus)

/-- The complex Fourier sum over the frequencies retained in §3.1. -/
def torusSum (N : ℕ) (g : Torus → ℂ) (x : Torus) : ℂ :=
  ∑ k ∈ frequencies N, mFourierCoeff g k * mFourier k x

/-- The L² series converges along the same balls as the finite-dimensional
scheme. The coefficients can be computed on any measurable representative. -/
theorem torusSum_L2_tendsto {g : Torus → ℂ} (hg : MemLp g 2) :
    Tendsto (fun N => ∑ k ∈ frequencies N, mFourierCoeff g k • mFourierLp 2 k)
      atTop (𝓝 (hg.toLp g)) := by
  have he (k : Lattice) : mFourierCoeff (hg.toLp g) k = mFourierCoeff g k := by
    unfold mFourierCoeff
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
  have h := hasSum_mFourier_series_L2 (hg.toLp g)
  simp only [he] at h
  exact (show Tendsto (fun s : Finset Lattice => ∑ k ∈ s, mFourierCoeff g k • mFourierLp 2 k)
    atTop (𝓝 (hg.toLp g)) from h).comp tendsto_frequencies

/-- On the torus the finite sums of the L² monomials have the pointwise
finite sums as representatives. -/
theorem torusSum_ae (N : ℕ) (g : Torus → ℂ) :
    ⇑(∑ k ∈ frequencies N, mFourierCoeff g k • mFourierLp 2 k : L²T)
      =ᵐ[volume] torusSum N g := by
  refine (Lp.coeFn_finsetSum (frequencies N)
    (fun k => mFourierCoeff g k • mFourierLp 2 k)).trans ?_
  have he : ∀ᵐ x : Torus, ∀ k : Lattice,
      (mFourierCoeff g k • mFourierLp 2 k : L²T) x = mFourierCoeff g k * mFourier k x := by
    refine ae_all_iff.mpr fun k => ?_
    filter_upwards [Lp.coeFn_smul (mFourierCoeff g k) (mFourierLp 2 k),
      coeFn_mFourierLp 2 k] with x hx hx'
    rw [hx, Pi.smul_apply, hx', smul_eq_mul]
  filter_upwards [he] with x hx
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => hx k

/-- Convergence of the squared integral error for an arbitrary L² field
on the phase torus, with the integral frequencies cut at length N. -/
theorem torusSum_tendsto {g : Torus → ℂ} (hg : MemLp g 2) :
    Tendsto (fun N => ∫ x : Torus, ‖torusSum N g x - g x‖ ^ 2)
      atTop (𝓝 0) := by
  let U := fun N => ∑ k ∈ frequencies N, mFourierCoeff g k • mFourierLp 2 k
  have h : Tendsto (fun N => ‖U N - hg.toLp g‖ ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0)] using
      (tendsto_iff_norm_sub_tendsto_zero.mp (torusSum_L2_tendsto hg)).pow 2
  refine h.congr' (.of_forall fun N => ?_)
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have he := (Lp.coeFn_sub (U N) (hg.toLp g)).trans
    ((torusSum_ae N g).sub hg.coeFn_toLp)
  refine integral_congr_ae ?_
  filter_upwards [he] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Pi.sub_apply]

end Landau.Galerkin
