module

public import BoltzmannBlowup.Fluid.LerayAveraging.CurlTests

/-!
# Harmonicity after one spatial smoothing

For the strong velocity limit in Remark 4 of `sec:conclude`, it
suffices to test against translates of a single smooth annular kernel
at a time. The acoustic estimate makes the smoothed profile
divergence-free. Together with the curl tests this forces it to
be harmonic, hence zero in L² on the whole space.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Averaging Energy LerayEntropy LerayFlight
open LerayEntropy.Korn (blend)
open Pressure (D D_comm D_sum harmonic_zero lap smooth_D)

variable {G : Probe} {k : Potential}

/-- The spatial test giving convolution with k at y. -/
def reflected (k : Potential) (y x : Vel) := k (y - x)

/-- The gradient of the translated kernel, in the variable paired with velocity. -/
def gradient (k : Potential) (y : Vel) : Probe := fun i => D i (reflected k y)

/-- Smoothness and compact support of reflected translates. -/
theorem reflected_good (hk : Korn.Kernel k) (y : Vel) : Good (reflected k y) :=
  ⟨hk.smooth.comp (show ContDiff ℝ ∞ (fun x => y - x) by fun_prop),
    hk.compact.comp_homeomorph (Homeomorph.subLeft y)⟩

/-- A derivative taken in the integration variable contributes a minus sign. -/
theorem gradient_eq (hk : Korn.Kernel k) (y x : Vel) (i : Fin 3) :
    gradient k y i x = -D i k (y - x) := by
  have hd := (hk.smooth.differentiable (by simp) (y - x)).hasFDerivAt
  have he := ((hasFDerivAt_id (𝕜 := ℝ) x).const_sub y)
  change fderiv ℝ (k ∘ fun x => y - x) x (axis i) = -fderiv ℝ k (y - x) (axis i)
  rw [(hd.comp x he).fderiv]
  simp

/-- Pairing with a translated gradient differentiates the spatial convolution. -/
theorem gradient_pair (hk : Korn.Kernel k) (hG : ∀ i, MemLp (G i) 2 volume)
    (y : Vel) (i j : Fin 3) :
    (∫ x, G i x * gradient k y j x) = -D j (blend k (G i)) y := by
  rw [hk.diff (hG i)]
  simp only [gradient_eq hk, mul_neg, integral_neg, blend]

/-- Annihilating solenoidal fields makes the spatial convolution curl-free. -/
theorem smoothed_curl (hk : Korn.Kernel k) (hG : ∀ i, MemLp (G i) 2 volume)
    (hs : Annihilates G) (i j : Fin 3) :
    D j (blend k (G i)) = D i (blend k (G j)) := by
  funext y
  apply neg_injective
  rw [← gradient_pair hk hG, ← gradient_pair hk hG]
  exact hs.curl hG (reflected_good hk y) i j

/-- Testing against the translated gradients gives vanishing divergence. -/
theorem smoothed_div (hk : Korn.Kernel k) (hG : ∀ i, MemLp (G i) 2 volume)
    (hd : ∀ y, spatialPair G (gradient k y) = 0) :
    ∑ i, D i (blend k (G i)) = 0 := by
  funext y
  have he := hd y
  simp only [spatialPair, gradient_pair hk hG, Finset.sum_neg_distrib, neg_eq_zero] at he
  rw [Finset.sum_apply]
  exact he

/-- Each smoothed component vanishes on the entire physical space. -/
theorem smoothed_zero (hk : Korn.Kernel k) (hG : ∀ i, MemLp (G i) 2 volume)
    (hs : Annihilates G) (hd : ∀ y, spatialPair G (gradient k y) = 0) (i : Fin 3) :
    blend k (G i) = 0 := by
  have hr (j) := hk.regular (hG j)
  have ht (j l) := (smooth_D (hr j).smooth l).differentiable (by simp)
  refine harmonic_zero ((hr i).smooth.differentiable (by simp)) (hr i).value
    (ht i) (hr i).first (fun j => (hr i).second j j) ?_
  have he (j) : D j (D j (blend k (G i))) = D i (D j (blend k (G j))) := by
    rw [smoothed_curl hk hG hs i j, D_comm (hr j).smooth j i]
  unfold lap
  simp_rw [he]
  rw [← D_sum (fun j => ht j j), smoothed_div hk hG hd]
  funext x
  simp [D, Regular.xDeriv]

end BoltzmannBlowup.Fluid.LerayAveraging
