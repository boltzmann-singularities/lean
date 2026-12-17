module

public import Landau.Sobolev.Classical
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The H² embedding and its quantitative estimate

Section 4.1, Theorem 1 (`theo:main`). We sum the diagonal second
derivatives over an orthonormal basis, identify the sum with the
distributional Laplacian, and use the explicit Bessel multiplier to
construct the Mathlib Sobolev element. The estimate `Realises.norm_sub_le`
applies to differences and thus also to time continuity.
-/

@[expose] public section
noncomputable section

open MeasureTheory TemperedDistribution
open scoped Real SchwartzMap Laplacian LineDeriv

namespace Landau

namespace Sobolev

/-- The index type of the six-dimensional Euclidean orthonormal basis. -/
abbrev Axis := Fin (Module.finrank ℝ HilbertPhase)

/-- A fixed Euclidean orthonormal basis on the Hilbert model. -/
def frame : OrthonormalBasis Axis ℝ HilbertPhase := stdOrthonormalBasis ℝ HilbertPhase

/-- Each basis direction is a unit vector. -/
theorem norm_frame (i : Axis) : ‖frame i‖ = 1 := frame.orthonormal.1 i

/-- The six terms in the Bessel multiplier cost at most one copy of the
classical second derivative norm. -/
theorem bessel_factor_le : ((2 * π) ^ 2)⁻¹ * 6 ≤ 1 := by
  rw [← div_eq_inv_mul, div_le_one (by positivity)]
  nlinarith only [Real.pi_gt_three, sq_nonneg (π - 3)]

end Sobolev

namespace ClassicalH2
open Sobolev

variable {F : Phase → ℝ} (hF : ClassicalH2 F)

/-- A single diagonal entry of the Hessian as an L² element. -/
def diagonalLp (i : Axis) : Lp ℂ 2 (volume : Measure HilbertPhase) :=
  (hF.memLp_second (norm_frame i).le).toLp (complexLift (second F (frame i)))

/-- The classical Euclidean Laplacian as an L² element. -/
def laplacianLp : Lp ℂ 2 (volume : Measure HilbertPhase) := ∑ i, hF.diagonalLp i

/-- The L² representative of the Bessel potential. -/
def besselLp : Lp ℂ 2 (volume : Measure HilbertPhase) :=
  hF.memLp_lift.toLp (complexLift F) - ((2 * π) ^ 2)⁻¹ • hF.laplacianLp

/-- The sum of the classical diagonal entries is exactly the Laplacian
in Mathlib's tempered distribution sense. -/
theorem laplacian_distribution :
    Δ (hF.memLp_lift.toLp (complexLift F) : 𝓢'(HilbertPhase, ℂ)) =
      Lp.toTemperedDistributionCLM ℂ volume 2 hF.laplacianLp := by
  rw [TemperedDistribution.laplacian_eq_sum frame, laplacianLp, map_sum]
  exact Finset.sum_congr rfl fun i _ => hF.distribution_second (norm_frame i).le

/-- Order-two Bessel potential identity for an arbitrary classical H² field. -/
theorem bessel_distribution :
    besselPotential HilbertPhase ℂ 2
      (hF.memLp_lift.toLp (complexLift F) : 𝓢'(HilbertPhase, ℂ)) =
      Lp.toTemperedDistributionCLM ℂ volume 2 hF.besselLp := by
  rw [besselPotential_two, hF.laplacian_distribution, besselLp, map_sub,
    ContinuousLinearMap.map_smul_of_tower]
  rfl

/-- Sobolev membership of the embedded function as a tempered distribution. -/
theorem memSobolev :
    MemSobolev 2 2 (hF.memLp_lift.toLp (complexLift F) : 𝓢'(HilbertPhase, ℂ)) :=
  ⟨hF.besselLp, hF.bessel_distribution⟩

/-- The actual element of the Mathlib Sobolev space defined by the field. -/
def element : H2 where
  toDistr := hF.memLp_lift.toLp (complexLift F)
  toLp := hF.besselLp
  bessel_toDistr_eq_toLp := hF.bessel_distribution

/-- The Sobolev element represents exactly the given field. -/
theorem realises : Realises F hF.element := ⟨hF.memLp_lift,rfl⟩

/-- Quantitative L² estimate for the Euclidean Laplacian. -/
theorem norm_laplacian_le : ‖hF.laplacianLp‖ ≤ 6 * derivativeL2 2 F := by
  refine (norm_sum_le _ _).trans ?_
  have h (i : Axis) : ‖hF.diagonalLp i‖ ≤ derivativeL2 2 F :=
    hF.norm_lift_of_le le_rfl _ (abs_second_le F (norm_frame i).le)
  simpa only [Finset.sum_const, Finset.card_univ, Axis, Fintype.card_fin, finrank_phase,
    nsmul_eq_mul, Nat.cast_ofNat] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

/-- The Fourier H² norm is dominated by the two classical norms with
no additional constant. -/
theorem norm_element_le : ‖hF.element‖ ≤ derivativeL2 0 F + derivativeL2 2 F := by
  have hf : ‖hF.memLp_lift.toLp (complexLift F)‖ ≤ derivativeL2 0 F :=
    hF.norm_lift_of_le (Nat.zero_le 2) hF.memLp_lift (fun q => by
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs])
  rw [← BesselPotentialSpace.norm_toLp_eq]
  change ‖hF.besselLp‖ ≤ _
  refine (norm_sub_le _ _).trans (add_le_add hf ?_)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hF.norm_laplacian_le (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) bessel_factor_le

end ClassicalH2

/-- Norm estimate for any representative of a classical phase-space field. -/
theorem Realises.norm_le {F : Phase → ℝ} {u : H2} (hu : Realises F u) (hF : ClassicalH2 F) :
    ‖u‖ ≤ derivativeL2 0 F + derivativeL2 2 F := by
  rw [hu.unique hF.realises]
  exact hF.norm_element_le

/-- The H² norm of a difference is bounded by the ordinary zeroth and
second derivative norms of the difference. -/
theorem Realises.norm_sub_le {F G : Phase → ℝ} {u v : H2}
    (hu : Realises F u) (hv : Realises G v) (hF : ClassicalH2 F) (hG : ClassicalH2 G) :
    ‖u - v‖ ≤ derivativeL2 0 (F - G) + derivativeL2 2 (F - G) :=
  (hu.sub hv).norm_le (hF.sub hG)

end Landau
