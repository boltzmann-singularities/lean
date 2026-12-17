module

public import Boltzmann.Conventions
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Positivity and analyticity of the tilted Gaussian

The initial data of Theorem 1 (`theo:main`), defined in `eq:data` (1.2), are
restrictions of a jointly real analytic function of time, position and velocity.
The argument for `bracket_contDiff` is adapted from the earlier focusing
formalisation (branch `focusing`, `BoltzmannBlowup/Data/Analytic.lean`). We
differentiate the squared norm, avoiding a singularity at zero.

The principal results are `datum_analytic`, `datum_pos`, `free_analytic` and
`truncated_analytic`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open scoped ContDiff RealInnerProductSpace

/-- Analyticity of the Japanese bracket, including the origin. -/
theorem bracket_contDiff : ContDiff ℝ ω bracket := by
  have hs : ContDiff ℝ ω (fun v : Vel => 1 + ‖v‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  exact hs.sqrt (fun v => (show 0 < 1 + ‖v‖ ^ 2 by positivity).ne')

/-- Every real power of the velocity bracket is analytic. -/
theorem bracket_rpow_contDiff (a : ℝ) : ContDiff ℝ ω (fun v => bracket v ^ a) :=
  bracket_contDiff.rpow_const_of_ne (fun v => (bracket_pos v).ne')

/-- Joint real analyticity of the free density in all seven variables. -/
theorem free_analytic (p ε : ℝ) :
    AnalyticOnNhd ℝ (fun z : ℝ × Vel × Vel => free p ε z.1 z.2.1 z.2.2) Set.univ := by
  apply contDiff_omega_iff_analyticOnNhd.mp
  have ht : ContDiff ℝ ω (fun z : ℝ × Vel × Vel => z.1) := contDiff_fst
  have hz : ContDiff ℝ ω (fun z : ℝ × Vel × Vel => z.2) := contDiff_snd
  have hx : ContDiff ℝ ω (fun z : ℝ × Vel × Vel => z.2.1) := contDiff_fst.comp hz
  have hv : ContDiff ℝ ω (fun z : ℝ × Vel × Vel => z.2.2) := contDiff_snd.comp hz
  have hY : ContDiff ℝ ω (fun z : ℝ × Vel × Vel => Y z.1 z.2.1 z.2.2) :=
    hx.add (((contDiff_const (c := (1 : ℝ))).sub ht).smul hv)
  have hB := ((contDiff_const (c := tilt p)).mul (hv.inner ℝ hY)).div
    (bracket_contDiff.comp hv) (fun z => (bracket_pos z.2.2).ne')
  exact ((contDiff_const (c := ε)).mul ((bracket_rpow_contDiff (-p)).comp hv)).mul
    (((hY.norm_sq ℝ).neg.sub hB).exp)

/-- Joint real analyticity of the initial datum in position and velocity. -/
theorem datum_analytic (p ε : ℝ) :
    AnalyticOnNhd ℝ (fun z : Vel × Vel => datum p ε z.1 z.2) Set.univ := by
  apply contDiff_omega_iff_analyticOnNhd.mp
  have hi : ContDiff ℝ ω (fun z : Vel × Vel => ((0 : ℝ), z)) :=
    contDiff_const.prodMk contDiff_id
  have hcomp := (contDiff_omega_iff_analyticOnNhd.mpr (free_analytic p ε)).comp hi
  simp only [Function.comp_def] at hcomp
  exact hcomp

/-- The free evolution stays strictly positive for positive amplitude. -/
theorem free_pos (p : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) (x v : Vel) :
    0 < free p ε t x v :=
  mul_pos (mul_pos hε (Real.rpow_pos_of_pos (bracket_pos v) _)) (Real.exp_pos _)

/-- Strict positivity of the initial datum of `theo:main`. -/
theorem datum_pos (p : ℝ) {ε : ℝ} (hε : 0 < ε) (x v : Vel) :
    0 < datum p ε x v :=
  free_pos p hε 0 x v

/-- The extra multiplier in the final corollary preserves analyticity. -/
theorem truncated_analytic (p ε R : ℝ) :
    AnalyticOnNhd ℝ (fun z : ℝ × Vel × Vel => truncated p ε R z.1 z.2.1 z.2.2) Set.univ := by
  apply contDiff_omega_iff_analyticOnNhd.mp
  have hv : ContDiff ℝ ω (fun z : ℝ × Vel × Vel => z.2.2) := contDiff_snd.comp contDiff_snd
  exact ((((bracket_contDiff.comp hv).pow 2).neg.div_const (R ^ 2)).exp).mul
    (contDiff_omega_iff_analyticOnNhd.mpr (free_analytic p ε))

/-- The truncated free profile stays positive. -/
theorem truncated_pos (p : ℝ) {ε : ℝ} (hε : 0 < ε) (R t : ℝ) (x v : Vel) :
    0 < truncated p ε R t x v :=
  mul_pos (Real.exp_pos _) (free_pos p hε t x v)

/-- The free density is exactly the transport of the initial values. -/
theorem free_eq_datum (p ε t : ℝ) (x v : Vel) :
    free p ε t x v = datum p ε (x - t • v) v := by
  have he : Y t x v = Y 0 (x - t • v) v := by
    simp only [Y, sub_smul, one_smul, sub_zero]
    abel
  unfold datum free
  rw [he]

end Boltzmann
