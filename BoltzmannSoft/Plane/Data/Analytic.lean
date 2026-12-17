module

public import BoltzmannSoft.Plane.Conventions
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Analyticity of the initial density in (1.2)

Use the squared norm, which is analytic even at the origin. The square
root, logarithm and both fractional powers have strictly positive bases.
The translation in the free solution is jointly analytic in time,
position and velocity.

§2.1, `eq:datum` (1.2). Main declarations `datum_smooth`, `free_analytic` and
`datum_spatial_max`.

This is the two-dimensional case of Remark 4, at the end of §2.6.
-/

@[expose] public section
noncomputable section

open scoped ContDiff

namespace BoltzmannSoft.Plane

/-- The bracket stays strictly positive even at velocity zero. -/
theorem bracket_pos (v : Vel) : 0 < bracket v := by
  unfold bracket
  positivity

/-- The logarithm entering both B and D stays strictly positive. -/
theorem profile_log_pos (v : Vel) : 0 < Real.log (Real.exp 1 + bracket v) := by
  exact Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans
    (lt_add_of_pos_right _ (bracket_pos v)))

/-- Analyticity of the velocity bracket on Euclidean three-space. -/
theorem bracket_contDiff : ContDiff ℝ ω bracket := by
  have hs : ContDiff ℝ ω (fun v : Vel => 1 + ‖v‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  exact hs.sqrt (fun v => (show 0 < 1 + ‖v‖ ^ 2 by positivity).ne')

/-- Analyticity of the factor L applied to the velocity bracket. -/
theorem profile_log_contDiff :
    ContDiff ℝ ω (fun v : Vel => Real.log (Real.exp 1 + bracket v)) := by
  have h : ContDiff ℝ ω (fun v : Vel => Real.exp 1 + bracket v) :=
    contDiff_const.add bracket_contDiff
  exact h.log (fun v => (add_pos (Real.exp_pos 1) (bracket_pos v)).ne')

/-- Arbitrary products of powers of V and L(V) are real analytic. -/
theorem powers_contDiff (p q : ℝ) :
    ContDiff ℝ ω (fun v : Vel => bracket v ^ p * Real.log (Real.exp 1 + bracket v) ^ q) :=
  (bracket_contDiff.rpow_const_of_ne (p := p) (fun v => (bracket_pos v).ne')).mul
    (profile_log_contDiff.rpow_const_of_ne (p := q) (fun v => (profile_log_pos v).ne'))

/-- The tail B in (1.2) is real analytic for every kernel. -/
theorem profile_contDiff (k : Kernel) : ContDiff ℝ ω (profile k) := by
  refine (contDiff_const (c := (1 : ℝ))).div (powers_contDiff (degree k) (9 / 10)) ?_
  intro v
  exact (mul_pos (Real.rpow_pos_of_pos (bracket_pos v) _)
    (Real.rpow_pos_of_pos (profile_log_pos v) _)).ne'

/-- The concentration scale D in (1.2) is real analytic for every kernel. -/
theorem width_contDiff (k : Kernel) : ContDiff ℝ ω (width k) :=
  powers_contDiff (widthExponent k) (1 / 16)

/-- the dimension-two remark, real analyticity of the initial datum, jointly in x and v. -/
theorem datum_analytic (k : Kernel) (d : ℝ) :
    AnalyticOnNhd ℝ (fun z : Vel × Vel => datum k d z.1 z.2) Set.univ := by
  apply contDiff_omega_iff_analyticOnNhd.mp
  have hx : ContDiff ℝ ω (fun z : Vel × Vel => z.1) := contDiff_fst
  have hv : ContDiff ℝ ω (fun z : Vel × Vel => z.2) := contDiff_snd
  have hB : ContDiff ℝ ω (fun z : Vel × Vel => profile k z.2) :=
    (profile_contDiff k).comp hv
  have hD : ContDiff ℝ ω (fun z : Vel × Vel => width k z.2) :=
    (width_contDiff k).comp hv
  have hc : ContDiff ℝ ω (fun z : Vel × Vel => 1 + width k z.2 ^ 2) :=
    contDiff_const.add (hD.pow 2)
  have hy : ContDiff ℝ ω (fun z : Vel × Vel => ‖z.1 + z.2‖ ^ 2) :=
    (hx.add hv).norm_sq ℝ
  exact ((contDiff_const (c := d)).mul hB).mul (hc.mul hy).neg.exp

/-- The datum is smooth on all of phase space. This does not assert
uniform bounds on derivatives of arbitrary order. -/
theorem datum_smooth (k : Kernel) (d : ℝ) :
    ContDiff ℝ ∞ (fun z : Vel × Vel => datum k d z.1 z.2) :=
  (datum_analytic k d).contDiff

/-- Joint analyticity of free transport, including at the focusing time. -/
theorem free_analytic (k : Kernel) (d : ℝ) :
    AnalyticOnNhd ℝ (fun z : ℝ × Vel × Vel => free k d z.1 z.2.1 z.2.2) Set.univ := by
  apply contDiff_omega_iff_analyticOnNhd.mp
  have ht : ContDiff ℝ ω (fun z : ℝ × Vel × Vel => z.1) := contDiff_fst
  have hz : ContDiff ℝ ω (fun z : ℝ × Vel × Vel => z.2) := contDiff_snd
  have hx : ContDiff ℝ ω (fun z : ℝ × Vel × Vel => z.2.1) := contDiff_fst.comp hz
  have hv : ContDiff ℝ ω (fun z : ℝ × Vel × Vel => z.2.2) := contDiff_snd.comp hz
  exact (datum_analytic k d).contDiff.comp ((hx.sub (ht.smul hv)).prodMk hv)

/-- The spatial maximum in Remark 2, attained at x = −v. -/
theorem datum_spatial_max (k : Kernel) {d : ℝ} (hd : 0 ≤ d) (v : Vel) :
    IsGreatest (Set.range (fun x : Vel => datum k d x v)) (d * profile k v) := by
  refine ⟨⟨-v, by simp [datum]⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact mul_le_of_le_one_right (mul_nonneg hd (profile_pos k v).le)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (by positivity : 0 ≤ 1 + width k v ^ 2) (sq_nonneg ‖x + v‖))))

/-- The bracket has a positive lower bound independent of velocity. -/
theorem one_le_bracket (v : Vel) : 1 ≤ bracket v :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

/-- The bracket dominates the speed. -/
theorem norm_le_bracket (v : Vel) : ‖v‖ ≤ bracket v :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)

/-- The logarithm in (1.2) is at least one. -/
theorem one_le_profile_log (v : Vel) : 1 ≤ Real.log (Real.exp 1 + bracket v) := by
  simpa only [Real.log_exp] using
    Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (bracket_pos v).le)

/-- The profile is bounded by one uniformly in the angular kernel. -/
theorem profile_le_one (k : Kernel) (v : Vel) : profile k v ≤ 1 := by
  exact one_div_le_one_div_of_le zero_lt_one
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (one_le_bracket v) (degree_pos k).le)
      (Real.one_le_rpow (one_le_profile_log v) (by norm_num : (0 : ℝ) ≤ 9 / 10))) |>.trans
    (by norm_num)

end BoltzmannSoft.Plane
