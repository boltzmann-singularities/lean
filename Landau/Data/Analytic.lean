module

public import Landau.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The analytic initial profile

Theorem 1 (`theo:main`), §1, equation (1.2) (`eq:data`). We reuse the
analyticity of the Japanese bracket and its logarithmic correction from
the Boltzmann focusing proof. The Landau profile uses a rational spatial
factor, a separate exponential and different radial exponents.
`P_contDiff` and `weight_contDiff` are useful in the differentiated
equation of §2. The conclusions for the data are `datum_analytic`,
`datum_pos` and `datum_spatial_max`.
-/

@[expose] public section
noncomputable section

open scoped ContDiff

namespace Landau

/-- The Japanese bracket is analytic even at the origin. -/
theorem bracket_contDiff : ContDiff ℝ ω bracket :=
  ((contDiff_const (c := (1 : ℝ))).add (contDiff_norm_sq ℝ)).sqrt
    (fun v => (show (0 : ℝ) < 1 + ‖v‖ ^ 2 by positivity).ne')

/-- Analyticity of L evaluated at the Japanese bracket. -/
theorem L_bracket_contDiff : ContDiff ℝ ω (fun v : Vel => L (bracket v)) :=
  ((contDiff_const (c := Real.exp 1)).add bracket_contDiff).log
    (fun v => (add_pos (Real.exp_pos 1) (bracket_pos v)).ne')

/-- Analyticity of the reciprocal width as a function of velocity. -/
theorem D_bracket_contDiff : ContDiff ℝ ω (fun v : Vel => D (bracket v)) :=
  bracket_contDiff.mul (L_bracket_contDiff.rpow_const_of_ne
    (p := 1 / 4) (fun v => (L_pos (bracket_pos v).le).ne'))

/-- Analyticity of the velocity amplitude. -/
theorem B_bracket_contDiff : ContDiff ℝ ω (fun v : Vel => B (bracket v)) := by
  have h := L_bracket_contDiff.rpow_const_of_ne (p := 3 / 4)
    (fun v => (L_pos (bracket_pos v).le).ne')
  refine (contDiff_const (c := (1 : ℝ))).div ((bracket_contDiff.pow 2).mul h) ?_
  exact fun v => (mul_pos (pow_pos (bracket_pos v) 2)
    (Real.rpow_pos_of_pos (L_pos (bracket_pos v).le) _)).ne'

/-- Analyticity of the spatial localisation factor Φ. -/
theorem Phi_contDiff : ContDiff ℝ ω Phi := by
  have h : ContDiff ℝ ω (fun y : Vel => 1 + ‖y‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  exact (contDiff_const (c := (1 : ℝ))).div (h.pow 5) (fun y =>
    (show (0 : ℝ) < (1 + ‖y‖ ^ 2) ^ 5 by positivity).ne')

private theorem scaled_contDiff :
    ContDiff ℝ ω (fun z : Phase => D (bracket z.2) • z.1) :=
  (D_bracket_contDiff.comp contDiff_snd).smul contDiff_fst

/-- Joint analyticity of the profile in the moving coordinates (y,v). -/
theorem P_contDiff : ContDiff ℝ ω (fun z : Phase => P z.1 z.2) :=
  ((B_bracket_contDiff.comp contDiff_snd).mul (Phi_contDiff.comp scaled_contDiff)).mul
    ((contDiff_const.sub (bracket_contDiff.comp contDiff_fst)).exp)

/-- Analyticity of the local derivative scale ζ from §2. -/
theorem zeta_contDiff : ContDiff ℝ ω (fun z : Phase => zeta z.1 z.2) :=
  (D_bracket_contDiff.comp contDiff_snd).div (bracket_contDiff.comp scaled_contDiff)
    (fun _ => (bracket_pos _).ne')

/-- The weights pⱼ in (2.2) are analytic in (y,v) at fixed s. -/
theorem weight_contDiff (j : ℕ) (s : ℝ) :
    ContDiff ℝ ω (fun z : Phase => weight j s z.1 z.2) :=
  P_contDiff.mul ((contDiff_const.add ((contDiff_const (c := s)).mul zeta_contDiff)).pow j)

/-- Smoothness of the commuted weights in the phase variables. -/
theorem weight_smooth (j : ℕ) (s : ℝ) :
    ContDiff ℝ ∞ (fun z : Phase => weight j s z.1 z.2) :=
  (weight_contDiff j s).of_le (by simp)

/-- The initial datum (1.2) has no zero, including on the focusing ray. -/
theorem datum_pos {ε : ℝ} (hε : 0 < ε) (x v : Vel) : 0 < datum ε x v :=
  mul_pos hε (P_pos _ _)

/-- Theorem 1, real analyticity of the datum jointly in x and v. -/
theorem datum_analytic (ε : ℝ) :
    AnalyticOnNhd ℝ (fun z : Phase => datum ε z.1 z.2) Set.univ := by
  apply contDiff_omega_iff_analyticOnNhd.mp
  have h : ContDiff ℝ ω (fun z : Phase => (z.1 + z.2, z.2)) :=
    (contDiff_fst.add contDiff_snd).prodMk contDiff_snd
  exact (contDiff_const (c := ε)).mul (P_contDiff.comp h)

/-- The same analyticity holds jointly in (t,x,v) for free transport. -/
theorem free_analytic (ε : ℝ) :
    AnalyticOnNhd ℝ (fun z : ℝ × Phase => free ε z.1 z.2.1 z.2.2) Set.univ := by
  apply contDiff_omega_iff_analyticOnNhd.mp
  have ht : ContDiff ℝ ω (fun z : ℝ × Phase => z.1) := contDiff_fst
  have hx : ContDiff ℝ ω (fun z : ℝ × Phase => z.2.1) := contDiff_fst.comp contDiff_snd
  have hv : ContDiff ℝ ω (fun z : ℝ × Phase => z.2.2) := contDiff_snd.comp contDiff_snd
  exact (contDiff_const (c := ε)).mul (P_contDiff.comp
    ((hx.add ((contDiff_const.sub ht).smul hv)).prodMk hv))

/-- The peak value at fixed velocity is attained at x = −v. -/
theorem datum_spatial_max {ε : ℝ} (hε : 0 ≤ ε) (v : Vel) :
    IsGreatest (Set.range (fun x : Vel => datum ε x v)) (ε * B (bracket v)) := by
  refine ⟨⟨-v, by simp only [datum, neg_add_cancel, P_zero_left]⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact mul_le_mul_of_nonneg_left (P_le_B _ _) hε

end Landau
