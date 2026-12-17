module

public import Boltzmann.MainTheorem
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Hard spheres with a logarithmically singular third time derivative

We apply Theorem 1 (`theo:main`, (1.1)–(1.4)) and §6 to the hard sphere
kernel with velocity factor |v − v*| and constant folded cross section one.
This corresponds to taking the constant one half on the full sphere
before folding. Azimuth has probability mass one in the collision operator,
so the angle density on (0, π/2] includes the factor 2π.

* `law` is this cutoff law. `folded_eq_one` recovers the cross section,
  and `mass` gives its total angular mass.
* `focusing` gives a family from analytic data of exponent six. The
  solution is classical at time one and has two continuous time derivatives.
  The negative third derivative grows like ε² log(1/u) at time 1 − u.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.HardSpheres

open MeasureTheory Set Filter
open scoped Real RealInnerProductSpace Topology ENNReal

/-- Angular density with respect to dθ after integrating over the azimuth. -/
def density (θ : ℝ) : ℝ := 2 * π * Real.sin θ

/-- Every physical angle has strictly positive density. -/
theorem density_pos {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) (π / 2)) : 0 < density θ :=
  mul_pos (mul_pos two_pos Real.pi_pos)
    (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]))

/-- Integrating the density over the folded hemisphere gives its area. -/
theorem density_integral :
    (∫⁻ θ in Ioc (0 : ℝ) (π / 2), ENNReal.ofReal (density θ)) = ENNReal.ofReal (2 * π) := by
  have hc : Continuous density := by unfold density; fun_prop
  have hi : IntegrableOn density (Ioc 0 (π / 2)) :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h0 : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) (π / 2))] density := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact (density_pos hθ).le
  rw [← ofReal_integral_eq_lintegral_ofReal hi h0]
  unfold density
  rw [integral_const_mul, ← intervalIntegral.integral_of_le (by positivity : 0 ≤ π / 2),
    integral_sin, Real.cos_zero, Real.cos_pi_div_two, sub_zero, mul_one]

/-- Hard sphere angular law in the normalization of (1.1). -/
def law : AngularLaw 0 false where
  β := density
  measurable := by unfold density; fun_prop
  nonneg _ h := (density_pos h).le
  s_nonneg := le_rfl
  s_lt := zero_lt_one
  noncutoff h := by contradiction
  cutoff _ := by
    refine ⟨rfl, ?_⟩
    rw [AngularCutoff, density_integral]
    exact ⟨ENNReal.ofReal_pos.mpr (by positivity), ENNReal.ofReal_lt_top⟩

/-- In terms of the cosine variable the folded cross section is constant one. -/
theorem folded_eq_one {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) (π / 2)) :
    law.folded (Real.cos θ) = 1 := by
  apply mul_left_cancel₀ (density_pos hθ).ne'
  rw [mul_one]
  calc
    _ = 2 * π * law.folded (Real.cos θ) * Real.sin θ := mul_right_comm _ _ _
    _ = density θ := law.folded_eq hθ

/-- The half-angle change of variables preserves the mass 2π. -/
theorem mass : law.μ univ = ENNReal.ofReal (2 * π) :=
  law.μ_univ.trans density_integral

/-- The collision law has nonzero mass. -/
theorem mass_pos : 0 < law.μ univ := by
  rw [mass]
  exact ENNReal.ofReal_pos.mpr (by positivity)

/-- Exponent six satisfies the numerical hypotheses for hard spheres. -/
theorem parameters : Parameters 6 1 0 false := by
  constructor <;> norm_num

/-- The regularity index for these data is two. -/
theorem k_eq_two : k 6 1 0 = 2 := by
  norm_num [k, d]

/-- The power exponent vanishes at this integral regularity threshold. -/
theorem alpha_eq_zero : alpha 6 1 0 = 0 := by
  norm_num [alpha, k_eq_two, d]

/-- The singularity in (1.4) has a single logarithm. -/
theorem rate_eq_log (u : ℝ) : rate (alpha 6 1 0) (nu false 0) u = Real.log (1 / u) := by
  simp [alpha_eq_zero, nu, rate]

/-- Formula (1.2) with the tilt and exponents evaluated. -/
theorem datum_eq (ε : ℝ) (x v : Vel) :
    datum 6 ε x v = ε * bracket v ^ (-(6 : ℝ)) *
      Real.exp (-‖x + v‖ ^ 2 - 8 * ⟪v, x + v⟫ / bracket v) := by
  have ht : tilt 6 = 8 := by
    norm_num [tilt]
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  simp only [datum, free, Y, sub_zero, one_smul, ht]

variable {ε δ c C : ℝ} {A : ℕ → ℝ} {f : Gas}

/-- Strict positivity of the conserved gas mass, even at time one. -/
theorem gas_mass_pos (hf : FocusingSolution 6 1 0 law ε δ c C A f)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) : 0 < moment (fun _ => 1) f t := by
  rw [(hf.conservative.mass t ht).2]
  have hi := (hf.conservative.mass 0 (by norm_num)).1
  have hp (z : Vel × Vel) : 0 < (1 : ℝ) * f 0 z.1 z.2 :=
    mul_pos one_pos (hf.positive 0 (by norm_num) zero_ne_one _ _)
  refine (integral_pos_iff_support_of_nonneg (fun z => (hp z).le) hi).mpr ?_
  rw [Function.support_eq_univ (fun z => (hp z).ne')]
  exact Measure.measure_univ_pos.mpr (NeZero.ne _)

/-- Two-sided estimate (1.4) uniform over the entire phase ball. -/
theorem logarithmic (hf : FocusingSolution 6 1 0 law ε δ c C A f) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ x v : Vel, ‖x‖ + ‖v‖ ≤ δ →
      c * ε ^ 2 * Real.log (1 / u) ≤ -iteratedDeriv 3 (fun t => f t x v) (1 - u) ∧
      -iteratedDeriv 3 (fun t => f t x v) (1 - u) ≤ C * ε ^ 2 * Real.log (1 / u) := by
  simpa only [Blowup, k_eq_two, rate_eq_log, timeD] using hf.blowup

/-- The third time derivative tends to minus infinity as time approaches one from below. -/
theorem tendsto_third (hf : FocusingSolution 6 1 0 law ε δ c C A f)
    (hc : 0 < c) (hε : 0 < ε) (x v : Vel) (hx : ‖x‖ + ‖v‖ ≤ δ) :
    Tendsto (iteratedDeriv 3 (fun t => f t x v)) (𝓝[<] (1 : ℝ)) atBot := by
  have hl : Tendsto (fun u : ℝ => -iteratedDeriv 3 (fun t => f t x v) (1 - u))
      (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_
      (tendsto_log_one_div_nhdsGT_zero.const_mul_atTop (by positivity : 0 < c * ε ^ 2))
    filter_upwards [logarithmic hf] with u hu
    exact (hu x v hx).1
  have ht : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun t : ℝ => 1 - t) := continuous_const.sub continuous_id
      simpa [ContinuousWithinAt] using hcont.continuousWithinAt (s := Iio 1) (x := 1)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr ht
  rw [← tendsto_neg_atTop_iff]
  simpa only [Function.comp_def, sub_sub_cancel] using hl.comp ht

private theorem slope_tendsto_atBot {g : ℝ → ℝ} (hg : ContinuousAt g 1)
    (hd : Tendsto (deriv g) (𝓝[<] 1) atBot) :
    Tendsto (slope g 1) (𝓝[<] 1) atBot := by
  refine tendsto_atBot.mpr fun b => ?_
  obtain ⟨a, ha, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (hd.eventually (eventually_lt_atBot (min 0 b)))
  have hdiff (y : ℝ) (hy : y ∈ Ioo a 1) : DifferentiableAt ℝ g y :=
    differentiableAt_of_deriv_ne_zero ((lt_min_iff.mp (hsub hy)).1.ne)
  filter_upwards [Ioo_mem_nhdsLT (show a < 1 from ha)] with t ht
  have hcont : ContinuousOn g (Icc t 1) := by
    intro y hy
    rcases hy.2.eq_or_lt with h | h
    · subst y
      exact hg.continuousWithinAt
    · exact (hdiff y ⟨ht.1.trans_le hy.1, h⟩).continuousAt.continuousWithinAt
  have hd' : DifferentiableOn ℝ g (Ioo t 1) :=
    fun y hy => (hdiff y ⟨ht.1.trans hy.1, hy.2⟩).differentiableWithinAt
  obtain ⟨y, hy, heq⟩ := exists_deriv_eq_slope' g ht.2 hcont hd'
  rw [slope_comm, ← heq]
  exact (lt_min_iff.mp (hsub ⟨ht.1.trans hy.1, hy.2⟩)).2.le

/-- The left difference quotients of the second derivative diverge at time one.
This uses the mean value theorem on intervals ending at the focus. -/
theorem tendsto_second_slope (hf : FocusingSolution 6 1 0 law ε δ c C A f)
    (hc : 0 < c) (hε : 0 < ε) (x v : Vel) (hx : ‖x‖ + ‖v‖ ≤ δ) :
    Tendsto (slope (iteratedDeriv 2 (fun t => f t x v)) 1) (𝓝[<] 1) atBot := by
  apply slope_tendsto_atBot
  · have hreg : PhaseRegular 2 f := k_eq_two ▸ hf.regular
    have h := (hreg.time x v).contDiffAt
      (Icc_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num))
    rw [iteratedDeriv_eq_equiv_comp]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 2) ℝ).symm.continuous.continuousAt.comp
      (h.continuousAt_iteratedFDeriv le_rfl)
  · rw [← iteratedDeriv_succ]
    exact tendsto_third hf hc hε x v hx

/-- No finite left third derivative exists at the focus. -/
theorem no_left_third (hf : FocusingSolution 6 1 0 law ε δ c C A f)
    (hc : 0 < c) (hε : 0 < ε) (x v : Vel) (hx : ‖x‖ + ‖v‖ ≤ δ) :
    ¬ DifferentiableWithinAt ℝ (iteratedDeriv 2 (fun t => f t x v)) (Iic 1) 1 := by
  intro h
  have hs := hasDerivWithinAt_iff_tendsto_slope.mp h.hasDerivWithinAt
  rw [Iic_sdiff_right] at hs
  exact not_tendsto_nhds_of_tendsto_atBot (tendsto_second_slope hf hc hε x v hx) _ hs

/-- Hard sphere case of Theorem 1, including uniqueness in the class of §6.
The family has positive conserved mass. On a common ball the third time
derivative diverges logarithmically from the left and the second time
derivative has no finite left derivative at one. -/
theorem focusing :
    ∃ ε₀ δ c C : ℝ, ∃ A : ℕ → ℝ, ∃ F : ℝ → Gas,
      0 < ε₀ ∧ 0 < δ ∧ 0 < c ∧ 0 < C ∧ (∀ j, 0 < A j) ∧
      ∀ ε ∈ Ioc (0 : ℝ) ε₀,
        AnalyticData 6 ε ∧ Solves 1 law.μ (datum 6 ε) (F ε) ∧
        UniqueSolution 6 1 law.μ false (datum 6 ε) (F ε) ∧
        (∀ t ∈ Icc (0 : ℝ) 2, t ≠ 1 → ∀ x v, 0 < F ε t x v) ∧
        SmoothOffFocus (F ε) ∧ (∀ x v, ClassicalAt 1 law.μ (F ε) 2 1 x v) ∧
        Conservative (F ε) ∧ (∀ t ∈ Icc (0 : ℝ) 2, 0 < moment (fun _ => 1) (F ε) t) ∧
        IntegralEstimates (F ε) ∧ DensityEstimates (F ε) ∧
        PhaseRegular 2 (F ε) ∧ Approximation 6 ε 2 A (F ε) (free 6 ε) ∧
        (∀ a : ℝ, 0 ≤ a → ContinuousSobolev a (F ε)) ∧
        (∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ x v : Vel, ‖x‖ + ‖v‖ ≤ δ →
          c * ε ^ 2 * Real.log (1 / u) ≤ -iteratedDeriv 3 (fun t => F ε t x v) (1 - u) ∧
          -iteratedDeriv 3 (fun t => F ε t x v) (1 - u) ≤ C * ε ^ 2 * Real.log (1 / u)) ∧
        (∀ x v : Vel, ‖x‖ + ‖v‖ ≤ δ →
          Tendsto (iteratedDeriv 3 (fun t => F ε t x v)) (𝓝[<] 1) atBot ∧
          ¬ DifferentiableWithinAt ℝ (iteratedDeriv 2 (fun t => F ε t x v)) (Iic 1) 1) := by
  obtain ⟨ε₀, δ, c, C, A, hε₀, hδ, hc, hC, hA, h⟩ := focusingWithUniqueness_holds parameters law
  choose! F hF using fun ε hε => (h ε hε).2
  refine ⟨ε₀, δ, c, C, A, F, hε₀, hδ, hc, hC, hA, fun ε hε => ?_⟩
  obtain ⟨hf, hu⟩ := hF ε hε
  exact ⟨(h ε hε).1, hf.solves, hu.unique, hf.positive, hf.smooth,
    hu.through (by rw [k_eq_two]; decide), hf.conservative, gas_mass_pos hf,
    hf.integrals, hu.densities, k_eq_two ▸ hf.regular, k_eq_two ▸ hf.approximation,
    hf.sobolev, logarithmic hf, fun x v hx =>
      ⟨tendsto_third hf hc hε.1 x v hx, no_left_third hf hc hε.1 x v hx⟩⟩

end Boltzmann.HardSpheres
