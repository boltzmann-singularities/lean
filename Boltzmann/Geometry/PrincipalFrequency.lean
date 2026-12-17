module

public import Boltzmann.Construction.Dissipation
public import Boltzmann.Geometry.CutoffKinetic

/-!
# Fixed-regularisation frequency for the principal estimate

Section 4, Proposition 3 (`eq:principal`). At fixed n the gain
coefficient has the soft exponent min(γ,0). Its integral against the
partner density is bounded uniformly in x and v. The constant can depend
on n, as required for the correction proportional to the barrier gap.

Equation (4.7) (`eq:principal`). See `Principal.gainRate_le` and
`Principal.gainRate_integral`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Principal
open MeasureTheory Geometry Fixed Set

/-- The gain coefficient including the partner density. -/
def gainRate (a : ℝ → ℝ) (f : Vel → ℝ) (v : Vel) (u : Sample) : ℝ :=
  f (v + u.1) * gainFactor a ‖u.1‖ u.2.1

/-- The loss coefficient including the partner density. -/
def lossRate (a : ℝ → ℝ) (f : Vel → ℝ) (v : Vel) (u : Sample) : ℝ :=
  f (v + u.1) * a ‖u.1‖

/-- Gain dominates loss after the Jacobian is inserted. -/
theorem loss_le_gain {γ n : ℝ} (hγ : -3 < γ) (hn : 0 < n) {f : Vel → ℝ}
    (hf : ∀ z, 0 ≤ f z) (v : Vel) (u : Sample) :
    0 ≤ lossRate (radialApprox γ n) f v u ∧
      lossRate (radialApprox γ n) f v u ≤ gainRate (radialApprox γ n) f v u := by
  refine ⟨mul_nonneg (hf _) (radialApprox_nonneg γ hn (norm_nonneg _)),
    mul_le_mul_of_nonneg_left ?_ (hf _)⟩
  rw [gainFactor, mul_comm ‖u.1‖]
  exact radialApprox_le_dilation hγ hn (norm_nonneg _)
    (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _)))

/-- The sum of a local singularity and a translated velocity tail. -/
def frequencyMajorant (p θ : ℝ) (v h : Vel) : ℝ :=
  localKernel θ h + bracket (v + h) ^ (-p)


/-- Soft kinetic power bound, independent of the translation. -/
theorem frequencyMajorant_bound {p θ : ℝ} (hp : 0 ≤ p) (hθ : θ ≤ 0) (v h : Vel) :
    ‖h‖ ^ θ * bracket (v + h) ^ (-p) ≤ frequencyMajorant p θ v h := by
  have hu := bracket_pos (v + h)
  unfold frequencyMajorant
  rcases lt_or_ge ‖h‖ 1 with hr|hr
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [localKernel, indicator_of_mem (by simpa using hr)]
    exact mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (neg_nonpos.mpr hp))
  · apply le_add_of_nonneg_of_le (localKernel_nonneg _ _)
    exact mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hr hθ)

/-- Integrate the uniform majorant in all sample variables. -/
theorem frequencyMajorant_integral {p θ : ℝ} (hp : 3 < p) (hθ : -3 < θ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (v : Vel) :
    IntegralBound (fun u => frequencyMajorant p θ v u.1)
      ((μ.prod ballLaw).real univ * softCoeff p θ) (sampleLaw μ) := by
  have hi := integrable_localKernel hθ
  have hj := (integrable_bracket_rpow_neg hp).comp_add_left v
  refine ⟨(hi.add hj).comp_fst _, ?_⟩
  rw [sampleLaw, integral_fun_fst, smul_eq_mul, softCoeff, tailMass]
  unfold frequencyMajorant
  rw [integral_add hi hj, integral_add_left_eq_self
    (fun z : Vel => bracket z ^ (-p))]


/-- Fixed-n coefficient, including the full angular mass. -/
def frequencyCoeff (p θ J : ℝ) (μ : Measure ℝ) : ℝ :=
  2 * J * ((μ.prod ballLaw).real univ * softCoeff p θ)

/-- Nonnegativity of the fixed-n coefficient. -/
theorem frequencyCoeff_nonneg {J : ℝ} (hJ : 0 ≤ J) (p θ : ℝ) (μ : Measure ℝ) :
    0 ≤ frequencyCoeff p θ J μ := by
  have hs : 0 ≤ softCoeff p θ := add_nonneg
    (integral_nonneg (localKernel_nonneg _)) (tailMass_nonneg _)
  have hm := measureReal_nonneg (μ := μ.prod ballLaw) (s := univ)
  unfold frequencyCoeff
  positivity

/-- Absolute pointwise bound for the frequency integrand. -/
theorem gainRate_le {a : ℝ → ℝ} {p θ J C : ℝ} {f : Vel → ℝ}
    (hp : 0 ≤ p) (hθ : θ ≤ 0) (ha : RadialControl a θ J) (hf : Tail p C f)
    (v : Vel) {u : Sample} (hρ : u.2.1 ∈ Ioc (0 : ℝ) 1) :
    |gainRate a f v u| ≤ 2 * J * C * frequencyMajorant p θ v u.1 := by
  have hJ := ha.nonneg
  have hC := hf.nonneg
  have hu := bracket_pos (v + u.1)
  rw [gainRate, abs_mul]
  calc
    _ ≤ C * bracket (v + u.1) ^ (-p) * (2 * J * ‖u.1‖ ^ θ) :=
      mul_le_mul (hf.bound _) (ha.gain (norm_nonneg _) hρ) (abs_nonneg _) (by positivity)
    _ = 2 * J * C * (‖u.1‖ ^ θ * bracket (v + u.1) ^ (-p)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (frequencyMajorant_bound hp hθ _ _) (by positivity)


/-- The regularised gain frequency obeys a uniform bound in the velocity. -/
theorem gainRate_integral {a : ℝ → ℝ} {p θ J C : ℝ} {f : Vel → ℝ}
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1)
    (hp : 3 < p) (hl : -3 < θ) (hu : θ ≤ 0) (ha : RadialControl a θ J)
    (hf : Tail p C f) (hm : Measurable f) (v : Vel) :
    IntegralBound (gainRate a f v) (frequencyCoeff p θ J μ * C) (sampleLaw μ) := by
  have hJ := ha.nonneg
  have hC := hf.nonneg
  have h := (frequencyMajorant_integral hp hl μ v).const_mul
    (show 0 ≤ 2 * J * C by positivity)
  have hmeas : Measurable (gainRate a f v) := by
    have ha' := ha.measurable
    unfold gainRate gainFactor
    fun_prop
  have h₁ : ∀ᵐ u ∂sampleLaw μ,
      ‖gainRate a f v u‖ ≤ 2 * J * C * frequencyMajorant p θ v u.1 := by
    filter_upwards [Fixed.ae_angle hμ] with u hu'
    exact gainRate_le (by linarith) hu ha hf v hu'
  have hi := h.integrable.mono' hmeas.aestronglyMeasurable h₁
  refine ⟨hi, (integral_mono_ae hi h.integrable ?_).trans (h.le.trans_eq ?_)⟩
  · filter_upwards [h₁] with u h₂
    exact (le_abs_self _).trans h₂
  · unfold frequencyCoeff
    ring

end Boltzmann.Principal
