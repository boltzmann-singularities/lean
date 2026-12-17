module

public import Boltzmann.Data.Energy
public import Boltzmann.Uniqueness.Original
public import Boltzmann.Main

/-!
# The unweighted compression and the obstruction to a positive density bound

Section 1, “Previous results”, considers the Gaussian factor in (1.2)
(`eq:data`) by itself. The results below establish the elementary facts
used in those comparisons directly from the formula.

* `local_maxwellian` and `local_mass` describe the velocity slices away
  from the focus. The integral over all phase space is infinite by
  `total_mass`.
* `elastic_balance` gives pointwise cancellation in (1.1) (`eq:boltz`).
  Together with free transport it yields `classical` off the focus.
* `no_uniform_density` precludes any strictly positive spatially uniform
  lower bound on local mass for an integrable gas. In particular this
  applies at every time under the conservation law of Theorem 1(i)
  (`theo:main`).
-/

@[expose] public section
noncomputable section
namespace Boltzmann.KineticCompression

open MeasureTheory Set Filter
open scoped Real RealInnerProductSpace ENNReal Topology

/-- The unweighted Gaussian in the transported coordinate of (1.2). -/
def profile : Gas := fun t x v => Real.exp (-‖Y t x v‖ ^ 2)

/-- The Gaussian is strictly positive throughout phase space. -/
theorem positive (t : ℝ) (x v : Vel) : 0 < profile t x v := Real.exp_pos _

/-- The compression is constant on every free characteristic. -/
theorem transport (a t : ℝ) (x v : Vel) :
    profile a (x + (a - t) • v) v = profile t x v := by
  unfold profile Y
  rw [add_assoc, ← add_smul, show a - t + (1 - a) = 1 - t by ring]

/-- The transport derivative vanishes even at the focus. -/
theorem transport_derivative (t : ℝ) (x v : Vel) :
    HasDerivAt (fun a => profile a (x + (a - t) • v) v) 0 t :=
  (hasDerivAt_const t (profile t x v)).congr_of_eventuallyEq
    (Eventually.of_forall fun a => transport a t x v)

/-- The velocity Maxwellian at x has centre −x/(1−t) and positive
Gaussian coefficient (1−t)² when t differs from one. -/
theorem local_maxwellian {t : ℝ} (ht : t ≠ 1) (x : Vel) :
    0 < (1 - t) ^ 2 ∧ ∀ v : Vel, profile t x v =
      Real.exp (-(1 - t) ^ 2 * ‖v - (-((1 - t)⁻¹ • x))‖ ^ 2) := by
  have hu := sub_ne_zero.mpr ht.symm
  refine ⟨sq_pos_of_ne_zero hu, fun v => ?_⟩
  have hy : Y t x v = (1 - t) • (v - (-((1 - t)⁻¹ • x))) := by
    rw [Y, sub_neg_eq_add, smul_add, smul_smul, mul_inv_cancel₀ hu, one_smul, add_comm]
  rw [profile, hy, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_mul]

/-- The velocity integral is finite, independent of x and explicitly
proportional to the inverse cube of the distance to the focusing time. -/
theorem local_mass {t : ℝ} (ht : t ≠ 1) (x : Vel) :
    Integrable (profile t x) ∧ (∫ v, profile t x v) = π ^ (3 / 2 : ℝ) / |1 - t| ^ 3 := by
  refine ⟨(integrable_gaussian.comp_add_left x).comp_smul (sub_ne_zero.mpr ht.symm), ?_⟩
  unfold profile Y
  rw [Measure.integral_comp_smul volume (fun y : Vel => Real.exp (-‖x + y‖ ^ 2)) (1 - t),
    show Module.finrank ℝ Vel = 3 by simp [Vel], abs_inv, abs_pow, smul_eq_mul,
    integral_add_left_eq_self (fun y : Vel => Real.exp (-‖y‖ ^ 2)), integral_gaussian,
    div_eq_mul_inv _ (|1 - t| ^ 3), mul_comm]

/-- At the focus the profile is constant in velocity and the local
density is infinite at every position. -/
theorem local_mass_at_one (x : Vel) :
    (∫⁻ v, ENNReal.ofReal (profile 1 x v)) = ∞ := by
  simp only [profile, Y, sub_self, zero_smul, add_zero]
  rw [lintegral_const, measure_univ_of_isAddLeftInvariant,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']

/-- For each velocity the spatial integral has the same positive mass. -/
theorem spatial_mass (t : ℝ) (v : Vel) :
    (∫⁻ x, ENNReal.ofReal (profile t x v)) = ENNReal.ofReal (π ^ (3 / 2 : ℝ)) := by
  have hi : Integrable (fun x => profile t x v) :=
    integrable_gaussian.comp_add_right ((1 - t) • v)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => (positive t x v).le)]
  unfold profile Y
  rw [integral_add_right_eq_self (fun y : Vel => Real.exp (-‖y‖ ^ 2)), integral_gaussian]

/-- The total mass of the compression is infinite at every time.
The extended integral records divergence explicitly. -/
theorem total_mass (t : ℝ) :
    (∫⁻ z : Vel × Vel, ENNReal.ofReal (profile t z.1 z.2)) = ∞ := by
  have hm : Measurable (fun z : Vel × Vel => ENNReal.ofReal (profile t z.1 z.2)) := by
    unfold profile Y
    fun_prop
  rw [Measure.volume_eq_prod, lintegral_prod_symm' _ hm]
  simp_rw [spatial_mass]
  rw [lintegral_const, measure_univ_of_isAddLeftInvariant,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']

/-- Elastic collisions preserve the product of the two factors. This
is detailed balance for the gain and loss in (1.1). -/
theorem elastic_balance (t : ℝ) (x v w σ : Vel) (hσ : ‖σ‖ = 1) :
    profile t x (postW v w σ) * profile t x (postV v w σ) =
      profile t x w * profile t x v := by
  unfold profile Y
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  linarith only [shifted_energy x v w σ (1 - t) hσ]

/-- The full integrand of the scattering difference vanishes for every
admissible scattering frame, including at coincident velocities. -/
theorem scattering_balance (t : ℝ) (x v w : Vel) (ρ : ℝ) (ω : Vel)
    (hω : ‖ω‖ = 1 ∧ ⟪v - w, ω⟫ = 0) :
    let σ := scatter (NormedSpace.normalize (v - w)) ρ ω
    profile t x (postW v w σ) * profile t x (postV v w σ) -
      profile t x w * profile t x v = 0 := by
  by_cases hvw : v = w
  · subst w
    have h (σ : Vel) : postW v v σ = v ∧ postV v v σ = v := by
      simp only [postW, postV, sub_self, norm_zero, zero_smul]
      constructor <;> module
    simp only [(h _).1, (h _).2, sub_self]
  · exact sub_eq_zero.mpr (elastic_balance t x v w _ (norm_scatter
      (NormedSpace.norm_normalize (sub_ne_zero.mpr hvw)) hω.1
      (by rw [NormedSpace.normalize, real_inner_smul_left, hω.2, mul_zero]) ρ))

/-- Every angular truncation of the original scattering expression
vanishes, for any radial weight. -/
theorem scattering_zero (a : ℝ → ℝ) (μ : Measure ℝ) (t : ℝ) (x v : Vel) :
    scatteringIntegral a μ (profile t x) (profile t x) v = 0 := by
  unfold scatteringIntegral
  apply integral_eq_zero_of_ae
  filter_upwards with w
  apply mul_eq_zero_of_right
  apply integral_eq_zero_of_ae
  filter_upwards with ρ
  apply integral_eq_zero_of_ae
  filter_upwards [ae_azimuth (v - w)] with ω hω
  exact scattering_balance t x v w ρ ω hω

/-- The local Maxwellian is smooth in velocity. -/
theorem velocity_smooth (t : ℝ) (x : Vel) : ContDiff ℝ 2 (profile t x) := by
  have hY : ContDiff ℝ 2 (Y t x) := by unfold Y; fun_prop
  exact (hY.norm_sq ℝ).neg.exp

/-- Every fixed spatial slice away from the focus decays faster than any
inverse power in velocity. The coefficient can depend on x and t. -/
theorem velocity_tail {t b : ℝ} (ht : t ≠ 1) (hb : 0 ≤ b) (x : Vel) :
    ∃ A : ℝ, 0 < A ∧ ∀ v, |profile t x v| ≤ A * bracket v ^ (-b) := by
  let C := 1 + (1 + ‖x‖) / |1 - t|
  have hu := abs_pos.mpr (sub_ne_zero.mpr ht.symm)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨Real.exp ((1 + b ^ 2) / 2) * C ^ b, by positivity, fun v => ?_⟩
  have hv : |1 - t| * ‖v‖ ≤ bracket (Y t x v) + ‖x‖ := by
    rw [← Real.norm_eq_abs, ← norm_smul]
    refine le_trans ?_ (add_le_add_left (norm_le_bracket (Y t x v)) _)
    simpa [Y] using norm_sub_le (Y t x v) x
  have h₁ := one_le_bracket (Y t x v)
  have hv' : bracket v ≤ C * bracket (Y t x v) := by
    have hl : bracket v ≤ 1 + ‖v‖ := by simpa [bracket] using Geometry.bracket_add 0 v
    unfold C
    rw [add_mul, one_mul, div_mul_eq_mul_div]
    apply hl.trans
    refine add_le_add h₁ ((le_div_iff₀ hu).mpr ?_)
    nlinarith only [hv, mul_le_mul_of_nonneg_left h₁ (norm_nonneg x)]
  have hr := Real.rpow_le_rpow_of_nonpos (bracket_pos v) hv' (neg_nonpos.mpr hb)
  rw [Real.mul_rpow hC.le (bracket_pos _).le, Real.rpow_neg hC.le, ← div_eq_inv_mul] at hr
  have hY := (div_le_iff₀ (Real.rpow_pos_of_pos hC b)).mp hr
  rw [abs_of_pos (positive t x v), profile, mul_assoc]
  refine le_trans (Real.exp_le_exp.mpr ?_) ((gaussian_le_bracket_rpow_neg hb (Y t x v)).trans ?_)
  · linarith only [sq_nonneg ‖Y t x v‖]
  · exact mul_le_mul_of_nonneg_left (hY.trans_eq (mul_comm _ _)) (Real.exp_pos _).le

/-- At a fixed point it suffices to test the velocity profile against
the reference envelope W(0,0,v) with p = 6, which is ⟨v⟩^(-20). -/
private theorem polynomial_profile {t : ℝ} (ht : t ≠ 1) (x : Vel) :
    ∃ A : ℝ, Uniqueness.Profile 6 0 0 A (profile t x) := by
  obtain ⟨A, hA, h⟩ := velocity_tail ht (by norm_num : (0 : ℝ) ≤ 20) x
  refine ⟨A, hA.le, (velocity_smooth t x).continuous, fun v => ?_⟩
  have hw : W 6 0 0 v = bracket v ^ (-(20 : ℝ)) := by
    simp only [W, H, Y, sub_zero, one_smul, zero_add, ← Real.rpow_add (bracket_pos v)]
    norm_num [m]
  rw [hw]
  exact h v

/-- For either admissible angular law, every positive truncation has
absolutely integrable gain and loss away from the focus. The scattering
limit and the Carleman representation both vanish. -/
theorem collision_vanishes {γ s t : ℝ} {N : Bool} (A : AngularLaw s N)
    (hγ : -3 < γ) (hγ' : γ ≤ 1) (ht : t ≠ 1) (x v : Vel) :
    HasCollision γ A.μ (profile t x) v 0 ∧
      collision γ A.μ (profile t x) (profile t x) v = 0 := by
  obtain ⟨C, hC⟩ := polynomial_profile ht x
  have hp : Parameters 6 γ s N :=
    ⟨by norm_num, hγ, hγ', A.s_nonneg, A.s_lt, fun h => (A.cutoff h).1⟩
  have h := hC.hasCollision hp A (by norm_num) zero_ne_one (fun _ => velocity_smooth t x) v
  have hz : collision γ A.μ (profile t x) (profile t x) v = 0 := by
    apply tendsto_nhds_unique h.2
    simp only [scattering_zero]
    exact tendsto_const_nhds
  exact ⟨hz ▸ h, hz⟩

/-- Away from time one the unweighted compression solves the classical
Boltzmann equation at each point of the slab. -/
theorem classical {γ s t : ℝ} {N : Bool} (A : AngularLaw s N)
    (hγ : -3 < γ) (hγ' : γ ≤ 1) (ht : t ≠ 1) (x v : Vel) :
    ClassicalAt γ A.μ profile 2 t x v := by
  obtain ⟨h, hz⟩ := collision_vanishes A hγ hγ' ht x v
  constructor
  · rw [hz]
    exact h
  · rw [hz]
    exact (transport_derivative t x v).hasDerivWithinAt

/-- Every positive density threshold is missed on a set of infinite
spatial measure for a gas of finite mass. The bound holds for signed
integrable profiles as well. -/
theorem density_sublevel_infinite {g : Vel → Vel → ℝ}
    (hg : Integrable (fun z : Vel × Vel => g z.1 z.2)) {c : ℝ} (hc : 0 < c) :
    volume {x | (∫ v, g x v) < c} = ∞ := by
  rw [Measure.volume_eq_prod] at hg
  by_contra h
  have hu := measure_union_lt_top (lt_top_iff_ne_top.mpr h)
    (hg.integral_prod_left.measure_ge_lt_top hc)
  have hf : volume (univ : Set Vel) < ∞ :=
    lt_of_le_of_lt (measure_mono (fun x _ => lt_or_ge (∫ v, g x v) c)) hu
  rw [measure_univ_of_isAddLeftInvariant] at hf
  exact lt_irrefl _ hf

/-- A strictly positive lower bound on the local mass density, even
almost everywhere, is impossible at finite total mass on the whole space. -/
theorem no_uniform_density {g : Vel → Vel → ℝ}
    (hg : Integrable (fun z : Vel × Vel => g z.1 z.2)) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ᵐ x, c ≤ ∫ v, g x v := by
  rintro ⟨c, hc, h⟩
  have hz : volume {x | (∫ v, g x v) < c} = 0 := by
    simpa only [not_le] using ae_iff.mp h
  rw [density_sublevel_infinite hg hc] at hz
  exact ENNReal.top_ne_zero hz

/-- The mass assertion of Theorem 1(i) excludes a uniform positive
density lower bound at each time, including at the focus. -/
theorem conservative_density {f : Gas} (hf : Conservative f)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ᵐ x, c ≤ ∫ v, f t x v :=
  no_uniform_density (g := f t) (by simpa only [one_mul] using (hf.mass t ht).1)

end Boltzmann.KineticCompression
