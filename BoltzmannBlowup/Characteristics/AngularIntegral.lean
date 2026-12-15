module

public import BoltzmannBlowup.Characteristics.AngularWeight
public import BoltzmannBlowup.Collision.Operator
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The uniform and restricted integrals in (2.4)

The estimate for a general partner set covers the unrestricted integral
and also the first region in (2.8). The diagonal v = w is null in both.

§2.2, `eq:angular` (2.4). Main declarations `angular_integral_on`, `angular_integral` and
`angular_integral_small`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Set Filter

namespace BoltzmannBlowup

/-- Nonnegativity of the weighted angular kernel in the full range. -/
theorem angularWeight_nonneg (k : Kernel) (v w : Vel) (σ : sphere (0 : Vel) 1) :
    0 ≤ angularWeight k v w σ :=
  div_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (mul_nonneg (profile_pos k _).le (profile_pos k _).le)) (profile_pos k v).le

/-- Integrate the two majorants on any set of partner velocities. -/
theorem angular_integral_on (k : Kernel) (v : Vel) (s : Set Vel) :
    Integrable (fun z : CollisionSpace => angularWeight k v z.1 z.2)
      ((volume.restrict s).prod scattering) ∧
    (∫ z : CollisionSpace, angularWeight k v z.1 z.2 ∂(volume.restrict s).prod scattering) ≤
      3 * ((∫ w in s, softPartner v w) + ∫ w in s, hardPartner v w) := by
  let μ := volume.restrict s
  let F : CollisionSpace → ℝ := fun z => angularWeight k v z.1 z.2
  have hm : Measurable F := by
    unfold F angularWeight profile bracket postV postW
    fun_prop
  have hm' : AEStronglyMeasurable F (μ.prod scattering) := hm.aestronglyMeasurable
  have ha : Integrable (softPartner v) μ := (soft_partner_integral v).1.integrableOn
  have hb : Integrable (hardPartner v) μ := (hard_partner_integral v).1.integrableOn
  have hc := (ha.add hb).const_mul (3 : ℝ)
  have he : ∀ᵐ w ∂μ, w ≠ v := ae_restrict_of_ae (volume.ae_ne v)
  have hn (z : CollisionSpace) : 0 ≤ F z := angularWeight_nonneg k v z.1 z.2
  have hi : Integrable F (μ.prod scattering) := by
    refine (integrable_prod_iff hm').mpr ⟨he.mono fun w hw => (angularWeight_bound k v w hw).1,
      hc.mono' hm'.norm.integral_prod_right' ?_⟩
    filter_upwards [he] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hf (z : CollisionSpace) : ‖F z‖ = F z := by rw [Real.norm_eq_abs, abs_of_nonneg (hn z)]
    simp only [hf]
    exact (angularWeight_bound k v w hw).2
  refine ⟨hi, ?_⟩
  change (∫ z, F z ∂μ.prod scattering) ≤ 3 * ((∫ w, softPartner v w ∂μ) + ∫ w, hardPartner v w ∂μ)
  rw [integral_prod F hi, ← integral_add ha hb, ← integral_const_mul]
  exact integral_mono_ae hi.integral_prod_left hc (he.mono fun w hw =>
    (angularWeight_bound k v w hw).2)

/-- The full bound (2.4), uniform over all γ and all incoming velocities. -/
theorem angular_integral (k : Kernel) (v : Vel) :
    Integrable (fun z : CollisionSpace => angularWeight k v z.1 z.2) collisionMeasure ∧
    (∫ z : CollisionSpace, angularWeight k v z.1 z.2 ∂collisionMeasure) ≤ 2048 := by
  have h := angular_integral_on k v univ
  rw [Measure.restrict_univ] at h
  refine ⟨h.1, h.2.trans ?_⟩
  have hπ := Real.pi_le_four
  have hπ₂ := pow_le_pow_left₀ Real.pi_pos.le hπ 2
  linarith only [(soft_partner_integral v).2, (hard_partner_integral v).2, hπ, hπ₂]

/-- Small partner velocities in the first part of the remainder estimate. -/
theorem angular_integral_small (k : Kernel) {v : Vel} (hv : 2 ≤ bracket v)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) :
    (∫ z : CollisionSpace, angularWeight k v z.1 z.2
      ∂(volume.restrict (ball (0 : Vel) (δ * bracket v))).prod scattering) ≤
        320 * δ ^ 2 := by
  refine (angular_integral_on k v _).2.trans ?_
  have hπ := Real.pi_le_four
  have hπ₂ := pow_le_pow_left₀ Real.pi_pos.le hπ 2
  have hδ₃ : δ ^ 3 ≤ δ ^ 2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) (by linarith)
  have h₃ := mul_le_mul hπ hδ₃ (pow_nonneg hδ.le _) (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_right hπ₂ (sq_nonneg δ)
  linarith only [soft_partner_small hv hδ hδ', hard_partner_small v hδ, h₃, h₂]

end BoltzmannBlowup
