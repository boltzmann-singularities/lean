module

public import BoltzmannSoft.Characteristics.BoundedAngle
public import BoltzmannSoft.Collision.ImpactLaw
public import BoltzmannSoft.Collision.Symmetrisation

/-!
# Angular density in the impact representation

Section 1.3, comparison with Chen, Shen and Zhang, for `eq:be` (1.1).
With the normalised uniform measure on impact directions, the coefficient
is twice the absolute incoming cosine times b evaluated at the outgoing
cosine. Theorems `impactAngularWeight_le` and `impactAngularWeight_ae_le`
give the required bound for bounded or essentially bounded original laws.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannSoft

/-- Angular cutoff in the impact representation using normalised surface area. -/
def impactAngularWeight (k : Kernel) (u : Vel) (ω : Dir) : ℝ :=
  2 * |⟪‖u‖⁻¹ • u,ω.val⟫| * k.b (impactCosine ⟪‖u‖⁻¹ • u,ω.val⟫)

/-- The transformed angular coefficient is nonnegative. -/
theorem impactAngularWeight_nonneg (k : Kernel) (u : Vel) (ω : Dir) :
    0 ≤ impactAngularWeight k u ω :=
  mul_nonneg (by positivity) (k.b_nonneg _)

/-- The transformed angular coefficient is jointly Borel measurable. -/
theorem measurable_impactAngularWeight (k : Kernel) :
    Measurable (fun z : CollisionSpace => impactAngularWeight k z.1 z.2) := by
  unfold impactAngularWeight impactCosine
  exact Measurable.mul (by fun_prop) (k.b_measurable.comp (by fun_prop))

/-- The coefficient in impact variables has total mass one for every
nonzero relative velocity. -/
theorem integral_impactAngularWeight (k : Kernel) {u : Vel} (hu : u ≠ 0) :
    (∫ ω, impactAngularWeight k u ω ∂scattering) = 1 := by
  let e := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := relative_direction_norm hu
  have h := integral_impact_direction he (F := fun x => k.b ⟪e,x⟫)
    (k.b_measurable.comp (by fun_prop))
  simp only [impactDirection_cosine he] at h
  exact h.trans (integral_angularWeight k hu)

/-- A pointwise bound on the original angular density gives the
absolute-cosine factor in the impact variable. -/
theorem impactAngularWeight_le (k : Kernel) {K : ℝ}
    (hb : ∀ c ∈ Icc (-1) 1, k.angular.density c ≤ K) (u : Vel) (ω : Dir) :
    impactAngularWeight k u ω ≤ 2*K * |⟪‖u‖⁻¹ • u,ω.val⟫| := by
  by_cases hu : u = 0
  · simp [hu,impactAngularWeight]
  let e := ‖u‖⁻¹ • u
  let c := impactCosine ⟪e,ω.val⟫
  have he : ‖e‖ = 1 := relative_direction_norm hu
  have hc : |c| ≤ 1 := by
    unfold c
    rw [← impactDirection_cosine he]
    exact (abs_real_inner_le_norm _ _).trans_eq
      (by rw [impactDirection_norm,he,one_mul])
  have hp := abs_le.mp hc
  have hn := abs_le.mp (show |-c| ≤ 1 by rw [abs_neg]; exact hc)
  have h : k.b c ≤ K := by unfold Kernel.b; linarith only [hb c hp,hb (-c) hn]
  exact (mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ 2 * |⟪e,ω.val⟫|)).trans_eq (mul_right_comm ..)

/-- The impact coefficient satisfies the same estimate almost everywhere
when the original angular density is only essentially bounded. -/
theorem impactAngularWeight_ae_le (k : Kernel) {K : ℝ}
    (hb : ∀ᵐ c ∂volume.restrict (Icc (-1) 1), k.angular.density c ≤ K) (u : Vel) :
    ∀ᵐ ω ∂scattering, impactAngularWeight k u ω ≤ 2*K * |⟪‖u‖⁻¹ • u,ω.val⟫| := by
  by_cases hu : u = 0
  · exact Eventually.of_forall fun ω => by simp [hu,impactAngularWeight]
  let e := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := relative_direction_norm hu
  have ht : ∀ᵐ c ∂scattering.map (fun σ : Dir => ⟪e,σ.val⟫), k.b c ≤ K := by
    rw [scattering_cosine_law he,Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact Measure.ae_smul_measure (Kernel.b_ae_le hb) _
  have hh : ∀ᵐ x ∂scattering.map (fun σ : Dir => σ.val), k.b ⟪e,x⟫ ≤ K := by
    refine (ae_map_iff measurable_subtype_coe.aemeasurable ?_).mpr (ae_of_ae_map (by fun_prop) ht)
    exact measurableSet_le (k.b_measurable.comp (by fun_prop)) measurable_const
  rw [← impact_direction_law he] at hh
  have hw := ae_of_ae_map (impactDirection_measurable e).aemeasurable hh
  rw [ae_withDensity_iff (impactJacobian_measurable e)] at hw
  filter_upwards [hw] with ω hω
  by_cases h : ⟪e,ω.val⟫ = 0
  · simp only [impactAngularWeight,show ⟪‖u‖⁻¹ • u,ω.val⟫ = 0 from h,abs_zero,mul_zero,
      zero_mul,le_refl]
  have hj : impactJacobian e ω ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (abs_pos.mpr h))).ne'
  have h₀ := hω hj
  rw [impactDirection_cosine he] at h₀
  exact (mul_le_mul_of_nonneg_left h₀ (by positivity :
    0 ≤ 2 * |⟪e,ω.val⟫|)).trans_eq (mul_right_comm ..)

end BoltzmannSoft
