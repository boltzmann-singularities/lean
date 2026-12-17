module

public import Boltzmann.Equation

/-!
# Geometry of Carleman's positivity argument

Section 5 (Regularity and positivity). A single interval of angular
mass away from zero gives a fixed expansion factor for every positive
velocity ball. Both outgoing velocities belong to the original ball
for a neighbourhood of partners about its centre.

Theorem 1 (`theo:main`). See `one_lt_stretch` and `partners_near_centre`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Filter Set Topology Metric
open scoped RealInnerProductSpace

/-- A left derivative at a minimum is nonpositive. The interval may end
at the point of contact, as happens at the last time in §5. -/
theorem deriv_nonpos_at_left_min {f : ℝ → ℝ} {a t b q : ℝ} (ht : a < t) (hb : t ≤ b)
    (hf : HasDerivWithinAt f q (Icc a b) t) (hm : ∀ r ∈ Ioo a t, f t ≤ f r) :
    q ≤ 0 := by
  have hs : 𝓝[<] t ≤ 𝓝[Icc a b \ {t}] t := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT ht]
    exact nhdsWithin_mono _ (fun _ h => ⟨⟨h.1.le, h.2.le.trans hb⟩, h.2.ne⟩)
  apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hf).mono_left hs)
  rw [← nhdsWithin_Ioo_eq_nhdsLT ht]
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hm r hr)) (sub_nonpos.mpr hr.2.le)

/-- Vanishing of a nonnegative solution forces a nonpositive source.
The two-sided derivative is never used. -/
theorem ClassicalAt.nonpos_at_zero {γ T t : ℝ} {μ : Measure ℝ} {f : Gas} {x v : Vel}
    (hf : ClassicalAt γ μ f T t x v) (ht : t ∈ Ioc 0 T)
    (hn : ∀ r ∈ Icc (0 : ℝ) T, ∀ y w, 0 ≤ f r y w) (hz : f t x v = 0) :
    Boltzmann.collision γ μ (f t x) (f t x) v ≤ 0 := by
  apply deriv_nonpos_at_left_min ht.1 ht.2 hf.transport
  intro r hr
  rw [sub_self, zero_smul, add_zero, hz]
  exact hn _ ⟨hr.1.le, hr.2.le.trans ht.2⟩ _ _

/-- Distances of the outgoing velocities from the incoming partner in
the half-angle chart. -/
theorem post_distances {v w ω : Vel} (hvw : v ≠ w)
    (hω : ‖ω‖ = 1 ∧ ⟪v - w, ω⟫ = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    let σ := scatter (NormedSpace.normalize (v - w)) ρ ω
    ‖postV v w σ - w‖ = ‖v - w‖ / stretch ρ ∧
    ‖postW v w σ - w‖ = ‖v - w‖ / stretch ρ * ρ := by
  let p := (NormedSpace.normalize (v - w), ω)
  let r := ‖v - w‖ / stretch ρ
  have hr := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hvw)) (stretch_pos ρ)
  have hp : p ∈ frames := by
    refine ⟨NormedSpace.norm_normalize (sub_ne_zero.mpr hvw), hω.1, ?_⟩
    change ⟪NormedSpace.normalize (v - w), ω⟫ = 0
    rw [NormedSpace.normalize, real_inner_smul_left, hω.2, mul_zero]
  have hgp : gainFrame ρ p ∈ frames := by
    apply mixFrame_mem _ hp
    rw [neg_sq, div_pow, neg_sq, inv_pow, stretch_sq]
    have : 0 < 1 + ρ ^ 2 := by positivity
    field_simp
  have hw : v - (stretch ρ * r) • p.1 = w := by
    change v - (stretch ρ * (‖v - w‖ / stretch ρ)) • NormedSpace.normalize (v - w) = w
    rw [mul_div_cancel₀ _ (stretch_pos ρ).ne', NormedSpace.norm_smul_normalize, sub_sub_cancel]
  have hout := post_gainFrame v ρ hr hp
  dsimp only at hout
  rw [hw] at hout
  let σ := scatter p.1 ρ p.2
  have hs : postV v w σ - w = v - postW v w σ ∧
      postW v w σ - w = v - postV v w σ := by
    simp only [postV, postW]
    constructor <;> module
  change ‖postV v w σ - w‖ = r ∧ ‖postW v w σ - w‖ = r * ρ
  rw [hs.1, hs.2]
  unfold σ
  rw [hout.1, hout.2, norm_sub_rev v (v + _), add_sub_cancel_left, norm_sub_rev v (v + _),
    add_sub_cancel_left, norm_smul, norm_smul, hgp.1, hgp.2.1,
    Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (mul_nonneg hr.le hρ), mul_one, mul_one]
  exact ⟨rfl, rfl⟩

/-- The geometric expansion factor is strictly larger than one. -/
theorem one_lt_stretch {a : ℝ} (ha : 0 < a) : 1 < stretch a := by
  unfold stretch
  exact (Real.lt_sqrt zero_le_one).mpr (by nlinarith [sq_pos_of_pos ha])

/-- An entire neighbourhood of partners sends each velocity inside the
enlarged open ball into two velocities inside the original ball. -/
theorem partners_near_centre {b v : Vel} {a R : ℝ} (ha : 0 < a) (hvb : v ≠ b)
    (hv : ‖v - b‖ < stretch a * R) :
    ∀ᶠ w in 𝓝 b, v ≠ w ∧ ∀ ρ ∈ Icc a 1, ∀ᵐ ω ∂azimuth (v - w),
      let σ := scatter (NormedSpace.normalize (v - w)) ρ ω
      ‖postV v w σ - b‖ < R ∧ ‖postW v w σ - b‖ < R := by
  have hcont : ContinuousAt (fun w => ‖v - w‖ / stretch a + ‖w - b‖) b := by fun_prop
  have hlt : ‖v - b‖ / stretch a + ‖b - b‖ < R := by
    rw [sub_self, norm_zero, add_zero]
    exact (div_lt_iff₀' (stretch_pos _)).mpr hv
  filter_upwards [eventually_ne_nhds hvb.symm, hcont.eventually_lt continuousAt_const hlt]
    with w hw h
  refine ⟨hw.symm, fun ρ hρ => ?_⟩
  have hρ' := ha.le.trans hρ.1
  have hdiv : ‖v - w‖ / stretch ρ ≤ ‖v - w‖ / stretch a :=
    div_le_div_of_nonneg_left (norm_nonneg _) (stretch_pos _) (Real.sqrt_le_sqrt
      (add_le_add_right (pow_le_pow_left₀ ha.le hρ.1 2) _))
  have hdiv' := (mul_le_of_le_one_right (div_nonneg (norm_nonneg (v - w)) (stretch_pos ρ).le)
    hρ.2).trans hdiv
  filter_upwards [ae_azimuth (v - w)] with ω hω
  obtain ⟨hu, hz⟩ := post_distances hw.symm hω hρ'
  exact ⟨lt_of_le_of_lt ((norm_sub_le_norm_sub_add_norm_sub _ w _).trans
    (add_le_add_left (hu.le.trans hdiv) _)) h,
    lt_of_le_of_lt ((norm_sub_le_norm_sub_add_norm_sub _ w _).trans
      (add_le_add_left (hz.le.trans hdiv') _)) h⟩

end Boltzmann
