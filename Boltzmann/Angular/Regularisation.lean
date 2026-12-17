module

public import Boltzmann.Angular.Integral

/-!
# The angular regularisation

Section 4 uses a density multiplier that makes the total mass finite while
preserving an upper bound by the original law. `AngularLaw.μn_eq` identifies
the new density, `AngularLaw.μn_le` is domination, and
`AngularLaw.small` is the angular gain in `eq:small` (4.5).
-/

@[expose] public section
noncomputable section
namespace Boltzmann.AngularLaw

open MeasureTheory Set Filter
open scoped ENNReal

variable {s : ℝ} {N : Bool} (L : AngularLaw s N) (A : AngularLaw s true)

/-- The regularising multiplier is measurable. -/
theorem measurable_damping (s : ℝ) (n : ℕ) : Measurable (damping s n) := by
  unfold damping
  fun_prop

/-- The multiplier is nonnegative on nonnegative radii. -/
theorem damping_nonneg (s : ℝ) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ damping s n r :=
  le_min zero_le_one (Real.rpow_nonneg (by positivity) _)

/-- No regularised law has more mass than the limiting one on any set. -/
theorem μn_le (n : ℕ) : L.μn n ≤ L.μ := by
  unfold μn
  split
  · refine le_trans (withDensity_mono (g := 1) ?_) withDensity_one.le
    exact Eventually.of_forall fun r => ENNReal.ofReal_le_one.mpr (min_le_left _ _)
  · exact le_rfl

/-- The regularised measure is concentrated on the physical interval. -/
theorem ae_mem_n (n : ℕ) : ∀ᵐ r ∂L.μn n, r ∈ Ioc (0 : ℝ) 1 :=
  (Measure.absolutelyContinuous_of_le (L.μn_le n)).ae_le L.ae_mem

/-- Density with respect to dρ in the regularised non-cutoff case. -/
def densityN (n : ℕ) (r : ℝ) : ℝ := A.density r * damping s n r

/-- The regularised density is measurable. -/
theorem measurable_densityN (n : ℕ) : Measurable (A.densityN n) :=
  A.measurable_density.mul (measurable_damping _ _)

/-- Non-negativity of the regularised density on physical angles. -/
theorem densityN_nonneg (n : ℕ) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) : 0 ≤ A.densityN n r :=
  mul_nonneg (A.density_nonneg hr) (damping_nonneg s n hr.1.le)

/-- The regularised measure for (N) has density `densityN`. -/
theorem μn_eq (n : ℕ) : A.μn n =
    (volume.restrict (Ioc (0 : ℝ) 1)).withDensity (fun r => ENNReal.ofReal (A.densityN n r)) := by
  rw [μn, ite_eq_left rfl, A.μ_eq, ← withDensity_mul _
    A.measurable_density.ennreal_ofReal (measurable_damping s n).ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [densityN, ENNReal.ofReal_mul (A.density_nonneg hr)]
  rfl

/-- At fixed regularisation the density is essentially bounded on the
entire half-angle interval. -/
theorem densityN_bounded (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) 1), A.densityN n r ≤ K := by
  obtain ⟨C, hC, h⟩ := A.density_upper (le_refl s)
  refine ⟨C * (n : ℝ) ^ (1 + 2 * s), by positivity, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc, h] with r hr hd
  unfold densityN
  refine (mul_le_mul hd (min_le_right _ _) (damping_nonneg s n hr.1.le)
    (mul_nonneg hC.le (Real.rpow_nonneg hr.1.le _))).trans ?_
  rw [Real.mul_rpow (Nat.cast_nonneg n) hr.1.le,
    mul_mul_mul_comm, ← Real.rpow_add hr.1,
    show -1 - 2 * s + (1 + 2 * s) = 0 by ring, Real.rpow_zero, mul_one]

/-- Every regularisation is a finite measure. This includes (C), for which
the regularisation leaves the measure unchanged. -/
instance (n : ℕ) : IsFiniteMeasure (L.μn n) := by
  cases N with
  | false =>
    rw [μn, ite_eq_right Bool.false_ne_true]
    infer_instance
  | true =>
    rw [L.μn_eq]
    obtain ⟨K, _, h⟩ := L.densityN_bounded n
    have hp : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] L.densityN n :=
      (ae_restrict_mem measurableSet_Ioc).mono (fun _ hr => L.densityN_nonneg n hr)
    have hint : IntegrableOn (L.densityN n) (Ioc (0 : ℝ) 1) := by
      apply (integrable_const K).mono' (L.measurable_densityN n).aestronglyMeasurable
      filter_upwards [h, hp] with r hr hpos
      rw [Real.norm_eq_abs, abs_of_nonneg hpos]
      exact hr
    apply isFiniteMeasure_withDensity
    rw [← ofReal_integral_eq_lintegral_ofReal hint hp]
    exact ENNReal.ofReal_ne_top


/-- Rescaling identity for the quadratic part of the Taylor remainder. -/
theorem quadratic_scale {σ a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (C : ℝ) :
    a ^ 2 * (C * (δ / a) ^ (2 - 2 * σ)) = C * δ ^ (2 - 2 * σ) * a ^ (2 * σ) := by
  rw [Real.div_rpow hδ.le ha.le, Real.rpow_sub ha, Real.rpow_two]
  field_simp

/-- Small-angle cancellation estimate `eq:small`, with a = r/L.
Taking μ to be either the full law or any regularisation gives the same constant. -/
theorem small {σ : ℝ} (hσ : s ≤ σ) (hσ' : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Measure ℝ}, μ ≤ A.μ →
      ∀ {a δ : ℝ}, 0 ≤ a → 0 < δ → ∀ D : Set ℝ, (∀ ρ ∈ D, 0 < ρ ∧ a * ρ ≤ δ) →
        (∫ ρ in D, (a * ρ) ^ 2 ∂μ) ≤ C * δ ^ (2 - 2 * σ) * a ^ (2 * σ) := by
  obtain ⟨C, hC, h⟩ := A.quadratic_moment hσ hσ'
  refine ⟨C, hC, fun {μ} hμ {a δ} ha hδ D hD => ?_⟩
  rcases ha.eq_or_lt with ha | ha
  · subst a
    simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
  have hsub : D ⊆ Ioc 0 (δ / a) := by
    intro ρ hρ
    exact ⟨(hD ρ hρ).1, (le_div_iff₀' ha).mpr (hD ρ hρ).2⟩
  simp only [mul_pow, integral_const_mul]
  rw [← quadratic_scale ha hδ]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg a)
  refine le_trans ?_ (h (δ / a) (by positivity))
  exact integral_mono_measure (Measure.restrict_mono hsub hμ)
    (Eventually.of_forall sq_nonneg) A.integrable_sq.integrableOn

end Boltzmann.AngularLaw
