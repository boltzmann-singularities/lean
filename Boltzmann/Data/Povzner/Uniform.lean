module

public import Boltzmann.Data.Povzner.Regularised

/-!
# Moment propagation independent of regularisation

In the second Gronwall argument for `eq:mom` (5.1) we add a uniform first velocity
moment bound to the unknown. This absorbs the integrable forcing term. The final
bound in `Regularised.uniform_scaled` is linear in ε for 0 ≤ ε ≤ 1 with an
explicit constant independent of the cutoffs.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Povzner
open MeasureTheory Geometry Filter Set

/-- Uniform Gronwall factor at power 2n+4. -/
def growthFactor (p γ A : ℝ) (μ : Measure ℝ) (d : Mode) (n : ℕ) : ℝ :=
  Real.exp (growth p γ A μ d n * ∫ a in (0 : ℝ)..2, momentRate n a)

/-- Propagation constant starting with an initial moment bound Bε. -/
def propagated (p γ A B : ℝ) (μ : Measure ℝ) (d : Mode) (n : ℕ) : ℝ :=
  (B + A * weightMass (p - 1)) * growthFactor p γ A μ d n

namespace Regularised

variable {p γ j A : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν] {f Q : Gas}
  (h : Regularised p γ j A ν f Q) (d : Mode) (n : ℕ)

include h

/-- The uniform integral estimate for both choices of test. -/
theorem uniform_bound {μ : Measure ℝ} (hμ : Integrable (fun ρ : ℝ => ρ ^ 2) μ)
    (hν : ν ≤ μ) {B D t : ℝ} (hD : A ≤ D)
    (h₀ : IntegralBound (momentDensity f d n 0) B volume) (ht : t ∈ Icc (0 : ℝ) 2) :
    IntegralBound (momentDensity f d n t)
      ((B + A * weightMass (p - 1)) * growthFactor p γ D μ d n) volume := by
  let M := fun a => pairing (f a) (d.test n a) + A * weightMass (p - 1)
  let q := fun a => pairRate (radialApprox γ j) ν (f a) (d.test n a)
  let g := fun a => growth p γ D μ d n * momentRate n a
  have hA := h.initial.amplitude
  have hv := mul_nonneg hA (weightMass_nonneg (p - 1))
  have hB := h₀.nonneg (h.density_nonneg d n (by norm_num))
  have hb := h.balance d n h₀
  have hg : IntervalIntegrable g volume 0 2 :=
    (integrable_momentRate n).const_mul (growth p γ D μ d n)
  have hg0 (a : ℝ) : 0 ≤ g a := mul_nonneg
    (growth_nonneg p γ (hA.trans hD) μ d n) (zero_le_one.trans (one_le_momentRate n a))
  have hM (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 2) :
      M a ≤ B + A * weightMass (p - 1) + ∫ z in (0 : ℝ)..a, q z := by
    unfold M q
    rw [hb.eq a ha, add_right_comm]
    exact add_le_add (add_le_add h₀.le le_rfl) le_rfl
  have hqm : ∀ᵐ a ∂volume.restrict (Ioc (0 : ℝ) 2), q a ≤ g a * M a := by
    have hne : ∀ᵐ a ∂(volume : Measure ℝ), a ≠ 1 := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with a ha hne'
    have ha' := Ioc_subset_Icc_self ha
    have hi := (h.fixed_bound d n h₀ ha').integrable
    apply ((h.slice a ha').uniform_rate d n hne' hi hμ hν).trans
    have hM0 : 0 ≤ M a := add_nonneg (integral_nonneg (h.density_nonneg d n ha')) hv
    have hgr : growth p γ A μ d n ≤ growth p γ D μ d n :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hD (freqConst_nonneg _ _)) (by norm_num))
        (angularConst_nonneg _ _ _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgr
      (zero_le_one.trans (one_le_momentRate _ _))) hM0
  have he := gronwall (add_nonneg hB hv) hb.integrable hg hg0 hM hqm ht
  rw [show g = fun a => growth p γ D μ d n * momentRate n a by rfl,
    intervalIntegral.integral_const_mul] at he
  exact ⟨(h.fixed_bound d n h₀ ht).integrable, (le_add_of_nonneg_right hv).trans he⟩

omit h in
/-- The bound is linear in the data amplitude, with constants independent
of both truncations of the kernel. -/
theorem uniform_scaled {ε B : ℝ} (hε : ε ≤ 1) (hA : 0 ≤ A)
    (hεf : Regularised p γ j (A * ε) ν f Q) {μ : Measure ℝ}
    (hμ : Integrable (fun ρ : ℝ => ρ ^ 2) μ) (hν : ν ≤ μ)
    (h₀ : IntegralBound (momentDensity f d n 0) (B * ε) volume)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    IntegralBound (momentDensity f d n t) (propagated p γ A B μ d n * ε) volume :=
  (hεf.uniform_bound d n hμ hν (mul_le_of_le_one_right hA hε) h₀ ht).trans
    (le_of_eq (by unfold propagated; ring))

end Regularised
end Boltzmann.Povzner
