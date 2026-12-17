module

public import Boltzmann.Construction.Coefficients
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Common radial bounds for the gain and loss terms

The estimates (4.1) `eq:coeff` needed in (4.4) `eq:bilin` are uniform in n, and
valid also for the limiting power kernel. For fixed n a stronger version uses the
soft exponent min(γ,0), with an explicit loss in n.

Main declarations
* `radialWord_control`
* `radialWord_control_fixed`
* `power_control`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Filter
open scoped Topology

/-- The coefficient inside the gain integral of `eq:change`. -/
def gainFactor (a : ℝ → ℝ) (r ρ : ℝ) : ℝ :=
  Real.sqrt (1 + ρ ^ 2) ^ 3 * a (r * Real.sqrt (1 + ρ ^ 2))

/-- Quantitative coefficient hypotheses for the bilinear estimate. -/
structure RadialControl (a : ℝ → ℝ) (γ C : ℝ) : Prop where
  /-- Measurability as a function of relative speed. -/
  measurable : Measurable a
  /-- Nonnegative bound. -/
  nonneg : 0 ≤ C
  /-- The loss multiplier has at most power growth. -/
  loss : ∀ {r}, 0 ≤ r → |a r| ≤ C * r ^ γ
  /-- The gain and loss multipliers agree up to a quadratic error. -/
  variation : ∀ {r ρ}, 0 ≤ r → ρ ∈ Ioc (0 : ℝ) 1 →
    |gainFactor a r ρ - a r| ≤ C * r ^ γ * ρ ^ 2

variable {a : ℝ → ℝ} {γ C r ρ n : ℝ}

/-- Uniform power control of the gain coefficient itself. -/
theorem RadialControl.gain (h : RadialControl a γ C) (hr : 0 ≤ r) (hρ : ρ ∈ Ioc (0 : ℝ) 1) :
    |gainFactor a r ρ| ≤ 2 * C * r ^ γ := by
  have hb := (h.variation hr hρ).trans
    (mul_le_of_le_one_right (mul_nonneg h.nonneg (Real.rpow_nonneg hr _))
      (by nlinarith [hρ.1, hρ.2]))
  have ht := abs_add_le (gainFactor a r ρ - a r) (a r)
  rw [sub_add_cancel] at ht
  exact ht.trans ((add_le_add hb (h.loss hr)).trans_eq (by ring))

/-- Measurability of all radial coefficients. -/
theorem measurable_radialWord (γ n : ℝ) (j : ℕ) : Measurable (radialWord γ n j) := by
  induction j with
  | zero =>
    change Measurable (radialApprox γ n)
    unfold radialApprox
    fun_prop
  | succ j ih =>
    simp only [show radialWord γ n (j+1) = fun r =>
      3 * radialWord γ n j r + r * deriv (radialWord γ n j) r from
      funext (fun r => radialWord_succ γ n r j)]
    exact (measurable_const.mul ih).add (measurable_id.mul (measurable_deriv _))

/-- Convert the sum estimate of `eq:coeff` into bounds for a profile with
a specified power majorant. -/
theorem radialWord_control_of_majorant {δ D : ℝ} (n : ℝ) (j : ℕ)
    (hC : 0 < C) (hD : 0 ≤ D)
    (h : ∀ r ρ : ℝ, 0 ≤ r → ρ ∈ Ioc (0 : ℝ) 1 →
      let u := Real.sqrt (1 + ρ ^ 2)
      |radialWord γ n j r| +
        |u ^ 3 * radialWord γ n j (u * r) - radialWord γ n j r| / ρ ^ 2 ≤
        C * radialApprox γ n r)
    (hb : ∀ {r}, 0 ≤ r → radialApprox γ n r ≤ D * r ^ δ) :
    RadialControl (radialWord γ n j) δ (C * D) := by
  have hp {r : ℝ} (hr : 0 ≤ r) : C * radialApprox γ n r ≤ C * D * r ^ δ :=
    (mul_le_mul_of_nonneg_left (hb hr) hC.le).trans_eq (mul_assoc _ _ _).symm
  refine ⟨measurable_radialWord _ _ _, by positivity, ?_, ?_⟩
  · intro r hr
    exact (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (sq_nonneg _))).trans
      ((h r 1 hr (by norm_num)).trans (hp hr))
  · intro r ρ hr hρ
    rw [gainFactor, mul_comm r]
    exact (div_le_iff₀ (pow_pos hρ.1 2)).mp
      ((le_add_of_nonneg_left (abs_nonneg _)).trans ((h r ρ hr hρ).trans (hp hr)))

/-- Uniform in the truncation, at each radial order. -/
theorem radialWord_control (hl : -3 < γ) (hu : γ ≤ 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℝ, 0 < n → RadialControl (radialWord γ n j) γ C := by
  obtain ⟨C, hC, h⟩ := radial_coefficients hl hu j
  refine ⟨C, hC, fun n hn => ?_⟩
  simpa only [mul_one] using radialWord_control_of_majorant (δ := γ) n j hC
    zero_le_one (fun r ρ hr hρ => (h n r ρ hn hr hρ).2)
    (fun {_} hr => by rw [one_mul]; exact radialApprox_le γ hn hr)

/-- At a fixed truncation we can remove all positive powers of r. -/
theorem radialWord_control_fixed (hl : -3 < γ) (hu : γ ≤ 1) (j : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ RadialControl (radialWord γ n j) (min γ 0) C := by
  obtain ⟨C, hC, h⟩ := radial_coefficients hl hu j
  refine ⟨C * n ^ max γ 0, by positivity, ?_⟩
  exact radialWord_control_of_majorant n j hC (by positivity)
    (fun r ρ hr hρ => (h n r ρ hn hr hρ).2) (fun {_} hr => radialApprox_le_fixed γ hn hr)

/-- The same constant applies to the unregularised power kernel. -/
theorem power_control (hl : -3 < γ) (hu : γ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ RadialControl (fun r => r ^ γ) γ C := by
  obtain ⟨C, hC, h⟩ := radialWord_control hl hu 0
  have he : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact_mod_cast hn
  have ht (r : ℝ) : Tendsto (fun n : ℕ => radialWord γ n 0 r) atTop (𝓝 (r ^ γ)) :=
    tendsto_radialApprox γ r
  refine ⟨C, hC, by fun_prop, hC.le, ?_, ?_⟩
  · intro r hr
    exact le_of_tendsto (ht r).abs (he.mono fun n hn => (h n hn).loss hr)
  · intro r ρ hr hρ
    have hG : Tendsto (fun n : ℕ => gainFactor (radialWord γ n 0) r ρ)
        atTop (𝓝 (gainFactor (fun r => r ^ γ) r ρ)) :=
      (ht (r * Real.sqrt (1 + ρ ^ 2))).const_mul _
    exact le_of_tendsto (hG.sub (ht r)).abs (he.mono fun n hn => (h n hn).variation hr hρ)

end Boltzmann
