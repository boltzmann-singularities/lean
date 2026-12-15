module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Positive-part comparison before the focus

Section 2, uniqueness. The scalar comparison uses the positive-part chain
rule and the gain expansion as inputs. The polarised integral identities
are isolated from the algebra that cancels the loss. Finally a continuous
positive-part mass satisfying the time integral estimate must vanish.
Equality of the conserved weighted masses then gives equality almost
everywhere on each slice. We do not derive the time integral estimate
or continuity for arbitrary conservative mild solutions here.

§2.4, Theorem 1 (`theo:main`). Main declarations `comparison_residual`, `comparison_gronwall`
and `weighted_ae_uniqueness`.
-/

@[expose] public section

open Set MeasureTheory Filter

namespace BoltzmannBlowup

/-- Pointwise gain estimate after expanding both diagonal terms around
the common minimum. Here `mp` and `mn` denote the mixed gains and `pp`,
`nn` the diagonal gains of the positive and negative parts. -/
theorem gain_difference_le {mm mp mn pp nn : ℝ} (hmn : 0 ≤ mn) (hnn : 0 ≤ nn) :
    (mm + 2 * mp + pp) - (mm + 2 * mn + nn) ≤ 2 * mp + pp := by
  linarith

/-- Comparison on the two branches of the positive-part rule. The common
loss frequency is `M`, the two excess frequencies `P` and `N`. The input
`G` bounds the gain difference and is nonnegative. -/
theorem positive_part_comparison {f g M P N qf qg G : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hP : 0 ≤ P) (hN : 0 ≤ N) (hG : 0 ≤ G) (hq : qf - qg ≤ G) :
    (if g < f then (qf - f * (M + P)) - (qg - g * (M + N)) else 0) ≤
      G - max (f - g) 0 * (M + P) + min f g * N := by
  by_cases h : g < f
  · rw [ite_eq_left h, max_eq_left (sub_nonneg.mpr h.le), min_eq_right h.le]
    linarith only [hq, mul_nonneg hg hP]
  · have hfg := le_of_not_gt h
    rw [ite_eq_right h, max_eq_right (sub_nonpos.mpr hfg), min_eq_left hfg, zero_mul, sub_zero]
    exact add_nonneg hG (mul_nonneg hf hN)

/-- The integrated loss cancels against two terms from the polarised
energy identities. Here `Lij` denotes the integral of `V² i ν_j`. -/
theorem polarised_cancellation {Gmp Gpp Lmp Lpm Lpp Lpf Lmn : ℝ}
    (hmix : 2 * Gmp = Lmp + Lpm) (hdiag : Gpp = Lpp) (hloss : Lpf = Lpm + Lpp) :
    2 * Gmp + Gpp - Lpf + Lmn = Lmp + Lmn := by
  linarith

/-- Conservation for the two solutions gives equal weighted masses of the
two excesses. Thus a bound on each residual term only costs a factor two. -/
theorem comparison_residual {m p n C Lmp Lmn : ℝ}
    (hmass : m + p = m + n) (hp : Lmp ≤ C * p) (hn : Lmn ≤ C * n) :
    Lmp + Lmn ≤ (2 * C) * p := by
  have he : p = n := add_left_cancel hmass
  rw [← he] at hn
  linarith

/-- Integral Grönwall with zero initial discrepancy. Only values on
`[0,T]` are compared. We use a continuous extension of the discrepancy
to apply the fundamental theorem of calculus at both endpoints. -/
theorem comparison_gronwall {A : ℝ → ℝ} {T C : ℝ}
    (hA : Continuous A) (hC : 0 ≤ C) (hn : ∀ t ∈ Icc 0 T, 0 ≤ A t)
    (hb : ∀ t ∈ Icc 0 T, A t ≤ C * ∫ s in (0 : ℝ)..t, A s) :
    ∀ t ∈ Icc 0 T, A t = 0 := by
  let H : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, A s
  have hd (t : ℝ) : HasDerivAt H (A t) t :=
    intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable 0 t)
      hA.aestronglyMeasurable.stronglyMeasurableAtFilter hA.continuousAt
  have hz : ∀ t ∈ Icc 0 T, H t = 0 := by
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := H) (f' := A) (K := C)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt) (by simp [H]) ?_
    intro t ht
    have ht' : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (hn t ht'), Real.norm_eq_abs]
    exact (hb t ht').trans (mul_le_mul_of_nonneg_left (le_abs_self (H t)) hC)
  intro t ht
  have h : A t ≤ C * H t := hb t ht
  rw [hz t ht, mul_zero] at h
  exact le_antisymm h (hn t ht)

/-- Compare weighted phase densities `F` and `G` with equal mass on every
time slice. The input is the one-sided integral inequality from §2 and
continuity of the positive-part mass `A`. -/
theorem weighted_ae_uniqueness {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F G : ℝ → X → ℝ} {A : ℝ → ℝ} {T C : ℝ}
    (hF : ∀ t ∈ Icc 0 T, Integrable (F t) μ) (hG : ∀ t ∈ Icc 0 T, Integrable (G t) μ)
    (hpos : ∀ t ∈ Icc 0 T, Integrable (fun x => max (F t x - G t x) 0) μ)
    (hmass : ∀ t ∈ Icc 0 T, (∫ x, F t x ∂μ) = ∫ x, G t x ∂μ)
    (hdef : ∀ t ∈ Icc 0 T, A t = ∫ x, max (F t x - G t x) 0 ∂μ)
    (hA : Continuous A) (hC : 0 ≤ C)
    (hb : ∀ t ∈ Icc 0 T, A t ≤ C * ∫ s in (0 : ℝ)..t, A s) :
    ∀ t ∈ Icc 0 T, F t =ᵐ[μ] G t := by
  have hn : ∀ t ∈ Icc 0 T, 0 ≤ A t := by
    intro t ht
    rw [hdef t ht]
    exact integral_nonneg fun _ => le_max_right _ _
  intro t ht
  have hz := comparison_gronwall hA hC hn hb t ht
  rw [hdef t ht] at hz
  have hzero := (integral_eq_zero_iff_of_nonneg (f := fun x => max (F t x - G t x) 0)
    (fun _ => le_max_right _ _) (hpos t ht)).mp hz
  have hle : F t ≤ᵐ[μ] G t := by
    filter_upwards [hzero] with x hx
    change max (F t x - G t x) 0 = 0 at hx
    exact sub_nonpos.mp ((le_max_left _ _).trans hx.le)
  exact (integral_eq_iff_of_ae_le (hF t ht) (hG t ht) hle).mp (hmass t ht)

end BoltzmannBlowup
