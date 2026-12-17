module

public import BoltzmannSoft.Mild.Scalar
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The comparison argument on a characteristic

In §2.3 of Theorem 1 (`theo:main`), the difference of two mild
solutions is an indefinite integral with initial value zero. The
positive-part rule follows from the fundamental theorem for absolutely
continuous functions, including on the zero set. The Grönwall argument
uses an integrating factor. Its coefficient need only be integrable
on the time interval, which may contain the focusing time.

Main declarations `comparison_positive_integral` and `comparison_gronwall_integrable`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannSoft

/-- The positive part of an indefinite integral satisfies the comparison
bound obtained by retaining its derivative on the strict positive set. -/
theorem comparison_positive_integral {D H : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hi : IntegrableOn D (Icc 0 t)) (hj : IntegrableOn H (Icc 0 t))
    (hle : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      (if 0 < ∫ r in Icc 0 s, D r then D s else 0) ≤ H s) :
    max (∫ r in Icc 0 t, D r) 0 ≤ ∫ r in Icc 0 t, H r := by
  let F : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, D r
  let P : ℝ → ℝ := fun s => max (F s) 0
  have hD := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hi
  have hF : AbsolutelyContinuousOnInterval F 0 t :=
    hD.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hP : AbsolutelyContinuousOnInterval P 0 t :=
    (LipschitzWith.id.max_const (0 : ℝ)).comp_absolutelyContinuousOnInterval hF
  have hP₀ : P 0 = 0 := by simp [P, F]
  have hconv (s : ℝ) (hs : 0 ≤ s) : (∫ r in Icc 0 s, D r) = F s := by
    rw [integral_Icc_eq_integral_Ioc]
    exact (intervalIntegral.integral_of_le hs).symm
  have he : (∫ s in Icc (0 : ℝ) t, deriv P s) = P t := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
      hP.integral_deriv_eq_sub, hP₀, sub_zero]
  rw [hconv _ ht]
  change P t ≤ _
  rw [← he]
  refine integral_mono_ae ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp
    hP.intervalIntegrable_deriv) hj ?_
  filter_upwards [hle, ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae hD.ae_hasDerivAt_integral] with s hs hm hd
  have hd' : HasDerivAt F (D s) s := hd (by rwa [uIcc_of_le ht]) 0 (by simp)
  rw [hconv _ hm.1] at hs
  by_cases hp : 0 < F s
  · have hh : P =ᶠ[𝓝 s] F := by
      filter_upwards [hd'.continuousAt.eventually (lt_mem_nhds hp)] with x hx
      exact max_eq_left (le_of_lt hx)
    rw [hh.deriv_eq, hd'.deriv]
    simpa only [ite_eq_left hp] using hs
  · have hmin : IsLocalMin P s := by
      refine Eventually.of_forall fun x => ?_
      exact (max_eq_right (le_of_not_gt hp)).le.trans (le_max_right (F x) 0)
    rw [hmin.deriv_eq_zero]
    simpa only [ite_eq_right hp] using hs

/-- Grönwall with an integrable time-dependent coefficient, allowing the
frequency to be unbounded near the focusing time. We integrate the
derivative of the primitive times its exponential integrating factor. -/
theorem comparison_gronwall_integrable {A B : ℝ → ℝ} {T : ℝ}
    (hi : IntegrableOn B (Icc 0 T)) (hj : IntegrableOn (fun s => B s * A s) (Icc 0 T))
    (hB : ∀ t ∈ Icc 0 T, 0 ≤ B t) (hn : ∀ t ∈ Icc 0 T, 0 ≤ A t)
    (hb : ∀ t ∈ Icc 0 T, A t ≤ ∫ s in Icc 0 t, B s * A s) :
    ∀ t ∈ Icc 0 T, A t = 0 := by
  intro t ht
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  let D := fun s => ∫ r in (0 : ℝ)..s, B r
  let E := fun s => Real.exp (-D s)
  let P := fun s => ∫ r in (0 : ℝ)..s, B r * A r
  let F := fun s => E s * P s
  have hi' := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hi.mono_set sub)
  have hj' := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hj.mono_set sub)
  have hD : AbsolutelyContinuousOnInterval D 0 t :=
    hi'.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hE : AbsolutelyContinuousOnInterval E 0 t := ac_exp hD.neg
  have hP : AbsolutelyContinuousOnInterval P 0 t :=
    hj'.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hF : AbsolutelyContinuousOnInterval F 0 t := hE.mul hP
  have hle (s : ℝ) (hs : s ∈ Icc 0 T) : A s ≤ P s := by
    rw [show P s = ∫ r in Icc 0 s, B r * A r by
      unfold P; rw [intervalIntegral.integral_of_le hs.1, integral_Icc_eq_integral_Ioc]]
    exact hb s hs
  have hder : deriv F ≤ᵐ[volume.restrict (Icc 0 t)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hi'.ae_hasDerivAt_integral,
      ae_restrict_of_ae hj'.ae_hasDerivAt_integral] with s hs hd he
    have hst : s ∈ uIcc (0 : ℝ) t := by rwa [uIcc_of_le ht.1]
    have hd' : HasDerivAt D (B s) s := hd hst 0 left_mem_uIcc
    have he' : HasDerivAt E (E s * -B s) s := hd'.neg.exp
    have hp' : HasDerivAt P (B s * A s) s := he hst 0 left_mem_uIcc
    change deriv (E * P) s ≤ 0
    rw [(he'.mul hp').deriv]
    have hr := mul_le_mul_of_nonneg_left (hle s (sub hs))
      (mul_nonneg (show 0 ≤ E s from (Real.exp_pos _).le) (hB s (sub hs)))
    linarith only [hr]
  have hf : F t ≤ 0 := by
    have h := integral_nonpos_of_ae hder
    have hz : F 0 = 0 := by simp [F,P]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1,
      hF.integral_deriv_eq_sub, hz, sub_zero] at h
    exact h
  have hpt : P t ≤ 0 := le_of_mul_le_mul_left
    (show E t * P t ≤ E t * 0 by rw [mul_zero]; exact hf) (Real.exp_pos _)
  exact le_antisymm ((hle t ht).trans hpt) (hn t ht)

end BoltzmannSoft
