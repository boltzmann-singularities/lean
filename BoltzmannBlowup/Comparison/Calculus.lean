module

public import BoltzmannBlowup.Comparison.PositivePart
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The comparison argument on a characteristic

In §2.4 of Theorem 1 (`theo:main`), the difference of two mild
solutions is an indefinite integral with initial value zero. The
positive-part rule follows from the fundamental theorem for absolutely
continuous functions, including on the zero set. For Grönwall we
apply the continuous version to the primitive, which avoids making
a continuity assumption on the weighted discrepancy.

Main declarations `comparison_positive_integral` and `comparison_gronwall_integrable`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup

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

/-- Grönwall for a nonnegative integrable discrepancy on a slab.
The primitive of its zero extension is continuous on the real line. -/
theorem comparison_gronwall_integrable {A : ℝ → ℝ} {T C : ℝ}
    (hi : IntegrableOn A (Icc 0 T)) (hC : 0 ≤ C)
    (hn : ∀ t ∈ Icc 0 T, 0 ≤ A t)
    (hb : ∀ t ∈ Icc 0 T, A t ≤ C * ∫ s in Icc 0 t, A s) :
    ∀ t ∈ Icc 0 T, A t = 0 := by
  let H : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, (Icc 0 T).indicator A s
  have hH : Continuous H := (hi.integrable_indicator measurableSet_Icc).continuous_primitive 0
  have hsub {t : ℝ} (ht : t ∈ Icc 0 T) : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : H t = ∫ s in Icc 0 t, A s := by
    unfold H
    rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc fun _ hs => indicator_of_mem (hsub ht hs) A
  have hle (t : ℝ) (ht : t ∈ Icc 0 T) : A t ≤ C * H t := by
    rw [he t ht]
    exact hb t ht
  have hz : ∀ t ∈ Icc 0 T, H t = 0 := by
    apply comparison_gronwall hH hC
    · intro t ht
      rw [he t ht]
      exact setIntegral_nonneg measurableSet_Icc (fun s hs => hn s (hsub ht hs))
    · intro t ht
      rw [he t ht, intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc,
        ← integral_const_mul]
      exact setIntegral_mono_on (hi.mono_set (hsub ht)) (continuous_const.mul hH).integrableOn_Icc
        measurableSet_Icc fun s hs => hle s (hsub ht hs)
  intro t ht
  exact le_antisymm ((hle t ht).trans_eq (by rw [hz t ht, mul_zero])) (hn t ht)

end BoltzmannBlowup
