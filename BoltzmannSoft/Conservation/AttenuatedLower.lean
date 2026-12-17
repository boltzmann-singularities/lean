module

public import BoltzmannSoft.Comparison.RepresentativeLines
public import BoltzmannSoft.Mild.Scalar

/-!
# Lower bound from finite attenuation

In the large-times remark after §2.6, the integrated frequency bounds
the damping in (1.1), `eq:be`. We recover a measurable frequency from
the loss product where the density is positive. This gives the lower
bound by an integrating factor even without joint measurability.

Main declarations `scalar_attenuated_lower` and
`MildCharacteristic.attenuated_lower`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal

namespace BoltzmannSoft

/-- Scalar lower bound by the attenuated datum. Only the product of the
density and the frequency needs to be measurable a priori. -/
theorem scalar_attenuated_lower {F q l : ℝ → ℝ} {a t C : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn F (Icc 0 t)) (hn : 0 ≤ F t)
    (hq : IntegrableOn q (Icc 0 t)) (hl : IntegrableOn (fun r => F r * l r) (Icc 0 t))
    (hp : ∀ s, 0 ≤ q s) (hm : ∀ s, 0 ≤ l s)
    (he : ∀ s ∈ Icc 0 t, F s = a + ∫ r in Icc 0 s, q r - F r * l r)
    (hC : 0 ≤ C) (hb : (∫⁻ s in Icc 0 t, ENNReal.ofReal (l s)) ≤ ENNReal.ofReal C) :
    Real.exp (-C) * a ≤ F t := by
  let L := fun s => F s * l s / F s
  have hL (s : ℝ) : 0 ≤ L s ∧ L s ≤ l s ∧ F s * L s = F s * l s := by
    by_cases h : F s = 0
    · simp [L, h, hm]
    · simp [L, mul_div_cancel_left₀ _ h, hm]
  have hLm : AEStronglyMeasurable L (volume.restrict (Icc 0 t)) :=
    (hl.integrable.aemeasurable.div (hc.aemeasurable measurableSet_Icc)).aestronglyMeasurable
  have hLn : 0 ≤ᵐ[volume.restrict (Icc 0 t)] L := ae_of_all _ fun s => (hL s).1
  have hLb : (∫⁻ s in Icc 0 t, ENNReal.ofReal (L s)) ≤ ENNReal.ofReal C :=
    (lintegral_mono fun s => ENNReal.ofReal_le_ofReal (hL s).2.1).trans hb
  have hLi : IntegrableOn L (Icc 0 t) :=
    (lintegral_ofReal_ne_top_iff_integrable hLm hLn).mp
      (hLb.trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ofReal_integral_eq_lintegral_ofReal hLi hLn, ENNReal.ofReal_le_ofReal_iff hC] at hLb
  let D := fun r => q r - F r * l r
  let A := fun s => ∫ r in (0 : ℝ)..s, L r
  let E := fun s => Real.exp (A s)
  let P := fun s => a + ∫ r in (0 : ℝ)..s, D r
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hLi
  have hj : IntervalIntegrable D volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (hq.integrable.sub hl)
  have hA : AbsolutelyContinuousOnInterval A 0 t :=
    hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hE : AbsolutelyContinuousOnInterval E 0 t := ac_exp hA
  have ha : AbsolutelyContinuousOnInterval (fun _ : ℝ => a) 0 t :=
    contDiffOn_const.absolutelyContinuousOnInterval
  have hP : AbsolutelyContinuousOnInterval P 0 t :=
    ha.add (hj.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have heq (s : ℝ) (hs : s ∈ Icc 0 t) : P s = F s := by
    unfold P D
    rw [intervalIntegral.integral_of_le hs.1, ← integral_Icc_eq_integral_Ioc, ← he s hs]
  have hder : 0 ≤ᵐ[volume.restrict (Icc 0 t)] deriv (E * P) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae hi.ae_hasDerivAt_integral,
      ae_restrict_of_ae hj.ae_hasDerivAt_integral] with s hs hd hq'
    have hst : s ∈ uIcc (0 : ℝ) t := by rwa [uIcc_of_le ht]
    have hd' : HasDerivAt A (L s) s := hd hst 0 left_mem_uIcc
    have he' : HasDerivAt E (E s * L s) s := hd'.exp
    have hp' : HasDerivAt P (D s) s := (hq' hst 0 left_mem_uIcc).const_add a
    change 0 ≤ deriv (E * P) s
    rw [(he'.mul hp').deriv, heq s hs]
    unfold D
    rw [← (hL s).2.2]
    exact (mul_nonneg (show 0 ≤ E s from (Real.exp_pos _).le) (hp s)).trans_eq (by ring)
  have h := integral_nonneg_of_ae hder
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
      (hE.mul hP).integral_deriv_eq_sub, sub_nonneg, Pi.mul_apply, Pi.mul_apply,
      heq t ⟨ht,le_rfl⟩] at h
  have hzero : E 0 * P 0 = a := by simp [E,A,P]
  have hat : A t ≤ C := by
    unfold A
    rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
    exact hLb
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact hzero.ge.trans (h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hat) hn))

/-- Lower bound on one characteristic up to any finite time for which
the collision frequency has the indicated integral bound. -/
theorem MildCharacteristic.attenuated_lower {k : Kernel} {d t T C : ℝ} {f : Gas} {z : Vel × Vel}
    (hf : MildCharacteristic k d T f z) (ht : t ∈ Icc 0 T)
    (hn : ∀ s x v, 0 ≤ f s x v) (hC : 0 ≤ C)
    (hb : (∫⁻ s in Icc 0 T, ENNReal.ofReal (loss k f s (z.1 + s • z.2) z.2)) ≤
      ENNReal.ofReal C) :
    Real.exp (-C) * datum k d z.1 z.2 ≤ f t (z.1 + t • z.2) z.2 := by
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  refine scalar_attenuated_lower (l := fun s => loss k f s (z.1 + s • z.2) z.2)
    ht.1 (hf.continuousOn.mono sub) (hn _ _ _) (hf.gain_time.mono_set sub)
    (hf.loss_time.mono_set sub) ?_ ?_ (fun s hs => hf.equation s (sub hs)) hC
    ((lintegral_mono_set sub).trans hb)
  · exact fun s => gain_nonneg k _ (hn _ _) (hn _ _)
  · exact fun s => integral_nonneg fun w =>
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hn _ _ _)

end BoltzmannSoft
