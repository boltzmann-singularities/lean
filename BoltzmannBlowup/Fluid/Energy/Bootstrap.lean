module

public import BoltzmannBlowup.Fluid.Energy.Sum
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Closing the energy estimate

The discounted energy is the primitive of an integrable function, hence
continuous. A first crossing argument closes the bootstrap in §2,
`sec:regular`. The resulting bound `ErrorSolution.energy_estimate`
is uniform in the endpoint of the interval of existence.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Fluid.Energy

private theorem no_first_crossing {S C : ℝ} {E : ℝ → ℝ} (hc : ContinuousOn E (Icc 0 S))
    (h₀ : E 0 ≤ C) (hC : C < 1)
    (h : ∀ t ∈ Icc 0 S, (∀ u ∈ Icc 0 t, E u ≤ 1) → E t ≤ C) :
    ∀ t ∈ Icc 0 S, E t ≤ C := by
  have hit (t : ℝ) (ht : t ∈ Icc 0 S) (h₁ : 1 ≤ E t) : ∃ u ∈ Icc 0 t, E u = 1 :=
    intermediate_value_Icc ht.1 (hc.mono (Icc_subset_Icc_right ht.2))
      (show 1 ∈ Icc (E 0) (E t) from ⟨h₀.trans hC.le, h₁⟩)
  have hu (t : ℝ) (ht : t ∈ Icc 0 S) : E t < 1 := by
    by_contra! h₁
    obtain ⟨a, ha, he⟩ := hit t ht h₁
    have hk : IsCompact (Icc 0 S ∩ E ⁻¹' {1}) :=
      isCompact_Icc.of_isClosed_subset
        (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    obtain ⟨b, hb⟩ := hk.exists_isLeast
      ⟨a, Icc_subset_Icc_right ht.2 ha, show E a = 1 from he⟩
    have hbe : E b = 1 := hb.1.2
    have hbefore : ∀ u ∈ Icc 0 b, E u ≤ 1 := by
      intro u hsub
      by_cases h' : 1 ≤ E u
      · obtain ⟨v, hv, hv'⟩ := hit u (Icc_subset_Icc_right hb.1.1.2 hsub) h'
        have hle : b ≤ v := hb.2 ⟨Icc_subset_Icc_right (hsub.2.trans hb.1.1.2) hv, hv'⟩
        exact (le_antisymm hsub.2 (hle.trans hv.2)) ▸ hbe.le
      · exact (lt_of_not_ge h').le
    exact (hbe.symm.trans_le (h b hb.1.1 hbefore)).not_gt hC
  exact fun t ht => h t ht fun u hu' => (hu u (Icc_subset_Icc_right ht.2 hu')).le

/-- Coefficient of the squared phase energy bound. -/
def energyConstant (T U : ℝ) : ℝ :=
  Real.exp (growth U * T) * (count + T * growth U)

variable {ε S T U V W D : ℝ} {e : Gas}

/-- The bound includes the initial sum of squares. -/
theorem count_le_energyConstant (hT : 0 ≤ T) (hU : 0 ≤ U) : count ≤ energyConstant T U := by
  have h := (growth_pos hU).le
  have hle : count ≤ count + T * growth U := le_add_of_nonneg_right (mul_nonneg hT h)
  exact hle.trans (le_mul_of_one_le_left ((zero_le_one.trans one_le_count).trans hle)
    (Real.one_le_exp_iff.mpr (mul_nonneg h hT)))

/-- The closed spatial energy comparison with the chosen profile. -/
theorem ErrorSolution.energy_estimate (h : ErrorSolution ε S U V W e) (hε : 0 < ε)
    (hS : 0 ≤ S) (hST : S ≤ T) (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hD : 0 ≤ D)
    (hi : energy (e 0) ≤ count * D)
    (hsmall : energyConstant T U * (D + defect ε V W) < 1) :
    ∀ t ∈ Icc 0 S, energy (e t) ≤ energyConstant T U * (D + defect ε V W) := by
  obtain ⟨R, hR, hbal, hrate⟩ := h.energy_balance hε hU hV hW
  have hT := hS.trans hST
  have hZ := defect_nonneg ε hV hW
  have hn := zero_le_one.trans one_le_count
  have hg := (growth_pos hU).le
  have hrep (t : ℝ) (ht : t ∈ Icc 0 S) :
      energy (e t) = Real.exp (growth U * t) * (energy (e 0) + ∫ s in Icc 0 t, R s) := by
    rw [← hbal t ht, neg_mul, Real.exp_neg, mul_inv_cancel_left₀ (Real.exp_ne_zero _)]
  have hc : ContinuousOn (fun t => energy (e t)) (Icc 0 S) := by
    have he : Continuous (fun t => Real.exp (growth U * t)) := by fun_prop
    exact (he.continuousOn.mul ((intervalIntegral.continuousOn_primitive_Icc hR).const_add
      (energy (e 0)))).congr hrep
  have hbase : energy (e 0) ≤ energyConstant T U * (D + defect ε V W) :=
    hi.trans (mul_le_mul (count_le_energyConstant hT hU) (le_add_of_nonneg_right hZ)
      hD (hn.trans (count_le_energyConstant hT hU)))
  refine no_first_crossing hc hbase hsmall ?_
  intro t ht hpre
  have hsub := Icc_subset_Icc_right (b := (0 : ℝ)) ht.2
  have hr : (∫ s in Icc 0 t, R s) ≤ T * (growth U * defect ε V W) := by
    apply (setIntegral_mono_on (hR.mono_set hsub)
      (integrableOn_const (C := growth U * defect ε V W) measure_Icc_lt_top.ne)
      measurableSet_Icc (fun s hs => hrate s (hsub hs) (hpre s hs))).trans
    rw [setIntegral_const, Real.volume_real_Icc_of_le ht.1, smul_eq_mul, sub_zero]
    exact mul_le_mul_of_nonneg_right (ht.2.trans hST) (mul_nonneg hg hZ)
  have hb : energy (e 0) + (∫ s in Icc 0 t, R s) ≤
      (count + T * growth U) * (D + defect ε V W) := by
    linarith only [hi, hr, mul_nonneg hn hZ, mul_nonneg (mul_nonneg hT hg) hD]
  rw [hrep t ht, energyConstant, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)).trans
    (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hST) hg)) (by positivity))

end BoltzmannBlowup.Fluid.Energy
