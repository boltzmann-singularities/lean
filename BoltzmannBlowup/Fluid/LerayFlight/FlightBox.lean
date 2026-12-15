module

public import BoltzmannBlowup.Fluid.LerayFlight.Slice

/-!
# Short flights integrated over a space-time box

The time integral of the sliding production budget cancels the factor
of the inverse Knudsen number in the estimate for a single flight.
Thus the space-time error estimate for Remark 4 (`sec:conclude`)
is uniform in the family.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

open LerayEntropy Averaging

variable {R ε κ U W B C E K η s : ℝ} {e : ℕ → ℝ} {F : ℕ → Gas} {G : Gas}

/-- Joint measurability of the fluctuation increment on its observation
window, allowing arbitrary representatives outside the window. -/
theorem increment_meas (h : Renormalized ε 0 W G)
    (hs : 0 ≤ ε*s) (hw : U + ε*s ≤ W) (R : ℝ) :
    AEStronglyMeasurable (fun p : ℝ × Phase =>
      increment ε G p.1 (p.1+ε*s) p.2)
      ((volume.restrict (Icc 0 U)).prod (square R)) := by
  obtain ⟨H,hm,he⟩ := h.joint
  have hm' : Measurable (flatten (fluct ε H)) :=
    (hm.sqrt.sub (continuous_sqrtM.measurable.comp measurable_snd.snd)).div_const _
  let T (p : ℝ × Phase) :=
    (p.1+ε*s,Renormalized.flight ε (p.1+ε*s-p.1) p.2)
  have ht : Measurable T := by unfold T Renormalized.flight freeX; fun_prop
  refine ((hm'.comp ht).sub hm').aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)]
    with p hp
  have h₁ : p.1 ∈ Icc 0 W := ⟨hp.1,by linarith only [hp.2,hs,hw]⟩
  have h₂ : p.1+ε*s ∈ Icc 0 W := ⟨add_nonneg hp.1 hs,(add_le_add_left hp.2 _).trans hw⟩
  simp only [Pi.sub_apply,Function.comp_apply,T,increment,flatten,fluct,he _ h₁,he _ h₂,Renormalized.flight]

/-- Change of order of the phase-space variables and conversion from
a time offset to a spatial transport parameter. -/
theorem change_integral (hε : 0 < ε) (G : Gas) (s U R : ℝ) :
    (∫ p, change ε s (fluct ε G) p ^ 2 ∂phaseBox U R) =
      ∫ p : ℝ × Phase, increment ε G p.1 (p.1+ε*s) p.2 ^ 2
        ∂(volume.restrict (Icc 0 U)).prod (square R) := by
  have ha := measurePreserving_prodAssoc (volume.restrict (Icc 0 U)) (BV R) (BV R)
  rw [← ha.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change change ε s (fluct ε G) p ^ 2 =
    increment ε G p.1.1 (p.1.1+ε*s) (p.1.2,p.2) ^ 2
  simp only [change,increment,Renormalized.flight,freeX,add_sub_cancel_left,
    mul_div_cancel_left₀ _ hε.ne']

/-- Uniform integrated error bound, with separate regularisation and
short-time contributions. -/
theorem box_bound (h : Family e F C) (n : ℕ) (hU : 0 ≤ U)
    (hR : 0 ≤ R) (hs : s ∈ Icc (0:ℝ) 1) (he : e n ≤ E)
    (hη : 0 < η) (hB : 0 < B) (hK : 0 < K) (hκ : 0 < κ) (hk : κ ≤ 1)
    (hc : EndpointEstimate κ η B) (hest : ForceEstimate R κ B E K) :
    (∫ p, change (e n) s (fluct (e n) (F n)) p ^ 2 ∂phaseBox U R) ≤
      U*(2*η*C) + 6*K*s * (C + (U+E)*(ballSize R*C)) := by
  have hε := h.positive n
  have hw := add_nonneg hU (hε.le.trans he)
  have hs' := mul_nonneg hε.le hs.1
  have hl := mul_le_of_le_one_right hε.le hs.2
  have hW : U + e n*s ≤ U+E := add_le_add_right (hl.trans he) _
  have hg := h.solution n (U+E) hw
  obtain ⟨hu,hb⟩ := budget_window h n hw R
  obtain ⟨hi,hj⟩ := sliding hu (budget_nonneg _ _ h.nonneg R) hs' hW
  have hconst : Integrable (fun _ : ℝ => 2*η*C) (volume.restrict (Icc 0 U)) :=
    integrable_const _
  rw [change_integral hε]
  refine (Moments.integrate_bounds
    (u := fun p : ℝ × Phase => increment (e n) (F n) p.1 (p.1+e n*s) p.2 ^ 2)
    ((increment_meas hg hs' hW R).aemeasurable.pow_const 2).aestronglyMeasurable
    (fun _ => sq_nonneg _) (hconst.add (hi.const_mul (6*K/e n))) ?_).2.trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht' : t ∈ Icc 0 (U+E) := ⟨ht.1,by linarith only [ht.2,hs',hW]⟩
    have hb' : t+e n*s ∈ Icc 0 (U+E) :=
      ⟨add_nonneg ht.1 hs',(add_le_add_left ht.2 _).trans hW⟩
    exact slice hg ht' hb' (le_add_of_nonneg_right hs') (by rwa [add_sub_cancel_left])
      he hB hK hκ hk hR hη hc hest (fun r hr => h.entropy_le n hr.1) hu
  rw [integral_add' hconst (hi.const_mul _),setIntegral_const,Real.volume_real_Icc_of_le hU,
    sub_zero,smul_eq_mul,integral_const_mul]
  refine add_le_add le_rfl ?_
  refine (mul_le_mul_of_nonneg_left
    (hj.trans (mul_le_mul_of_nonneg_left hb hs')) (by positivity : 0 ≤ 6*K/e n)).trans_eq ?_
  field_simp


end BoltzmannBlowup.Fluid.LerayFlight
