module

public import BoltzmannBlowup.Fluid.LerayFlight.Work
public import BoltzmannBlowup.Fluid.LerayFlight.Budget

/-!
# The integrated estimate on one flight segment

Combine the upper estimate on a moving phase box with the characteristic
lower bound to recover the time integral of the production budget.
The term involving half the squared clipped change can be absorbed for
all flights of spatial parameter at most one, as required in Remark 4
(`sec:conclude`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

open LerayEntropy Energy Metric

local notation "flow" => Renormalized.flight

variable {R ε κ W B t b r C E K : ℝ} {F : Gas}

/-- Integrate the local collision estimate on a phase box at a fixed
intermediate time r. -/
theorem work_slice (h : Renormalized ε 0 W F) (ht : t ∈ Icc 0 W) (hb : b ∈ Icc 0 W)
    (hr : r ∈ Icc 0 W) (he : ε ≤ E) (hB : 0 < B) (hK : 0 < K)
    (hk : ForceEstimate R κ B E K) (hp : RateInt ε F r)
    (hf : SquareBound (volume.prod volume) (Function.uncurry (fluct ε F r)) C)
    (hi : Integrable (fun z => work ε κ B F t b (r,z)) (square R)) :
    (∫ z, work ε κ B F t b (r,z) ∂square R) ≤
      stepEnergy ε κ B F t b R / 2 + K * budget ε F C R r := by
  obtain ⟨iq,hq⟩ := rate_shift hp (r-t) R
  obtain ⟨if',hh⟩ := fluct_shift hf (r-t) R
  have isq := step_int h ht hb hB κ R
  refine (integral_mono_ae hi ((isq.div_const 2).add ((iq.add if').const_mul K)) ?_).trans ?_
  · have ht' := (preserve ε (r-t)).quasiMeasurePreserving.ae (hk h he hr hp)
    have hv : ∀ᵐ z ∂square R, z.2 ∈ closedBall (0 : Vel) R :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_closedBall)
    filter_upwards [ht'.filter_mono (ae_mono (square_le R)),hv] with z hz hvz
    exact hz hvz _ (step_bounds h.knudsen hB κ F t b z)
  · rw [integral_add' (isq.div_const _) ((iq.add if').const_mul K),
      integral_div,integral_const_mul,integral_add' iq if']
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hq hh) hK.le)

/-- Integration in time over the whole segment bounds the weighted source. -/
theorem work_upper (h : Renormalized ε 0 W F) (ht : t ∈ Icc 0 W) (hb : b ∈ Icc 0 W)
    (htb : t ≤ b) (he : ε ≤ E) (hB : 0 < B) (hK : 0 < K) (hk : ForceEstimate R κ B E K)
    (hf : ∀ r ∈ Icc 0 W, SquareBound (volume.prod volume)
      (Function.uncurry (fluct ε F r)) C)
    (hu : Integrable (budget ε F C R) (volume.restrict (Icc t b)))
    (hi : Integrable (work ε κ B F t b) ((volume.restrict (Icc t b)).prod (square R))) :
    (∫ p, work ε κ B F t b p ∂(volume.restrict (Icc t b)).prod (square R)) ≤
      (b-t) * (stepEnergy ε κ B F t b R / 2) + K * ∫ r in Icc t b, budget ε F C R r := by
  have hj : Integrable (fun _ : ℝ => stepEnergy ε κ B F t b R / 2)
      (volume.restrict (Icc t b)) := integrable_const _
  rw [integral_prod _ hi]
  refine (integral_mono_ae hi.integral_prod_left (hj.add (hu.const_mul K)) ?_).trans_eq ?_
  · have hsub : Icc t b ⊆ Icc 0 W := Icc_subset_Icc ht.1 hb.2
    filter_upwards [ae_restrict_mem measurableSet_Icc,hi.prod_right_ae,
      (rate_ae h).filter_mono (ae_mono (Measure.restrict_mono_set _ hsub))]
      with r hr hir hp
    exact work_slice h ht hb (hsub hr) he hB hK hk hp (hf _ (hsub hr)) hir
  · rw [integral_add' hj (hu.const_mul K),setIntegral_const,Real.volume_real_Icc_of_le htb,
      smul_eq_mul,integral_const_mul]

/-- On short segments, the clipped energy is bounded in terms of
the production budget alone. -/
theorem step_bound (h : Renormalized ε 0 W F) (ht : t ∈ Icc 0 W) (hb : b ∈ Icc 0 W)
    (htb : t ≤ b) (hs : b-t ≤ ε) (he : ε ≤ E) (hB : 0 < B) (hK : 0 < K)
    (hκ : 0 < κ) (hk : κ ≤ 1) (hR : 0 ≤ R) (hest : ForceEstimate R κ B E K)
    (hf : ∀ r ∈ Icc 0 W, SquareBound (volume.prod volume)
      (Function.uncurry (fluct ε F r)) C)
    (hu : Integrable (budget ε F C R) (volume.restrict (Icc 0 W))) :
    stepEnergy ε κ B F t b R ≤ (2*K/ε) * ∫ r in Icc t b, budget ε F C R r := by
  have hi := work_int h ht hb hκ hk hR hB
  have hg := hu.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc ht.1 hb.2))
  have hl := (work_lower h ht hb htb hκ hk hR hB).trans
    (work_upper h ht hb htb he hB hK hest hf hg hi)
  have hz : 0 ≤ stepEnergy ε κ B F t b R := integral_nonneg fun _ => sq_nonneg _
  have hh := mul_le_mul_of_nonneg_right hs (div_nonneg hz zero_le_two)
  rw [div_mul_eq_mul_div,le_div_iff₀ h.knudsen]
  linarith only [hh,hl]


end BoltzmannBlowup.Fluid.LerayFlight
