module

public import BoltzmannBlowup.Fluid.PlaneApprox.Separated
public import BoltzmannBlowup.Fluid.PlaneApprox.Sum
public import BoltzmannBlowup.Fluid.Lift.Partition
public import BoltzmannBlowup.Fluid.Pulse.Net

/-!
# Weighted approximation by the literal plane packets

In (3.3), `eq:net`, keep the same interpolating fields as in the
separated construction. Apply (3.1), `eq:lift`, to their entire finite
mixture. The result `approximation` supplies a packet satisfying
`Exact` for every accuracy. Thus the temporal and spatial approximation
incur no extra error from the choice of right inverse.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.PlaneApprox

open Lift

variable {ι : Type}

/-- The joint construction realises the exact same current as a given
finite mixture of separated packets. -/
theorem mixture (S : Finset ι) (v : ι → Spectrum) (φ : ι → TimeProfile) :
    ∃ P : Packet, Exact P ∧ P.U = ∑ i ∈ S, (separated (φ i) (v i)).U :=
  (Admissible.sum S _ (fun i => separated_admissible (φ i) (v i))).packet

/-- Approximate all the temporal coefficients on the whole line. The
choice of scale uses the sum of the spatial norms, so the conclusion
also covers the empty mixture. -/
theorem finite_approximation (S : Finset ι) (v : ι → Spectrum) (a : ι → ℝ → ℝ)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hc : ∀ i, HasCompactSupport (a i))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Packet, Exact P ∧
      ∀ t, (1+t^2) * xNorm (P.U t - ∑ i ∈ S, a i t • (v i).field) ≤ δ := by
  let D := ∑ i ∈ S, xNorm (v i).field
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => xNorm_nonneg (v i).field
  choose φ hφ using fun i => time_density (a i) (ha i) (hc i) (δ/(D+1)) (by positivity)
  obtain ⟨P,hp,he⟩ := mixture S v φ
  refine ⟨P,hp,fun t => ?_⟩
  rw [he,Finset.sum_apply,← Finset.sum_sub_distrib]
  have hm := finite_norm S (fun i => (separated (φ i) (v i)).U t - a i t • (v i).field)
    (fun i => ((separated (φ i) (v i)).U_mem t).sub ((v i).mem.smul _))
  refine (mul_le_mul_of_nonneg_left hm.2 (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine le_trans (b := δ/(D+1) * D) ?_ ?_
  · conv_rhs => rhs; unfold D
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [separated_U,← sub_smul,xNorm_smul _ (v i).mem,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hφ i t) (xNorm_nonneg _)
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith

/-- The weighted approximation in (3.3) with the exact transform of
(3.1), the support hypotheses on the realised current and all mixed
derivatives of (3.2). -/
theorem approximation : Pulse.ApproximationIn Exact := by
  intro W χ hχ hz hm hf ht δ hδ
  have hw : Trajectory W := ⟨hm,hf,ht⟩
  have hzero (s : ℝ) (hs : s ∉ window) : χ s = 0 :=
    hz s (fun h => hs (Ioo_subset_Icc_self h))
  have hχc : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact (show IsCompact window from isCompact_Icc)
      (fun s hs => by_contra fun hn => hs (hzero s hn))
  have hg : Continuous (fun s => (1+s^2) * |χ s|) :=
    (continuous_const.add (continuous_id.pow 2)).mul hχ.continuous.abs
  obtain ⟨C,hc⟩ := (hχc.abs.mul_left (f := fun s => 1+s^2)).exists_bound_of_continuous hg
  let B := max C 1
  have hB : 0 < B := lt_max_of_lt_right zero_lt_one
  let η := δ/2/B
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨S,v,a,ha,hac,hi⟩ := interpolate hw hχ hzero hη
  obtain ⟨P,hp,he⟩ := finite_approximation S v a ha hac (half_pos hδ)
  refine ⟨P,hp,fun s => ?_⟩
  have hu := (finite_norm S _ (fun i => (v i).mem.smul (a i s))).1
  have htarget : MemX (χ s • W s) := by
    by_cases hs : s ∈ window
    · exact (hw.mem s hs).smul _
    · rw [hzero s hs,zero_smul]
      exact memX_zero
  refine (mul_le_mul_of_nonneg_left (xNorm_triangle (P.U_mem s) hu htarget) (by positivity)).trans ?_
  rw [mul_add]
  have hb : (1+s^2) * |χ s| ≤ B :=
    (le_abs_self _).trans ((hc s).trans (le_max_left _ _))
  have h := mul_le_mul_of_nonneg_left (hi s) (show 0 ≤ 1+s^2 by positivity)
  rw [← mul_assoc] at h
  have hbη : B * η = δ/2 := mul_div_cancel₀ _ hB.ne'
  exact (add_le_add (he s) ((h.trans (mul_le_mul_of_nonneg_right hb hη.le)).trans_eq hbη)).trans_eq
    (add_halves _)

end BoltzmannBlowup.Fluid.PlaneApprox
