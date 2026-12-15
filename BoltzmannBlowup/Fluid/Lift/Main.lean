module

public import BoltzmannBlowup.Fluid.Lift.Partition

/-!
# A dense right inverse for the free current

Section §3, `sec:inverse`, `eq:lift`, `eq:liftdecay` and `eq:net`.
The theorem `approximation` supplies a single packet to approximate
a continuous solenoidal X-trajectory on the time window after a smooth
time cut-off. Its error is uniform on the whole line with the quadratic
time weight, as required by the subsequent dyadic construction.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.Lift

private theorem weight_bound {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hzero : ∀ s, s ∉ window → χ s = 0) :
    ∃ C > (0:ℝ), ∀ s, (1+s^2) * |χ s| ≤ C := by
  let g := fun s => (1+s^2) * |χ s|
  have hg : Continuous g := by have := hχ.continuous; unfold g; fun_prop
  have hc : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact (show IsCompact window from isCompact_Icc)
    intro s hs
    by_contra hn
    exact hs (by simp [g, hzero s hn])
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hg
  refine ⟨max C 1, lt_max_of_lt_right zero_lt_one, fun s => ?_⟩
  exact (le_abs_self _).trans ((hC s).trans (le_max_left _ _))

/-- Existence of lifts with small uniform weighted error for every admissible trajectory. -/
theorem approximation : Approximation := by
  intro W χ hχ hz hm hf ht δ hδ
  have hw : Trajectory W := ⟨hm,hf,ht⟩
  have hzero (s : ℝ) (hs : s ∉ window) : χ s = 0 :=
    hz s (fun h => hs (Ioo_subset_Icc_self h))
  obtain ⟨C,hC,hb⟩ := weight_bound hχ hzero
  let η := δ/2/C
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨S,v,a,ha,hc,hi⟩ := interpolate hw hχ hzero hη
  obtain ⟨P,hp⟩ := finite_approximation S v a ha hc (δ/2) (half_pos hδ)
  refine ⟨P, fun s => ?_⟩
  have hu := (finite_norm S _ (fun i => (v i).mem.smul (a i s))).1
  have htarget : MemX (χ s • W s) := by
    by_cases hs : s ∈ window
    · exact (hw.mem s hs).smul _
    · rw [hzero s hs, zero_smul]
      exact memX_zero
  refine (mul_le_mul_of_nonneg_left (xNorm_triangle (P.U_mem s) hu htarget) (by positivity)).trans ?_
  rw [mul_add]
  have h₁ := mul_le_mul_of_nonneg_left (hi s) (show 0 ≤ 1+s^2 by positivity)
  rw [← mul_assoc] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (hb s) hη.le)
  have he : C * η = δ/2 := mul_div_cancel₀ _ hC.ne'
  exact (add_le_add (hp s) (h₂.trans_eq he)).trans_eq (add_halves _)

end BoltzmannBlowup.Fluid.Lift
