module

public import BoltzmannBlowup.Signed.Uniform
public import BoltzmannBlowup.Mild.Continuity

/-!
# Uniform two-profile estimate for the collision term

End of §2.5 after `eq:product` (2.7). The proof keeps the two velocity
profiles when multiplying the differentiated factors. The majorant in
`collision_jet_uniform` absorbs the discrepancy in the width by a small
loss of Gaussian decay. `collision_phase_bound_uniform` gives the estimate
in physical coordinates with the quantifier over the potential inside
the bound.
-/

@[expose] public section
noncomputable section

open Set

namespace BoltzmannBlowup.Regular

variable {T : ℝ}

private theorem buffer (hT : T < 1) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : Kernel, ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold →
      ∀ f : Gas, IsMildFixedPoint k d f → ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length ≤ j →
        JetBound (moving f) t (fun i => sharpWeight k i 0 (3/8)) B l := by
  obtain ⟨C,hC,H⟩ := uniform_jet hT j
  choose A _ h using paper_sharp
  obtain ⟨B,hB⟩ := ((Set.finite_Iic j).image A).bddAbove
  refine ⟨C * |B|,by positivity,fun k d hd hs f hf t ht l hl z => ?_⟩
  have h₁ : A l.length ≤ |B| := (hB ⟨_,hl,rfl⟩).trans (le_abs_self B)
  have h₂ := (h l.length k t (ht.2.trans hT.le) z).trans
    (mul_le_mul_of_nonneg_right h₁ (sharpWeight_pos ..).le)
  exact (H k d hd hs f hf t ht l hl z).trans
    ((mul_le_mul_of_nonneg_left h₂ (mul_nonneg hC (prod_nonneg l))).trans_eq (by ring))

/-- The differentiated collision operator on characteristics has two
factors of the velocity profile, uniformly on the entire kernel interval. -/
theorem collision_jet_uniform (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Kernel, ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold →
      ∀ f : Gas, IsMildFixedPoint k d f → ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length = j → ∀ z,
      |jet (collision k (moving f)) l t z| ≤
        C * (l.map norm).prod * (profile k z.2 * sharpWeight k j 0 (1/4) z) := by
  obtain ⟨A,hA,ha⟩ := sharp_product_uniform j 0 hT (c := 1/4) (c' := 3/8) le_rfl (by norm_num)
  obtain ⟨B,hB,hb⟩ := buffer hT j
  obtain ⟨I,hI,hi⟩ := partner_integral hT
  refine ⟨2 ^ (j+1) * B * (B+B) * A * I,by positivity,fun k d hd hs f hf t ht l hl z => ?_⟩
  have hj := moving_jets hf ((hf.continuousOn hd hs).mono (fun _ hp => hp.1)) hT
  have h₁ := hb k d hd hs f hf t ht
  have h₂ := mul_pos (profile_pos k z.2) (sharpWeight_pos k j 0 (1/4) z)
  obtain ⟨hi',hi''⟩ := hi t ht.2 z
  refine (hj.collision_majorant hT ht k (W := fun i => sharpWeight k i 0 (3/8))
    (fun i w => (sharpWeight_pos ..).le) hB hB
    (fun r hr => h₁ r (by omega)) (fun r hr => h₁ r hr.le) l hl z
    (mul_nonneg hA h₂.le) ?_ hi' hi'').trans_eq (by ring)
  exact fun i m h S p => ha k i m 0 0 h le_rfl S t ht.2 z p

/-- The estimate for every mixed phase derivative of the physical collision
operator, with a constant depending only on the time slab and order j. -/
theorem collision_phase_bound_uniform (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Kernel, ∀ d : ℝ, 0 < d → d ≤ SmallData.threshold →
      ∀ f : Gas, IsMildFixedPoint k d f → ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length = j → ∀ z,
      |InitialChain.mixed
          (fun w => gain k f f t w.1 w.2 - f t w.1 w.2 * loss k f t w.1 w.2) l z| ≤
        C * (l.map norm).prod * (profile k z.2 ^ 2 * width k z.2 ^ j *
          Real.exp (-(‖focusY t z.1 z.2‖ ^ 2)/4)) := by
  obtain ⟨C,hC,H⟩ := collision_jet_uniform hT j
  refine ⟨C * 2 ^ j,by positivity,fun k d hd hs f hf t ht l hl z => ?_⟩
  have h := H k d hd hs f hf
  have he : (fun w : Phase => gain k f f t w.1 w.2 - f t w.1 w.2 * loss k f t w.1 w.2) =
      fun w => collision k (moving f) t (backward t w) := by
    funext w
    simp only [collision,Pi.sub_apply,outgoing_eq,incoming_eq,moving,backward,sub_add_cancel]
  rw [he,mixed_backward]
  have hb := backward_cost ⟨ht.1,ht.2.trans hT.le⟩ l
  rw [hl] at hb
  refine (h t ht (l.map (backward t)) (by simp [hl]) (backward t z)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC)
    (mul_nonneg (profile_pos ..).le (sharpWeight_pos ..).le)).trans_eq ?_
  rw [sharpWeight,tailOrder,Y_backward]
  change C * _ * (profile k z.2 * (profile k z.2 * width k z.2 ^ j * bracket z.2 ^ 0 * _)) = _
  ring_nf

end BoltzmannBlowup.Regular
