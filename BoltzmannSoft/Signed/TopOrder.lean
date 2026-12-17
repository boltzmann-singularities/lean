module

public import BoltzmannSoft.Signed.Maximum

/-!
# Comparing physical partial derivatives with derivatives along characteristics

Section 2.4 after `eq:product` (2.8) uses the bounded coefficients of free
transport. Theorems `signedMaximum_controls` and `signedMaximum_le` give
both directions of the comparison with the exact weight Zⱼ. The factor
12 at each order accounts for six coordinates and the norm of the shear.
-/

@[expose] public section
noncomputable section

open Set

namespace BoltzmannSoft.Regular

variable {d t B : ℝ} {n j : ℕ} {k : Kernel}

private theorem forward_cost (ht : t ∈ Icc (0:ℝ) 1) (l : List Phase) :
    ((l.map (backward (-t))).map norm).prod ≤ 2 ^ l.length * (l.map norm).prod := by
  have ha (z : Phase) : ‖backward (-t) z‖ ≤ 2 * ‖z‖ := by
    rw [backward_apply, Prod.norm_def]
    apply max_le
    · refine (norm_sub_le z.1 ((-t) • z.2)).trans ?_
      rw [norm_smul,norm_neg,Real.norm_of_nonneg ht.1]
      linarith only [norm_fst_le z,norm_snd_le z,mul_le_of_le_one_left (norm_nonneg z.2) ht.2]
    · exact (norm_snd_le z).trans (by linarith only [norm_nonneg z])
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ]
    exact (mul_le_mul (ha v) ih (prod_nonneg _) (by positivity)).trans_eq (by ring)

private theorem physical_norm (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (n j : ℕ) (ht : t ∈ Ico (0:ℝ) 1) (z : Phase) :
    ‖iteratedFDeriv ℝ j (signedSlice k d n t) z‖ ≤
      6 ^ j * (signedMaximum k d n j t * paperWeight k j t z.1 z.2) := by
  have hw : 0 < paperWeight k j t z.1 z.2 := Z_pos ..
  refine coordinate_norm_le _ (mul_nonneg (signedMaximum_nonneg k hd hs n j ht) hw.le) ?_
  intro r
  rw [iteratedFDeriv_mixed (signedSlice_smooth k hd hs n ht)]
  exact (div_le_iff₀ hw).mp
    (le_csSup (signedQuotient_bounded k hd hs n j ht) (mem_range_self (r,z)))

/-- The maximum of the physical coordinate derivatives at one order controls
all characteristic derivatives of that same order, without derivative loss. -/
theorem signedMaximum_controls (k : Kernel) (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (n j : ℕ) (ht : t ∈ Ico (0:ℝ) 1) (l : List Phase) (hl : l.length = j) :
    PaperJet k (signedField k d n) t (12 ^ j * signedMaximum k d n j t) l := by
  intro z
  have he : signedField k d n t = fun w => signedSlice k d n t (backward (-t) w) := by
    funext w
    simp only [signedSlice, signedField, moving, backward_apply, neg_smul, sub_neg_eq_add]
  have hm := signedMaximum_nonneg k hd hs n j ht
  have hw := Z_pos k j (1/2) z
  have hw' : paperWeight k j t (backward (-t) z).1 (backward (-t) z).2 = Z k j (1/2) z := by
    simp only [paperWeight, backward_apply, neg_smul, sub_neg_eq_add, add_sub_cancel_right, Prod.mk.eta]
  have h := physical_norm k hd hs n j ht (backward (-t) z)
  rw [hw'] at h
  have hc := forward_cost ⟨ht.1,ht.2.le⟩ l
  rw [hl] at hc
  unfold jet
  rw [he,mixed_backward,hl]
  have hx := mixed_abs_le_norm (signedSlice_smooth k hd hs n ht)
    (l.map (backward (-t))) (backward (-t) z)
  rw [List.length_map,hl] at hx
  refine (hx.trans (mul_le_mul h hc (prod_nonneg _) (by positivity))).trans_eq ?_
  rw [show (12:ℝ) = 6 * 2 by norm_num, mul_pow]
  ring

/-- A common bound on moving derivatives gives a bound on Mⱼⁿ. -/
theorem signedMaximum_le (hB : 0 ≤ B) (ht : t ∈ Icc (0:ℝ) 1)
    (h : ∀ l : List Phase, l.length = j → PaperJet k (signedField k d n) t B l) :
    signedMaximum k d n j t ≤ 2 ^ j * B := by
  refine csSup_le (range_nonempty _) (forall_mem_range.mpr fun p => ?_)
  let l := coordinates p.1
  have hl : l.length = j := coordinates_length _
  have hc := backward_cost ht l
  rw [hl,coordinates_prod,mul_one] at hc
  have hn : (l.map (backward t)).length = j := by rw [List.length_map,hl]
  have hx := h _ hn (backward t p.2)
  rw [hn] at hx
  change |InitialChain.mixed (signedSlice k d n t) l p.2| / Z k j (1/2) (backward t p.2) ≤ _
  rw [signedSlice_eq,mixed_backward]
  refine (div_le_iff₀ (Z_pos ..)).mpr (hx.trans ?_)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hB) (Z_pos ..).le).trans_eq
    (by ring)

end BoltzmannSoft.Regular
