module

public import BoltzmannBlowup.Schwartz.ContinuationDiscount

/-!
# A maximum principle for the continuation argument

For `rem:schwartz`, multiply the weighted solution of (1.1) by the
integrating factor from `ContinuationDiscount`. If the product exceeds
its initial majorant, it attains a positive maximum on a compact slab
at a positive time. Along the characteristic through this point the
left derivative is nonnegative, even at the final time of the slab.
The static gain estimate cancels the loss at that point and gives a
strictly negative derivative. The result is `weighted_maximum`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Continuation

/-- Upper bound for the weighted collision operator at a phase maximum. -/
def GrowthBound (k : Kernel) (f : Gas) (p C : ℝ) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z : Vel × Vel, (∀ w, value p f t w ≤ value p f t z) →
    bracket z.2 ^ p * collisionRhs k f t z.1 z.2 ≤
      value p f t z * (C * majorant (degree k) f t)

variable {k : Kernel} {f : Gas} {p C t T : ℝ}

/-- At the maximum the coefficient of the loss in the gain bound
matches the loss in the equation exactly. -/
theorem growth_of_gain (hG : ContinuationGain k) (hf : ClassicalBeforeFocus k f) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ C : ℝ, 0 ≤ C ∧ GrowthBound k f (↑(2*n : ℕ)) C := by
  obtain ⟨N,hN⟩ := hG
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨C,hC,hg⟩ := hN n hn
  refine ⟨C,hC,fun t ht z hmax => ?_⟩
  have hu : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le,ht.2⟩
  have hc : Continuous (f t z.1) :=
    hf.continuous.comp_continuous (f := fun v => (t,z.1,v))
      (by fun_prop) (fun _ => ⟨hu,mem_univ _⟩)
  obtain ⟨hi,hl⟩ := hf.collision t ht z.1 z.2
  have h := hg f t z.1 z.2 (value (↑(2*n : ℕ)) f t z) (majorant (degree k) f t)
    (value_nonneg hf _ hu z) (zero_le_one.trans (one_le_majorant ..))
    hc hl hi (hf.nonneg t hu z.1) (fun w => by
      simpa only [value,Real.rpow_natCast] using hmax (z.1,w))
    (fun w => value_le_majorant hf _ hu (z.1,w))
  simp only [value,Real.rpow_natCast,collisionRhs] at h ⊢
  linarith only [h]

private theorem derivative_nonneg {g : ℝ → ℝ} {D : ℝ} (ht : 0 < t)
    (hd : HasDerivAt g D t) (h : ∀ s ∈ Icc (0 : ℝ) t, g s ≤ g t) : 0 ≤ D := by
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1 ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (h s ⟨hs.1.le,hs.2.le⟩)) (sub_nonpos.mpr hs.2.le)

private theorem contradiction_at_maximum (hf : ClassicalBeforeFocus k f) (hg : GrowthBound k f p C)
    (ht : t ∈ Ioo (0 : ℝ) 1) (z : Vel × Vel) (hp : 0 < value p f t z)
    (hmax : ∀ s ∈ Icc (0 : ℝ) t, ∀ w,
      discount k f C s * value p f s w ≤ discount k f C t * value p f t z) : False := by
  have hd := discount_pos k f C t
  have hh : ∀ w, value p f t w ≤ value p f t z :=
    fun w => le_of_mul_le_mul_left (hmax t ⟨ht.1.le,le_rfl⟩ w) hd
  have hb := hg t ht z hh
  let y := z.1 - t • z.2
  have he : y + t • z.2 = z.1 := sub_add_cancel _ _
  have h₁ := (hf.equation t ht y z.2).const_mul (bracket z.2 ^ p)
  have h₂ := (discount_deriv hf C ht).mul h₁
  rw [he] at h₂
  have h₃ := derivative_nonneg ht.1 h₂ (fun s hs => by
    simp only [Pi.mul_apply,he]
    exact hmax s hs (y + s • z.2,z.2))
  have h₄ := mul_le_mul_of_nonneg_left hb hd.le
  have h₅ := mul_pos (mul_pos hd hp)
    (zero_lt_one.trans_le (one_le_majorant (degree k) f t))
  unfold value at h₄ h₅
  linarith only [h₃,h₄,h₅]

private theorem large_maximum (hf : ClassicalBeforeFocus k f) (hC : 0 ≤ C)
    (hT : T ∈ Ico (0 : ℝ) 1) (z : Vel × Vel)
    (hz : majorant p f 0 < discount k f C T * value p f T z) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ x, 0 < value p f t x ∧
      ∀ s ∈ Icc (0 : ℝ) t, ∀ w,
        discount k f C s * value p f s w ≤ discount k f C t * value p f t x := by
  let G := fun q : ℝ × Vel × Vel => discount k f C q.1 * value p f q.1 q.2
  obtain ⟨R,hR,hb⟩ := value_bound hf p hT
  let K := Metric.closedBall (0 : Vel × Vel) R
  have hsub : Icc (0 : ℝ) T ⊆ Ico 0 1 := fun _ h => ⟨h.1,h.2.trans_lt hT.2⟩
  have hun (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (w : Vel × Vel) :
      G (s,w) ≤ value p f s w :=
    mul_le_of_le_one_left (value_nonneg hf p (hsub hs) w) (discount_le_one k f hC hs.1)
  have hout (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (w : Vel × Vel) (hw : w ∉ K) :
      G (s,w) ≤ majorant p f 0 :=
    (hun s hs w).trans (((hb s hs w).2 hw).trans (one_le_majorant ..))
  have hT' : T ∈ Icc (0 : ℝ) T := ⟨hT.1,le_rfl⟩
  have hzK : z ∈ K := by_contra fun h => hz.not_ge (hout T hT' z h)
  have hfst : MapsTo Prod.fst (Icc (0 : ℝ) T ×ˢ K) (Icc 0 T) := fun _ h => h.1
  have hc : ContinuousOn G (Icc (0 : ℝ) T ×ˢ K) :=
    ((discount_continuous hf C hT).comp continuousOn_fst hfst).mul
      ((value_continuous hf p).mono (prod_mono hsub (subset_univ _)))
  have hK : IsCompact (Icc (0 : ℝ) T ×ˢ K) := isCompact_Icc.prod (isCompact_closedBall _ R)
  have hz' : (T,z) ∈ Icc (0 : ℝ) T ×ˢ K := ⟨hT',hzK⟩
  obtain ⟨⟨t,x⟩,⟨ht,_⟩,hmax⟩ := hK.exists_isMaxOn ⟨_,hz'⟩ hc
  have hgt : majorant p f 0 < G (t,x) := hz.trans_le (hmax hz')
  have ht₀ : 0 < t := by
    refine lt_of_le_of_ne ht.1 (fun he => ?_)
    subst t
    exact hgt.not_ge ((hun 0 ht x).trans (value_le_majorant hf p (hsub ht) x))
  have hp := (zero_lt_one.trans_le (one_le_majorant p f 0)).trans hgt
  refine ⟨t,⟨ht₀,ht.2.trans_lt hT.2⟩,x,hp.trans_le (hun t ht x),fun s hs w => ?_⟩
  have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1,hs.2.trans ht.2⟩
  by_cases hw : w ∈ K
  · exact hmax (show (s,w) ∈ Icc (0 : ℝ) T ×ˢ K from ⟨hs',hw⟩)
  exact (hout s hs' w hw).trans hgt.le

/-- The discounted weighted solution never exceeds its initial majorant. -/
theorem weighted_maximum (hf : ClassicalBeforeFocus k f) (hC : 0 ≤ C)
    (hg : GrowthBound k f p C) (ht : t ∈ Ico (0 : ℝ) 1) (z : Vel × Vel) :
    discount k f C t * value p f t z ≤ majorant p f 0 := by
  by_contra! hz
  obtain ⟨s,hs,x,hx,hmax⟩ := large_maximum hf hC ht z hz
  exact contradiction_at_maximum hf hg hs x hx hmax

end BoltzmannBlowup.Continuation
