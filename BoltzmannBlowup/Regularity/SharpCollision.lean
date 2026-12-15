module

public import BoltzmannBlowup.Regularity.SharpProduct

/-!
# The exact two-tail estimate for mixed collision differences

In the estimate following `eq:product` (2.7) in §2.5, `sharp_collision`
keeps both profiles for the nonlinear term. The momentum translations
of the finite-difference product rule cost a small change of Gaussian
rate. An arbitrary extra power at the top order occurs on at most one
side of a product.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter

namespace BoltzmannBlowup.Regular

/-- Difference bounds up to order `n`, at all translations encountered
in the product rule. The power lost at order `j` is `e j`. -/
def ShiftedSharp (k : Kernel) (T : ℝ) (F : Field) (n : ℕ) (e : ℕ → ℕ) (c B : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length ≤ n → Small l → ∀ z s : Phase, ‖s‖ ≤ (n : ℝ) →
    |diff (F t) l (z+s)| ≤ B * (l.map norm).prod * sharpWeight k l.length (e l.length) c z

variable {k : Kernel} {T t d c B : ℝ} {F : Field} {f : Gas} {n m : ℕ} {e : ℕ → ℕ}

private theorem shifted_sharp {ι : Type*} {G : ι → Field}
    (h₀ : 0 ≤ T) (hc : 1/4 ≤ c) (hc' : c < (7-T)/8)
    (h : ∀ j ≤ n, UniformSharp k T G j (e j)) :
    ∃ B, 0 ≤ B ∧ ∀ a, ShiftedSharp k T (G a) n e c B := by
  obtain ⟨b,hcb,hb⟩ := exists_between hc'
  have h₁ (j : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ (j ≤ n → ∀ a, ∀ t ∈ Icc 0 T, ∀ l : List Phase,
      l.length = j → Small l → ∀ z s : Phase, ‖s‖ ≤ (n : ℝ) →
      |diff (G a t) l (z+s)| ≤ A * (l.map norm).prod * sharpWeight k j (e j) c z) := by
    by_cases hj : j ≤ n
    · obtain ⟨A,hA,ha⟩ := h j hj b (hc.trans hcb.le) hb
      obtain ⟨D,hD,hd⟩ := sharp_shift k j (e j) (Nat.cast_nonneg n) hc hcb
        (by linarith only [hb,h₀])
      refine ⟨A*D,by positivity,fun _ a t ht l hl hs z s hs' => (ha a t ht l hl hs _).trans ?_⟩
      exact (mul_le_mul_of_nonneg_left (hd z s hs') (mul_nonneg hA (prod_nonneg l))).trans_eq (by ring)
    · exact ⟨0,le_rfl,fun h' => (hj h').elim⟩
  choose A hA ha using h₁
  obtain ⟨C,hC⟩ := ((Set.finite_Iic n).image A).bddAbove
  have hle (i : ℕ) (hi : i ≤ n) : A i ≤ C := hC ⟨i,hi,rfl⟩
  refine ⟨C,(hA 0).trans (hle _ (Nat.zero_le _)),fun a t ht l hl hs z s hs' => ?_⟩
  refine (ha l.length hl a t ht l rfl hs z s hs').trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hle _ hl) (prod_nonneg l))
    (sharpWeight_pos ..).le

private theorem integrand_bound (h : ShiftedSharp k T F n e c B)
    (ht : t ∈ Icc 0 T) (S : Split) (z : Phase) (p : CollisionSpace) {M : ℝ}
    (hM : ∀ i j : ℕ, i + j = n →
      multiplier k p * (sharpWeight k i (e i) c (shift t z (S.left p)) *
        sharpWeight k j (e j) c (shift t z (S.right p))) ≤ M)
    (l : List Phase) (hl : l.length = n) (hs : Small l) :
    |diff (fun w => multiplier k p * pair S F F t w p) l z| ≤
      2 ^ n * (B^2 * (l.map norm).prod * M) := by
  let U := fun w => multiplier k p * F t (shift t w (S.left p))
  let V := fun w => F t (shift t w (S.right p))
  have he : (fun w => multiplier k p * pair S F F t w p) = fun w => U w * V w := by
    funext w
    exact (mul_assoc ..).symm
  rw [he,← hl]
  apply diff_pair_le U V l hs z
  intro a b ha hb hn hp s hs'
  have hij := hn.trans hl
  have hm := hM a.length b.length hij
  have h₁ : diff U a (z+s) =
      multiplier k p * diff (F t) a (shift t z (S.left p) + s) := by
    unfold U shift
    rw [diff_const_mul,diff_shift,add_right_comm]
  have h₂ : diff V b z = diff (F t) b (shift t z (S.right p)) := by
    unfold V shift
    rw [diff_shift]
  have hm₀ : 0 ≤ multiplier k p := speed_nonneg k p.1
  have hu := h t ht a (by omega) ha (shift t z (S.left p)) s
    (hs'.trans (Nat.cast_le.mpr (by omega)))
  have hv := h t ht b (by omega) hb (shift t z (S.right p)) 0 (by simp)
  rw [add_zero] at hv
  have hu₀ := (abs_nonneg _).trans hu
  rw [h₁,h₂,mul_assoc,abs_mul,abs_of_nonneg hm₀,abs_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hu hv (abs_nonneg _) hu₀) hm₀).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (mul_nonneg (sq_nonneg B) (prod_nonneg l)))
  rw [← hp]
  exact le_of_eq (by ring)

/-- The two-tail bound for the nonlinear term, uniform over the input
family when the bounds at each order are uniform. -/
theorem uniform_sharp_collision {ι : Type*} {G : ι → Field}
    (hiF : ∀ a, ∀ t ∈ Icc 0 T, PairIntegrable k (G a) t)
    (h₀ : 0 ≤ T) (hT : T < 1)
    (hc : 1/4 ≤ c) (hc' : c < (7-T)/8)
    (h : ∀ i ≤ n, UniformSharp k T G i (e i)) (he : ∀ i j, i+j=n → e i + e j ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length = n → Small l → ∀ z,
      |diff (collision k (G a) t) l z| ≤
        C * (l.map norm).prod * (profile k z.2 * sharpWeight k n m c z) := by
  obtain ⟨b,hcb,hb⟩ := exists_between hc'
  obtain ⟨B,_,hB⟩ := shifted_sharp h₀ (hc.trans hcb.le) hb h
  obtain ⟨A,hA,ha⟩ := sharp_product k n m hT hc hcb
  obtain ⟨M,hM,hm⟩ := partner_integral hT
  let R := 2 ^ n * B^2 * A * M
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨2*R,by positivity,fun a t ht l hl hs z => ?_⟩
  obtain ⟨hi,hI⟩ := hm t ht.2 z
  have hu (S : Split) (hS : S = outgoing ∨ S = incoming) :
      |diff (bilinear S (multiplier k) (G a) (G a) t) l z| ≤
        R * (l.map norm).prod * (profile k z.2 * sharpWeight k n m c z) := by
    let L := 2 ^ n * (B^2 * (l.map norm).prod * (A * (profile k z.2 * sharpWeight k n m c z)))
    have hp := profile_pos k z.2
    have hw := sharpWeight_pos k n m c z
    have hn := prod_nonneg l
    have hL : 0 ≤ L := by unfold L; positivity
    let U := fun (p : CollisionSpace) (w : Phase) =>
      multiplier k p * pair S (G a) (G a) t w p
    have hU : ∀ w, Integrable (fun p => U p w) collisionMeasure :=
      fun w => hiF a t ht w S hS
    have hP (p : CollisionSpace) : ‖diff (U p) l z‖ ≤ L * partnerGaussian t z p := by
      rw [Real.norm_eq_abs]
      exact (integrand_bound (hB a) ht S z p
        (fun i j hij => ha i j (e i) (e j) hij (he i j hij) S t ht.2 z p) l hl hs).trans_eq
          (by unfold L; ring)
    change |diff (fun w => ∫ p, U p w ∂collisionMeasure) l z| ≤ _
    rw [diff_integral hU,← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hi.const_mul L) (Eventually.of_forall hP)).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hI hL).trans_eq (by unfold L R; ring)
  change |diff (fun w => bilinear outgoing (multiplier k) (G a) (G a) t w -
    bilinear incoming (multiplier k) (G a) (G a) t w) l z| ≤ _
  rw [diff_sub]
  exact (abs_sub _ _).trans ((add_le_add (hu outgoing (.inl rfl)) (hu incoming (.inr rfl))
    ).trans_eq (by ring))

/-- A prescribed loss of at most `m` powers of the bracket among the
inputs gives the same loss in the two-tail estimate for the output. -/
theorem sharp_collision (hf : IsMildFixedPoint k d f) (h₀ : 0 ≤ T) (hT : T < 1)
    (hc : 1/4 ≤ c) (hc' : c < (7-T)/8)
    (h : ∀ i ≤ n, Sharp k T (moving f) i (e i)) (he : ∀ i j, i+j=n → e i + e j ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length = n → Small l → ∀ z,
      |diff (collision k (moving f) t) l z| ≤
        C * (l.map norm).prod * (profile k z.2 * sharpWeight k n m c z) := by
  have hu : ∀ i ≤ n, UniformSharp k T (fun _ : Unit => moving f) i (e i) := by
    intro i hi a ha ha'
    obtain ⟨C, hC, H⟩ := h i hi a ha ha'
    exact ⟨C, hC, fun _ => H⟩
  obtain ⟨C,hC,H⟩ := uniform_sharp_collision
    (fun _ _ ht => integrable_pair hf (ht.2.trans_lt hT)) h₀ hT hc hc' hu he
  exact ⟨C, hC, H ()⟩

end BoltzmannBlowup.Regular
