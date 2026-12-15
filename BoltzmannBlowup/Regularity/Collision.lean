module

public import BoltzmannBlowup.Regularity.Equation
public import BoltzmannBlowup.Regularity.Difference

/-!
# Commuting mixed differences with the collision operator

In §2.5, `eq:product` (2.7) is applied to the expansion by the product
rule. Each term has at most one factor of top order. We keep a parameter
`δ` in the difference estimates so the top-order constant is known to be
finite before using the equation. The bound is uniform as `δ` decreases.
The resulting estimate is `collision_estimate`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannBlowup.Regular

/-- Bound for the top order at time `t`, regularised by `δ` for small steps. -/
def Estimate (k : Kernel) (F : Field) (n : ℕ) (c δ D t : ℝ) : Prop :=
  ∀ l : List Phase, l.length = n → Small l → ∀ z : Phase,
    |diff (F t) l z| ≤ D * ((l.map norm).prod + δ) * Z k n c t z

/-- Lower order bounds at all the translations needed by the product rule. -/
def Lower (k : Kernel) (F : Field) (n : ℕ) (c B t : ℝ) : Prop :=
  ∀ l : List Phase, l.length < n ∨ l.length = 0 → Small l → ∀ z s : Phase, ‖s‖ ≤ (n : ℝ) →
    |diff (F t) l (z+s)| ≤ B * (l.map norm).prod * Z k l.length c t z

variable {k : Kernel} {F : Field} {d T c δ D B t : ℝ} {f : Gas} {n : ℕ}

private theorem diff_product (hD : 0 ≤ D) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hl : Lower k F n c B t) (he : Estimate k F n c δ D t)
    (x y : Phase) {a b : List Phase} (ha : Small a) (hb : Small b)
    (hn : a.length + b.length = n) (s : Phase) (hs : ‖s‖ ≤ (b.length : ℝ)) :
    |diff (F t) a (x+s) * diff (F t) b y| ≤
      B * (D + B) * ((a.map norm).prod * (b.map norm).prod + δ) *
        (Z k a.length c t x * Z k b.length c t y) := by
  have hap := prod_nonneg a
  have hbp := prod_nonneg b
  have hzx := Z_pos k a.length c t x
  have hzy := Z_pos k b.length c t y
  have hs' : ‖s‖ ≤ (n : ℝ) := hs.trans (Nat.cast_le.mpr (by omega))
  have h₁ (h : a.length < n ∨ a.length = 0) := hl a h ha x s hs'
  have h₂ (h : b.length < n ∨ b.length = 0) :
      |diff (F t) b y| ≤ B * (b.map norm).prod * Z k b.length c t y := by
    simpa only [add_zero] using hl b h hb y 0 (by simp)
  rw [abs_mul]
  by_cases hao : a.length = n
  · have hb₀ : b.length = 0 := by omega
    have hs₀ : s = 0 := norm_eq_zero.mp (le_antisymm (by simpa only [hb₀,Nat.cast_zero] using hs) (norm_nonneg _))
    have hbp' : (b.map norm).prod = 1 := by simp [List.length_eq_zero_iff.mp hb₀]
    rw [hs₀, add_zero]
    refine (mul_le_mul (he a hao ha x) (h₂ (.inr hb₀)) (abs_nonneg _)
      (mul_nonneg (by positivity) (Z_pos _ _ _ _ _).le)).trans ?_
    simp only [← hao, hbp', mul_one]
    calc
      _ = B * D * ((a.map norm).prod + δ) * (Z k a.length c t x * Z k b.length c t y) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hB
  · have ha' : a.length < n := by omega
    by_cases hbo : b.length = n
    · have ha₀ : a.length = 0 := by omega
      have hap' : (a.map norm).prod = 1 := by simp [List.length_eq_zero_iff.mp ha₀]
      refine (mul_le_mul (h₁ (.inl ha')) (he b hbo hb y) (abs_nonneg _) (by positivity)).trans ?_
      simp only [← hbo, hap', one_mul]
      calc
        _ = B * D * ((b.map norm).prod + δ) * (Z k a.length c t x * Z k b.length c t y) := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hB
    · have hb' : b.length < n := by omega
      refine (mul_le_mul (h₁ (.inl ha')) (h₂ (.inl hb')) (abs_nonneg _) (by positivity)).trans ?_
      calc
        _ = B * B * ((a.map norm).prod * (b.map norm).prod) *
            (Z k a.length c t x * Z k b.length c t y) := by ring
        _ ≤ _ := by
          gcongr
          · exact le_add_of_nonneg_left hD
          · exact le_add_of_nonneg_right hδ

private theorem diff_integrand (hD : 0 ≤ D) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hl : Lower k F n c B t) (he : Estimate k F n c δ D t)
    (S : Split) (z : Phase) (p : CollisionSpace) {M : ℝ}
    (hM : ∀ i j : ℕ, i + j = n →
      speed k p.1 * (Z k i c t (shift t z (S.left p)) * Z k j c t (shift t z (S.right p))) ≤ M)
    (l : List Phase) (hn : l.length = n) (hs : Small l) :
    |diff (fun w => multiplier k p * pair S F F t w p) l z| ≤
      2 ^ n * (B * (D + B) * ((l.map norm).prod + δ) * M) := by
  let H := fun w => multiplier k p * F t (shift t w (S.left p))
  let G := fun w => F t (shift t w (S.right p))
  have hprod : (fun w => multiplier k p * pair S F F t w p) = (fun w => H w * G w) := by
    funext w
    exact (mul_assoc ..).symm
  rw [hprod, ← hn]
  apply diff_pair_le H G l hs z
  intro a b ha hb hlen hp s hs'
  have hlen' := hlen.trans hn
  have hm := hM a.length b.length hlen'
  have h₀ : 0 ≤ multiplier k p := Real.rpow_nonneg (norm_nonneg _) _
  have h₁ : diff H a (z+s) =
      multiplier k p * diff (F t) a (shift t z (S.left p) + s) := by
    unfold H shift
    rw [diff_const_mul, diff_shift, add_right_comm]
  have h₂ : diff G b z = diff (F t) b (shift t z (S.right p)) := by
    unfold G shift
    rw [diff_shift]
  rw [h₁, h₂, mul_assoc, abs_mul, abs_of_nonneg h₀]
  have hh := diff_product hD hB hδ hl he (shift t z (S.left p)) (shift t z (S.right p))
    ha hb hlen' s hs'
  rw [hp] at hh
  refine (mul_le_mul_of_nonneg_left hh h₀).trans ?_
  rw [mul_left_comm]
  have := prod_nonneg l
  exact mul_le_mul_of_nonneg_left hm (by positivity)

/-- Absolute convergence of both collision forms on a phase slice. -/
def PairIntegrable (k : Kernel) (F : Field) (t : ℝ) : Prop :=
  ∀ (w : Phase) (S : Split), S = outgoing ∨ S = incoming →
    Integrable (fun p => multiplier k p * pair S F F t w p) collisionMeasure

/-- Uniform version of the nonlinear difference estimate. The constant
works for every iterate with the same bounds at lower orders. -/
theorem uniform_collision_estimate (k : Kernel) (hT : T < 1)
    (hc : 1 / 2 ≤ c) (n : ℕ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Field) (t : ℝ), t ≤ T →
      PairIntegrable k F t → Lower k F n c B t →
      ∀ δ D : ℝ, 0 ≤ δ → 0 ≤ D → Estimate k F n c δ D t →
      ∀ l : List Phase, l.length = n → Small l → ∀ z,
      |diff (collision k F t) l z| ≤
        C * (D + B) * ((l.map norm).prod + δ) * QWeight k n c t z := by
  obtain ⟨A, ha, hA⟩ := product_bound k n hT hc
  obtain ⟨M, hM, hm⟩ := partner_integral hT
  let R := 2 ^ n * B * A * M
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨2 * R, by positivity, fun F t ht hiF hl δ D hδ hD he l hn hs z => ?_⟩
  obtain ⟨hi, hb⟩ := hm t ht z
  have hu (S : Split) (hS : S = outgoing ∨ S = incoming) :
      |diff (bilinear S (multiplier k) F F t) l z| ≤
        R * (D + B) * ((l.map norm).prod + δ) * QWeight k n c t z := by
    let L := 2 ^ n * (B * (D + B) * ((l.map norm).prod + δ) * (A * QWeight k n c t z))
    have h₀ := QWeight_nonneg k n c t z
    have := prod_nonneg l
    have hL : 0 ≤ L := by unfold L; positivity
    let U := fun (p : CollisionSpace) (w : Phase) =>
      multiplier k p * pair S F F t w p
    have hI : ∀ w, Integrable (fun p => U p w) collisionMeasure :=
      fun w => hiF w S hS
    have hP (p : CollisionSpace) : ‖diff (U p) l z‖ ≤ L * partnerGaussian t z p := by
      rw [Real.norm_eq_abs]
      exact (diff_integrand hD hB hδ hl he S z p
        (fun i j hij => hA i j hij S t ht z p) l hn hs).trans_eq (by unfold L; ring)
    change |diff (fun w => ∫ p, U p w ∂collisionMeasure) l z| ≤ _
    rw [diff_integral hI, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hi.const_mul L) (Eventually.of_forall hP)).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hb hL).trans_eq (by unfold L R; ring)
  change |diff (fun w => bilinear outgoing (multiplier k) F F t w -
    bilinear incoming (multiplier k) F F t w) l z| ≤ _
  rw [diff_sub]
  exact (abs_sub _ _).trans ((add_le_add (hu outgoing (.inl rfl)) (hu incoming (.inr rfl))
    ).trans_eq (by ring))

/-- Nonlinear term in the evolution of mixed differences. The constant
is independent of the top-order bound, the regularisation and the steps. -/
theorem collision_estimate (hf : IsMildFixedPoint k d f) (hT : T < 1)
    (hc : 1 / 2 ≤ c) (n : ℕ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t ≤ T → Lower k (moving f) n c B t →
      ∀ δ D : ℝ, 0 ≤ δ → 0 ≤ D → Estimate k (moving f) n c δ D t →
      ∀ l : List Phase, l.length = n → Small l → ∀ z,
      |diff (collision k (moving f) t) l z| ≤
        C * (D + B) * ((l.map norm).prod + δ) * QWeight k n c t z := by
  obtain ⟨C, hC, h⟩ := uniform_collision_estimate k hT hc n hB
  exact ⟨C, hC, fun t ht => h (moving f) t ht (integrable_pair hf (ht.trans_lt hT))⟩

end BoltzmannBlowup.Regular
