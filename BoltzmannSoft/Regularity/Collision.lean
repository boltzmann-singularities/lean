module

public import BoltzmannSoft.Regularity.Equation
public import BoltzmannSoft.Regularity.Difference
public import BoltzmannSoft.Regularity.Product

/-!
# Commuting mixed differences with the collision operator

In §2.4, `eq:product` (2.8) is applied to the expansion by the product
rule. Each term has at most one factor of top order. We keep a parameter
`δ` in the difference estimates so the top-order constant is known to be
finite before using the equation. The bound is uniform as `δ` decreases.
The estimates are `collision_estimate` and `uniform_collision_estimate`.
The latter also applies to the signed iterates, with a common constant
for all normalised angular densities at fixed exponent.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannSoft.Regular

/-- Bound for the top order at time `t`, regularised by `δ` for small steps. -/
def Estimate (k : Kernel) (F : Field) (n : ℕ) (c δ D t : ℝ) : Prop :=
  ∀ l : List Phase, l.length = n → Small l → ∀ z : Phase,
    |diff (F t) l z| ≤ D * ((l.map norm).prod + δ) * Z k n c z

/-- Lower order bounds at all the translations needed by the product rule. -/
def Lower (k : Kernel) (F : Field) (n : ℕ) (c B t : ℝ) : Prop :=
  ∀ l : List Phase, l.length < n ∨ l.length = 0 → Small l → ∀ z s : Phase, ‖s‖ ≤ (n : ℝ) →
    |diff (F t) l (z+s)| ≤ B * (l.map norm).prod * Z k l.length c z

variable {k : Kernel} {F : Field} {d T c δ D B t : ℝ} {f : Gas} {n : ℕ}

private theorem diff_product (hD : 0 ≤ D) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hl : Lower k F n c B t) (he : Estimate k F n c δ D t)
    (x y : Phase) {a b : List Phase} (ha : Small a) (hb : Small b)
    (hn : a.length + b.length = n) (s : Phase) (hs : ‖s‖ ≤ (b.length : ℝ)) :
    |diff (F t) a (x+s) * diff (F t) b y| ≤
      B * (D + B) * ((a.map norm).prod * (b.map norm).prod + δ) *
        (Z k a.length c x * Z k b.length c y) := by
  have hap := prod_nonneg a
  have hbp := prod_nonneg b
  have hzx := Z_pos k a.length c x
  have hzy := Z_pos k b.length c y
  have hs' : ‖s‖ ≤ (n : ℝ) := hs.trans (Nat.cast_le.mpr (by omega))
  have h₁ (h : a.length < n ∨ a.length = 0) := hl a h ha x s hs'
  have h₂ (h : b.length < n ∨ b.length = 0) :
      |diff (F t) b y| ≤ B * (b.map norm).prod * Z k b.length c y := by
    simpa only [add_zero] using hl b h hb y 0 (by simp)
  rw [abs_mul]
  by_cases hao : a.length = n
  · have hb₀ : b.length = 0 := by omega
    have hs₀ : s = 0 := norm_eq_zero.mp (le_antisymm (by simpa only [hb₀,Nat.cast_zero] using hs) (norm_nonneg _))
    have hbp' : (b.map norm).prod = 1 := by simp [List.length_eq_zero_iff.mp hb₀]
    rw [hs₀, add_zero]
    refine (mul_le_mul (he a hao ha x) (h₂ (.inr hb₀)) (abs_nonneg _)
      (mul_nonneg (by positivity) (Z_pos _ _ _ _).le)).trans ?_
    simp only [← hao, hbp', mul_one]
    calc
      _ = B * D * ((a.map norm).prod + δ) * (Z k a.length c x * Z k b.length c y) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hB
  · have ha' : a.length < n := by omega
    by_cases hbo : b.length = n
    · have ha₀ : a.length = 0 := by omega
      have hap' : (a.map norm).prod = 1 := by simp [List.length_eq_zero_iff.mp ha₀]
      refine (mul_le_mul (h₁ (.inl ha')) (he b hbo hb y) (abs_nonneg _) (by positivity)).trans ?_
      simp only [← hbo, hap', one_mul]
      calc
        _ = B * D * ((b.map norm).prod + δ) * (Z k a.length c x * Z k b.length c y) := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hB
    · have hb' : b.length < n := by omega
      refine (mul_le_mul (h₁ (.inl ha')) (h₂ (.inl hb')) (abs_nonneg _) (by positivity)).trans ?_
      calc
        _ = B * B * ((a.map norm).prod * (b.map norm).prod) *
            (Z k a.length c x * Z k b.length c y) := by ring
        _ ≤ _ := by
          gcongr
          · exact le_add_of_nonneg_left hD
          · exact le_add_of_nonneg_right hδ

private theorem diff_integrand (hD : 0 ≤ D) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hl : Lower k F n c B t) (he : Estimate k F n c δ D t)
    (S : Split) (z : Phase) (p : CollisionSpace) {M : ℝ}
    (hM : ∀ i j : ℕ, i + j = n →
      multiplier k p * (Z k i c (shift t z (S.left p)) * Z k j c (shift t z (S.right p))) ≤ M)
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
  have h₀ : 0 ≤ multiplier k p := multiplier_nonneg k p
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

/-- Existence of both collision integrals at each base point. -/
def PairIntegrable (k : Kernel) (F : Field) (t : ℝ) : Prop :=
  ∀ z S, Integrable (fun p => multiplier k p * pair S F F t z p) collisionMeasure

/-- Uniform nonlinear difference estimate. The constant is independent
of the angular density, the field, the top-order bound, the regularisation
and the steps. -/
theorem uniform_collision_estimate (k₀ : Kernel) (hT : T < 1)
    (hc : 1 / 2 ≤ c) (n : ℕ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Kernel, k.γ = k₀.γ → ∀ F : Field,
      ∀ t ≤ T, PairIntegrable k F t → Lower k F n c B t →
      ∀ δ D : ℝ, 0 ≤ δ → 0 ≤ D → Estimate k F n c δ D t →
      ∀ l : List Phase, l.length = n → Small l → ∀ z,
      |diff (collision k F t) l z| ≤
        C * (D + B) * ((l.map norm).prod + δ) * Z k n c z := by
  obtain ⟨A, ha, hA⟩ := product_bound n hT hc
  obtain ⟨M, hM, hm⟩ := partner_integral_uniform k₀ hT
  let R := 2 ^ n * B * A * M
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨2 * R, by positivity, fun k hk F t ht hint hl δ D hδ hD he l hn hs z => ?_⟩
  obtain ⟨hi, hb⟩ := hm k hk t ht z
  have hu (S : Split) :
      |diff (bilinear S (multiplier k) F F t) l z| ≤
        R * (D + B) * ((l.map norm).prod + δ) * Z k n c z := by
    let L := 2 ^ n * (B * (D + B) * ((l.map norm).prod + δ) * (A * Z k n c z))
    have h₀ := (Z_pos k n c z).le
    have := prod_nonneg l
    have hL : 0 ≤ L := by unfold L; positivity
    let U := fun (p : CollisionSpace) (w : Phase) =>
      multiplier k p * pair S F F t w p
    have hI : ∀ w, Integrable (fun p => U p w) collisionMeasure :=
      fun w => hint w S
    have hP (p : CollisionSpace) : ‖diff (U p) l z‖ ≤ L * (multiplier k p * partnerGaussian t z p) := by
      rw [Real.norm_eq_abs]
      exact (diff_integrand hD hB hδ hl he S z p
        (fun i j hij => mul_le_mul_of_nonneg_left (hA k i j hij S t ht z p) (multiplier_nonneg k p)) l hn hs).trans_eq (by unfold L; ring)
    change |diff (fun w => ∫ p, U p w ∂collisionMeasure) l z| ≤ _
    rw [diff_integral hI, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hi.const_mul L) (Eventually.of_forall hP)).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hb hL).trans_eq (by unfold L R; ring)
  change |diff (fun w => bilinear outgoing (multiplier k) F F t w -
    bilinear incoming (multiplier k) F F t w) l z| ≤ _
  rw [diff_sub]
  exact (abs_sub _ _).trans ((add_le_add (hu outgoing) (hu incoming)
    ).trans_eq (by ring))

/-- The uniform estimate applied to the pre-focus solution. -/
theorem collision_estimate (hf : PreFocus k d f) (hT : T < 1)
    (hc : 1 / 2 ≤ c) (n : ℕ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) T, Lower k (moving f) n c B t →
      ∀ δ D : ℝ, 0 ≤ δ → 0 ≤ D → Estimate k (moving f) n c δ D t →
      ∀ l : List Phase, l.length = n → Small l → ∀ z,
      |diff (collision k (moving f) t) l z| ≤
        C * (D + B) * ((l.map norm).prod + δ) * Z k n c z := by
  obtain ⟨C,hC,h⟩ := uniform_collision_estimate k hT hc n hB
  exact ⟨C,hC,fun t ht => h k rfl _ t ht.2 (integrable_pair hf ⟨ht.1,ht.2.trans_lt hT⟩)⟩

end BoltzmannSoft.Regular
