module

public import BoltzmannSoft.Signed.Leibniz
public import BoltzmannSoft.Regularity.ExactProduct

/-!
# The differentiated product with a common constant for all angular densities

For `eq:product` (2.8), §2.4, `phase_product_bound` keeps the largest
derivative order linear in its own bound. The estimates hold simultaneously
for all admissible angular densities at fixed γ. The singular factor
stays inside the integrable majorant in `PhaseJets.collision_majorant`.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter

namespace BoltzmannSoft.Regular

variable {k : Kernel} {T t B D : ℝ} {F : Field} {n : ℕ}

/-- Bound for a mixed derivative with the norms of all directions separated. -/
def JetBound (F : Field) (t : ℝ) (W : ℕ → Phase → ℝ) (B : ℝ) (l : List Phase) : Prop :=
  ∀ z, |jet F l t z| ≤ B * (l.map norm).prod * W l.length z

/-- Increase an admissible constant without changing the weight. -/
theorem JetBound.mono {W : ℕ → Phase → ℝ} {l : List Phase}
    (h : JetBound F t W B l) (hW : ∀ z, 0 ≤ W l.length z) (hle : B ≤ D) :
    JetBound F t W D l :=
  fun z => (h z).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (prod_nonneg _)) (hW z))

private theorem jet_pair_bound {W : ℕ → Phase → ℝ} (hW : ∀ i z, 0 ≤ W i z)
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hl : ∀ l : List Phase, l.length < n ∨ l.length = 0 → JetBound F t W B l)
    (htop : ∀ l : List Phase, l.length = n → JetBound F t W D l)
    {a b : List Phase} (hn : a.length + b.length = n) (x y : Phase) :
    |jet F a t x * jet F b t y| ≤
      B * (D+B) * ((a.map norm).prod * (b.map norm).prod) * (W a.length x * W b.length y) := by
  have hw (l : List Phase) (h : l.length ≤ n) : JetBound F t W (D+B) l := by
    rcases h.eq_or_lt with e | e
    · exact (htop l e).mono (hW _) (le_add_of_nonneg_right hB)
    · exact (hl l (.inl e)).mono (hW _) (le_add_of_nonneg_left hD)
  rw [abs_mul]
  by_cases h : a.length < n
  · refine (mul_le_mul (hl a (.inl h) x) (hw b (by omega) y) (abs_nonneg _)
      (mul_nonneg (mul_nonneg hB (prod_nonneg a)) (hW _ _))).trans_eq (by ring)
  · refine (mul_le_mul (hw a (by omega) x) (hl b (.inr (by omega)) y) (abs_nonneg _)
      (mul_nonneg (mul_nonneg (by positivity) (prod_nonneg a)) (hW _ _))).trans_eq (by ring)

/-- The common coefficient of the two estimates enters only once.
The lower and top derivative bounds may depend on time. -/
theorem PhaseJets.collision_majorant (hj : PhaseJets T F) (hT : T < 1)
    (ht : t ∈ Icc 0 T) (k : Kernel)
    {W : ℕ → Phase → ℝ} (hW : ∀ i z, 0 ≤ W i z)
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hl : ∀ l : List Phase, l.length < n ∨ l.length = 0 → JetBound F t W B l)
    (htop : ∀ l : List Phase, l.length = n → JetBound F t W D l)
    (l : List Phase) (hn : l.length = n) (z : Phase) {M I : ℝ} (hM : 0 ≤ M)
    (hm : ∀ i j : ℕ, i + j = n → ∀ S : Split, ∀ p,
      multiplier k p * (W i (shift t z (S.left p)) * W j (shift t z (S.right p))) ≤
        M * (multiplier k p * partnerGaussian t z p))
    (hi : Integrable (fun p => multiplier k p * partnerGaussian t z p) collisionMeasure)
    (hI : (∫ p, multiplier k p * partnerGaussian t z p ∂collisionMeasure) ≤ I) :
    |jet (collision k F) l t z| ≤
      2 ^ (n+1) * (B * (D+B) * (l.map norm).prod * M * I) := by
  subst n
  apply hj.collision_le hT ht k l z
  intro S a b he hp
  let L := B * (D+B) * (l.map norm).prod
  have hL : 0 ≤ L := mul_nonneg (by positivity) (prod_nonneg _)
  have hb (p : CollisionSpace) :
      ‖multiplier k p * pair S (jet F a) (jet F b) t z p‖ ≤ L * M * (multiplier k p * partnerGaussian t z p) := by
    have hk : 0 ≤ multiplier k p := multiplier_nonneg k p
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hk,pair]
    have h := jet_pair_bound hW hB hD hl htop he (shift t z (S.left p)) (shift t z (S.right p))
    rw [hp] at h
    refine (mul_le_mul_of_nonneg_left h hk).trans ?_
    rw [mul_left_comm,mul_assoc L M]
    exact mul_le_mul_of_nonneg_left (hm _ _ he S p) hL
  unfold bilinear
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul (L*M)) (Eventually.of_forall hb)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hI (mul_nonneg hL hM)

/-- Phase derivative bound with the exact weight from (2.8). -/
def PaperJet (k : Kernel) (F : Field) (t B : ℝ) (l : List Phase) : Prop :=
  JetBound F t (fun i => Z k i (1/2)) B l

/-- For any common lower-order bound, the collision estimate is linear in
the top-order bound, with a constant independent of the solution and angular law. -/
theorem phase_product_bound (k₀ : Kernel) (n : ℕ) (hT : T < 1) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Kernel, k.γ = k₀.γ → ∀ F, PhaseJets T F → ∀ t ∈ Icc 0 T, ∀ D ≥ (0 : ℝ),
      (∀ l : List Phase, l.length < n ∨ l.length = 0 → PaperJet k F t B l) →
      (∀ l : List Phase, l.length = n → PaperJet k F t D l) →
      ∀ l : List Phase, l.length = n → ∀ z,
        |jet (collision k F) l t z| ≤
          C * (D+B) * (l.map norm).prod * Z k n (1/2) z := by
  obtain ⟨A,hA,ha⟩ := product_bound n hT (le_refl (1/2 : ℝ))
  obtain ⟨I,hI,hi⟩ := partner_integral_uniform k₀ hT
  refine ⟨2 ^ (n+1) * B * A * I, by positivity, fun k hg F hj t ht D hD hl htop l hn z => ?_⟩
  obtain ⟨hi',hi''⟩ := hi k hg t ht.2 z
  have hw := Z_pos k n (1/2) z
  refine (hj.collision_majorant hT ht k (W := fun i => Z k i (1/2))
    (fun i w => (Z_pos ..).le) hB hD hl htop l hn z
    (M := A * Z k n (1/2) z) (by positivity) ?_ hi' hi'').trans_eq (by ring)
  intro i j hij S p
  exact (mul_le_mul_of_nonneg_left (ha k i j hij S t ht.2 z p) (multiplier_nonneg ..)).trans_eq
    (by ring)

end BoltzmannSoft.Regular
