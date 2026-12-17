module

public import Boltzmann.Geometry.GaussianRate
public import Boltzmann.Construction.Cost

/-!
# Separating Gaussian and polynomial factors in a collision pair

If the two inputs are already controlled by W and a Gaussian comparison
has a small polynomial error in each entry, that error enters the product
linearly. This permits a direct contraction of the error without an
assumption of an initial global bound on the quotient by the Gaussian.

Section 4 (`sec:construction`). See `Geometry.Gaussian.Mixed` and
`Geometry.Gaussian.ProductBound`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Geometry.Gaussian
open MeasureTheory Set
open scoped ENNReal

variable {p t B D B₁ B₂ D₁ D₂ P₁ P₂ K : ℝ} {x : Vel} {g h : Vel → ℝ}

/-- A Gaussian bound with a polynomial remainder on a fixed velocity slice. -/
def Mixed (p t : ℝ) (x : Vel) (B D : ℝ) (g : Vel → ℝ) : Prop :=
  ∀ w, |g w| ≤ B * gaussianWeight p t x w + D * W p t x w

/-- The required bound on the two inputs at arbitrary velocities. -/
def ProductBound (p t : ℝ) (x : Vel) (B D : ℝ) (g h : Vel → ℝ) : Prop :=
  ∀ z w, |g z| * |h w| ≤ B * gaussianWeight p t x z * gaussianWeight p t x w +
    D * W p t x z * W p t x w

private theorem split_mul {a b x y c d m n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hx : x ≤ a + c) (hy : y ≤ b + d)
    (hm : x ≤ m) (hn : y ≤ n) (h₀ : 0 ≤ x) (h₁ : 0 ≤ y) :
    x * y ≤ a * b + m * d + c * n := by
  have h : x * y ≤ a * b + x * d + c * y := by
    rcases le_total x a with he | he
    · linarith only [mul_le_mul_of_nonneg_right he hb, mul_le_mul_of_nonneg_left hy h₀,
        mul_nonneg hc h₁]
    · linarith only [mul_le_mul_of_nonneg_right hx h₁, mul_le_mul_of_nonneg_left hy ha,
        mul_le_mul_of_nonneg_right he hd]
  exact h.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm hd))
    (mul_le_mul_of_nonneg_left hn hc))

/-- Each polynomial error needs only the polynomial bound in the other slot. -/
theorem Mixed.product (hg : Mixed p t x B₁ D₁ g) (hh : Mixed p t x B₂ D₂ h)
    (hb₁ : 0 ≤ B₁) (hb₂ : 0 ≤ B₂) (hd₁ : 0 ≤ D₁) (hd₂ : 0 ≤ D₂)
    (hp₁ : ∀ z, |g z| ≤ P₁ * W p t x z) (hp₂ : ∀ w, |h w| ≤ P₂ * W p t x w) :
    ProductBound p t x (B₁ * B₂) (P₁ * D₂ + D₁ * P₂) g h := by
  intro z w
  have h₁ := gaussianWeight_pos p t x z
  have h₂ := gaussianWeight_pos p t x w
  have h₃ := W_pos p t x z
  have h₄ := W_pos p t x w
  exact (split_mul (by positivity) (by positivity) (by positivity) (by positivity)
    (hg z) (hh w) (hp₁ z) (hp₂ w) (abs_nonneg _) (abs_nonneg _)).trans_eq (by ring)

private theorem scale_pair {a b c r A T : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c) (hr : 0 ≤ r) (hA : 1 ≤ A)
    (hT : 0 ≤ T) (hK : 0 ≤ K) :
    2 * K * r * (T * a * b + T * a * c) ≤
      2 * K * T * b * (r * a * A * (1 + c / b)) := by
  have h : 0 ≤ 2 * K * T * b * (r * a * (1 + c / b)) := by positivity
  calc
    _ = 2 * K * T * b * (r * a * (1 + c / b)) := by field_simp
    _ ≤ 2 * K * T * b * (r * a * (1 + c / b)) * A := le_mul_of_one_le_right h hA
    _ = _ := by ring

/-- Split the absolute pair into scaled copies of the two rate integrands. -/
theorem ProductBound.absolute (hp' : ProductBound p t x B D g h)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hD : 0 ≤ D) (γ : ℝ) (l : ℕ)
    (v z : Vel) (ρ : ℝ) (ω : Vel) :
    absolutePair K γ (fun z => |g z|) (fun w => ‖h w‖) v z ρ ω ≤
      2 * K * B * gaussianWeight p t x v *
        (‖z - v‖ ^ γ * gaussianWeight p t x z * (1 + ‖z - v‖ / bracket v) ^ l *
          (1 + gaussianWeight p t x (v + jump v z ρ ω) / gaussianWeight p t x v)) +
      2 * K * D * W p t x v *
        (‖z - v‖ ^ γ * W p t x z * (1 + ‖z - v‖ / bracket v) ^ l *
          (1 + W p t x (v + jump v z ρ ω) / W p t x v)) := by
  let w := v + jump v z ρ ω
  have hr := Real.rpow_nonneg (norm_nonneg (z-v)) γ
  have hV := bracket_pos v
  have hA : 1 ≤ (1 + ‖z - v‖ / bracket v) ^ l :=
    one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have hs := add_le_add (hp' z v) (hp' z w)
  rw [add_add_add_comm] at hs
  have hg := scale_pair (gaussianWeight_pos p t x z).le (gaussianWeight_pos p t x v)
    (gaussianWeight_pos p t x w).le hr hA hB hK
  have hp := scale_pair (W_pos p t x z).le (W_pos p t x v) (W_pos p t x w).le hr hA hD hK
  refine le_trans ?_ (add_le_add hg hp)
  rw [absolutePair, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_add]
  exact (show _ = 2 * K * ‖z-v‖ ^ γ * (|g z| * |h v| + |g z| * |h w|) by unfold w; ring).trans_le
    (mul_le_mul_of_nonneg_left hs (by positivity))

end Boltzmann.Geometry.Gaussian
