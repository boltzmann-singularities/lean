module

public import Boltzmann.Limit.Order
public import Boltzmann.Construction.Orders
public import Boltzmann.Construction.Dissipation
public import Boltzmann.Angular.Absorption

/-!
# Absorption of lower-order terms in the comparison estimate

Section 4, `eq:bootstrap`. For a chosen accuracy ζ we allow a contribution
ζ times the dissipation and ζ times the leading barrier scale. Only the
terms with a lower power of the barrier carry an order-dependent constant.
The estimate is preserved by finite sums and scalar multiplication.

Equation (4.9) (`eq:bootstrap`). See `KernelExpr.Absorbed.smul` and
`KernelExpr.Absorbed.lower`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Geometry
open scoped ContDiff

universe u

/-- Estimate for one commutator expression. The constant is uniform in
the amplitude, the regularisation index and the top-order bound M.
The parameter L controls the lower orders and the first two derivatives. -/
def KernelExpr.Absorbed (p γ : ℝ) {s : ℝ} (A : AngularLaw s true) (m : ℕ) (L : ℝ)
    (Q : KernelExpr) : Prop :=
  ∀ {ζ : ℝ}, 0 < ζ →
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type u} [Fintype ι] {G : ι → Vel → ℝ}
      {n : ℕ} {M ε t : ℝ} {f : Gas} {x v : Vel} {b : ℝ},
      0 < n → 0 < M → 0 < ε → t ∈ Icc (0 : ℝ) 2 → t ≠ 1 →
      ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2) → (∀ y w, 0 ≤ f t y w) →
      SliceThrough p t (L * ε) (max 2 (m-1)) f → SliceThrough p t (M * ε) m f →
      (∀ i, Continuous (G i)) → (∀ w, ‖pack G w‖ ≤ M * ε * W p t x w) →
      (∀ I : List TransportField, I.length = m → ∃ i, G i = word I f t x) →
      |b| ≤ M * ε * W p t x v →
      |2 * b * Q.eval (regularQ γ (A.μn n) n) f f t x v| ≤
        ζ * dissipation γ (A.μn n) n (f t x) G x v +
        (C + ζ * M) * M * ε ^ 3 * E (eta p γ s) t x v * W p t x v ^ 2

namespace KernelExpr.Absorbed

variable {p γ s L : ℝ} {A : AngularLaw s true} {m : ℕ} {P Q : KernelExpr}

/-- Divide the allowed coefficient between the summands. -/
theorem add (hP : Absorbed.{u} p γ A m L P) (hQ : Absorbed.{u} p γ A m L Q) :
    Absorbed.{u} p γ A m L (P.add Q) := by
  intro ζ hζ
  obtain ⟨C, hC, hp⟩ := hP (show 0 < ζ / 2 by positivity)
  obtain ⟨D, hD, hq⟩ := hQ (show 0 < ζ / 2 by positivity)
  refine ⟨C+D, by positivity, ?_⟩
  intro ι _ G n M ε t f x v b hn hM hε ht ht' hf hf₀ hl hu hg hg' hi hb
  simp only [eval, Pi.add_apply, mul_add]
  apply (abs_add_le _ _).trans
  exact (add_le_add (hp hn hM hε ht ht' hf hf₀ hl hu hg hg' hi hb)
    (hq hn hM hε ht ht' hf hf₀ hl hu hg hg' hi hb)).trans_eq (by ring)

/-- The coefficient of a commutator term can be absorbed before summation. -/
theorem smul (c : ℝ) (hP : Absorbed.{u} p γ A m L P) :
    Absorbed.{u} p γ A m L (P.smul c) := by
  intro ζ hζ
  have hc : 0 < |c| + 1 := by positivity
  obtain ⟨C, hC, hp⟩ := hP (show 0 < ζ / (|c| + 1) by positivity)
  refine ⟨(|c| + 1)*C, by positivity, ?_⟩
  intro ι _ G n M ε t f x v b hn hM hε ht ht' hf hf₀ hl hu hg hg' hi hb
  have h := hp hn hM hε ht ht' hf hf₀ hl hu hg hg' hi hb
  simp only [eval, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, abs_mul]
  refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) h
    (abs_nonneg _) hc.le).trans_eq ?_
  field_simp

/-- Pairing with a component of the vector costs one factor of the
envelope. The other factor comes from the differentiated collision. -/
private theorem lower_pair {ζ M ε D C E W b R : ℝ}
    (hL : 0 < L) (hζ : 0 < ζ) (hD : 0 ≤ D)
    (hb : |b| ≤ M * ε * W)
    (hR : |R| ≤ (C * (L * ε) + ζ / (2 * L) * (M * ε)) * (L * ε) * E * W) :
    |2 * b * R| ≤ ζ * D + (2 * C * L ^ 2 + ζ * M) * M * ε ^ 3 * E * W ^ 2 := by
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine le_add_of_nonneg_of_le (mul_nonneg hζ.le hD) ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num)) hR
    (abs_nonneg _) (mul_nonneg (by norm_num) ((abs_nonneg _).trans hb))).trans_eq ?_
  field_simp

/-- If the second factor is at least two derivatives below top order,
the small-jump Hessian estimate gives the required absorption. -/
theorem lower (hp : Parameters p γ s true) (A : AngularLaw s true)
    (hL : 0 < L) (j : ℕ) (I J : List TransportField) (hI : I.length < m)
    (hJ : J.length + 2 ≤ m) : Absorbed.{u} p γ A m L (term j I J) := by
  intro ζ hζ
  obtain ⟨C, hC, h⟩ := regularQ_absorption hp A j (show 0 < ζ / (2 * L) by positivity)
  refine ⟨2 * C * L ^ 2, by positivity, ?_⟩
  intro ι _ G n M ε t f x v b hn hM hε ht ht' hf hf₀ hl hu _ _ _ hb
  refine lower_pair hL hζ (dissipation_nonneg hn (hf₀ x) γ (A.μn n) G x v) hb ?_
  exact h (A.μn_le n) (Nat.cast_pos.mpr hn) ht (fun _ => ht') (by positivity)
    (by positivity) (by positivity) (hl I (by omega)) (hl J (by omega))
    (word_contDiff hf J) (hu.word hJ) x v

end KernelExpr.Absorbed
end Boltzmann
