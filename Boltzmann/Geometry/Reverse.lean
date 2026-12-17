module

public import Boltzmann.Construction.Barrier
public import Boltzmann.Construction.Orders
public import Boltzmann.Fast.Vector

/-!
# The vector estimate in the reverse slot

Section 4, Proposition 3 (`eq:bootstrap`). Pairing the collision vector with
the derivatives gives a dimension-independent bound. Only the undifferentiated
second slot needs two controlled derivatives.

Equation (4.9) (`eq:bootstrap`). See `noncutoff_reverse`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Geometry Set
open scoped RealInnerProductSpace ContDiff

/-- Equation `eq:bootstrap`, reverse-slot term. The constant is fixed
before the size of the vector and the regularisation index. -/
theorem noncutoff_reverse {p γ s : ℝ} (hp : Parameters p γ s true) (A : AngularLaw s true) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∀ {ι : Type*} [Fintype ι] {t M K ε Cf : ℝ} {x v : Vel} {f : Gas} {G : ι → Gas},
    t ∈ Icc (0:ℝ) 2 → t ≠ 1 → 0 < M → 0 < K → 0 < ε → K * ε ≤ 1 → 0 ≤ Cf →
    ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2) → SliceThrough p t Cf 2 f →
    (∀ i, KernelSlice p t (G i)) →
    (∀ y w, ‖pack (fun i => G i t y) w‖ ≤ barrier p (eta p γ s) M K ε t y w) →
    let B := barrier p (eta p γ s) M K ε t x v
    |∑ i, (2 * G i t x v) * regularQ γ (A.μn n) n 0 (G i) f t x v| ≤
      C * Cf * E (eta p γ s) t x v * B ^ 2 := by
  obtain ⟨C,hC,hq⟩ := regularQ_vector hp A 0
  refine ⟨2 * C * Real.exp 9, by positivity, ?_⟩
  intro n hn ι _ t M K ε Cf x v f G ht ht' hM hK hε hκ hf hs hz _ hG B
  have hb := barrier_bounds hp.eta_lt_one hM.le hε.le hK.le hκ ht p
  have hg (y w : Vel) : ‖pack (fun i => G i t y) w‖ ≤ M * Real.exp 9 * ε * W p t y w :=
    (hG y w).trans (hb y w).2
  have h := hq (A.μn_le n) (Nat.cast_pos.mpr hn) ht (fun _ => ht')
    (by positivity) hf hg hs hz x v
  rw [collisionWeight_noncutoff] at h
  let Q := fun i => regularQ γ (A.μn n) n 0 (G i) f t x
  have hi := abs_real_inner_le_norm (pack (fun i => G i t x) v) (pack Q v)
  rw [pack_inner] at hi
  have hE := zero_le_one.trans (one_le_E (eta p γ s) t x v)
  have hB : 0 < B := barrier_pos hM hε _ _ _ _ _ _
  have hQ : ‖pack Q v‖ ≤ C * Real.exp 9 * Cf * E (eta p γ s) t x v * B :=
    h.trans ((show C * (M * Real.exp 9 * ε) * Cf * E (eta p γ s) t x v * W p t x v =
      C * Real.exp 9 * Cf * E (eta p γ s) t x v * (M * ε * W p t x v) by ring).trans_le
        (mul_le_mul_of_nonneg_left (hb x v).1 (by positivity)))
  simp only [mul_assoc, ← Finset.mul_sum, abs_mul, abs_of_pos (two_pos (α := ℝ))]
  exact (mul_le_mul_of_nonneg_left (hi.trans
    (mul_le_mul (hG x v) hQ (norm_nonneg _) hB.le)) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
    (by ring)

end Boltzmann
