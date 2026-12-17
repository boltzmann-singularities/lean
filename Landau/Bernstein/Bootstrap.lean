module

public import Landau.Bernstein.Higher
public import Landau.Bernstein.Uniform

/-!
# Uniform estimates for the delayed approximations

Section 3.2–3.3. The comparison at order two fixes one small amplitude
threshold. The higher-order induction and the bounds for the actual
time derivative use that same threshold. All estimates below are uniform
in the radius of the cut-off, the delay and the pre-focusing slab.
-/

@[expose] public section
noncomputable section
open Set
namespace Landau
open Bernstein

/-- The estimates (3.1)–(3.2) on any smooth delayed approximation (3.3).
The sequence of constants and the amplitude threshold are chosen before
the approximation parameters and the function itself. -/
theorem uniform_approximation :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∃ C : ℕ → ℝ, (∀ k, 1 ≤ C k) ∧
      ∀ {ε : ℝ} {n : ℕ} {T : ℝ} {g : ℝ → Phase → ℝ}, ε ≤ ε₀ →
        Approximation ε n T g → UniformApproximation ε n T C g := by
  obtain ⟨ε₀, R, H⟩ := exists_base
  choose M _ hm using H.all_norm
  choose D _ hd using H.all_rhs
  let C (k : ℕ) := max R (max (M k) (D k))
  have hR (k : ℕ) : R ≤ C k := le_max_left _ _
  have hC (k : ℕ) : 1 ≤ C k := H.one.trans (hR k)
  have hM (k : ℕ) : M k ≤ C k := (le_max_left _ _).trans (le_max_right _ _)
  have hD (k : ℕ) : D k ≤ C k := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨ε₀, H.threshold.1, H.threshold.2, C, hC, ?_⟩
  intro ε n T g he hg
  have hs {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : 1 - t ∈ Ioc (0 : ℝ) 1 :=
    ⟨sub_pos.mpr (ht.2.trans_lt hg.time.2), sub_le_self _ ht.1⟩
  refine ⟨hg, he.trans H.threshold.2, hC, H.lower he hg, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact normBound_mono (hs ht).1.le le_rfl (mul_le_mul_of_nonneg_right (hR 2) hg.pos.le)
      (H.close he hg t ht)
  · intro k t ht
    exact normBound_mono (hs ht).1.le le_rfl (hM k) (hm k he hg t ht)
  · intro k I a t ht q
    exact mixed_hasDerivWithinAt hg.smooth hg.rhs_smooth hg.equation I a ht q
  · intro k I t ht q
    have hr := (P_pos _ _).le.trans (initial_le_rate (hs ht) q)
    exact (hd k he hg I t ht q).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hD k) hg.pos.le) (weight_pos _ (hs ht).1.le _ _).le) hr)

end Landau
