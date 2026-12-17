module

public import Landau.Bernstein.Time

/-!
# Estimates on the delayed approximations

The analogue of `Controlled` on a closed slab, with the cut-off and delay
still present. Section 3.3 gives a single sequence of constants for all
indices, and a single amplitude threshold for all orders. This interface
also records the estimates for the delayed input evaluated with the
*current* spatial directions, as needed in §3.3.
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff
namespace Landau

/-- Properties of the approximation after the Bernstein estimates and
differentiation of the delayed equation, (3.1)–(3.3). -/
structure UniformApproximation (ε : ℝ) (n : ℕ) (T : ℝ) (C : ℕ → ℝ) (g : ℝ → Phase → ℝ) :
    Prop extends Approximation ε n T g where
  /-- Small amplitude. -/
  small : ε ≤ 1
  /-- Harmless normalisation of the constants. -/
  one_le : ∀ k, 1 ≤ C k
  /-- The lower bound from closing the order-two bootstrap. -/
  lower : ∀ t ∈ Icc (0 : ℝ) T, ∀ q : Phase, P q.1 q.2 / 2 ≤ g t q
  /-- Order two closeness to the incoming profile. -/
  close : ∀ t ∈ Icc (0 : ℝ) T, NormBound 2 (1 - t) (C 2 * ε) (g t - initial)
  /-- All-order weighted bounds. -/
  norm : ∀ k t, t ∈ Icc (0 : ℝ) T → NormBound k (1 - t) (C k) (g t)
  /-- The differentiated equation, with the word fixed while taking the time derivative. -/
  dt : ∀ {m : ℕ} (I : Word m) (a t : ℝ), t ∈ Icc (0 : ℝ) T → ∀ q : Phase,
    HasDerivWithinAt (fun r => mixed I a (g r) q)
      (mixed I a (delayedRhs ε n g t) q) (Icc 0 T) t
  /-- The rate in (3.2) for the actual derivative of the approximation. -/
  rhs : ∀ {m : ℕ} (I : Word m) (t : ℝ), t ∈ Icc (0 : ℝ) T → ∀ q : Phase,
    |mixed I (1 - t) (delayedRhs ε n g t) q| ≤
      C m * ε * weight (wCount I) (1 - t) q.1 q.2 * Rate (1 - t) q.2

namespace UniformApproximation

variable {ε t T : ℝ} {n : ℕ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}
    (hg : UniformApproximation ε n T C g)
include hg

/-- Lower bound on the input to the convolution. -/
theorem delay_lower (ht : t ∈ Icc (0 : ℝ) T) (q : Phase) :
    P q.1 q.2 / 2 ≤ g (delay n t) q :=
  hg.lower _ (Icc_subset_Icc_right ht.2 (delay_mem n ht.1)) q

/-- Smoothness of each delayed slice. -/
theorem delay_smooth (ht : t ∈ Icc (0 : ℝ) T) : ContDiff ℝ ∞ (g (delay n t)) :=
  hg.smooth.smooth _ (Icc_subset_Icc_right ht.2 (delay_mem n ht.1))

/-- Estimate the delayed density using the scale at the current time. -/
theorem delay_norm (k : ℕ) (ht : t ∈ Icc (0 : ℝ) T) :
    NormBound k (1 - t) (C k) (g (delay n t)) := by
  have hd := delay_mem n ht.1
  have ht' := ht.2.trans_lt hg.time.2
  exact Bernstein.normBound_of_earlier (sub_nonneg.mpr ht'.le)
    (sub_pos.mpr (hd.2.trans_lt ht')) (sub_le_sub_left hd.2 _)
    (zero_le_one.trans (hg.one_le k)) (hg.norm k _ (Icc_subset_Icc_right ht.2 hd))

end UniformApproximation
end Landau
