module

public import Boltzmann.Limit.Expansion

/-!
# Total order of the collision commutators

In the comparison argument of §4, the terms just below leading order
need the estimate `eq:cross`. Counting all derivatives, including those
on the radial factor, shows that at most one field then falls on the
first argument. The other terms use the two-derivative estimate.

Equation (4.8) (`eq:cross`). See `KernelExpr.lower_induction` and
`KernelExpr.remainder_induction`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.KernelExpr

/-- Total order counting radial derivatives and the two phase words together. -/
def order : KernelExpr → ℕ
  | term j I J => j + I.length + J.length
  | add A B => max A.order B.order
  | smul _ A => A.order

/-- One commutation increases the total order by exactly one. -/
theorem order_derive (Z : TransportField) (P : KernelExpr) :
    (derive Z P).order = P.order + 1 := by
  induction P <;> simp only [derive, order, List.length_cons] <;> omega

/-- The remainder keeps the total derivative count while each phase
word is strictly below the leading order. -/
theorem order_remainder (j : ℕ) (I : List TransportField) :
    (remainder j I).order = j + I.length := by
  induction I with
  | nil => simp [remainder, order]
  | cons Z I ih =>
    cases I with
    | nil => simp [remainder, order]
    | cons W I =>
      rw [remainder]
      simp only [order, order_derive, ih, List.length_cons, List.length_nil]
      omega

/-- The full differentiated operator likewise has the prescribed order. -/
theorem order_expand (j : ℕ) (I : List TransportField) :
    (expand j I).order = j + I.length := by
  unfold expand
  split
  · subst I
    simp [order]
  · simp [order, order_remainder]

/-- Induction rule for lower-order terms. Either the second word can
accept two derivatives, or it can accept one and the first argument
is eligible for the field Glaeser estimate. -/
theorem lower_induction {m : ℕ} {P : KernelExpr → Prop} {A : KernelExpr}
    (ho : A.order ≤ m) (hd : A.depth < m)
    (hlower : ∀ j I J, j + I.length + J.length ≤ m → I.length < m → J.length + 2 ≤ m →
      P (term j I J))
    (hcross : ∀ j I J, j + I.length ≤ 1 → I.length < m → J.length + 1 = m →
      P (term j I J))
    (hadd : ∀ B D, P B → P D → P (add B D))
    (hsmul : ∀ c B, P B → P (smul c B)) : P A := by
  induction A with
  | term j I J =>
    simp only [order, depth] at ho hd
    by_cases hJ : J.length + 2 ≤ m
    · exact hlower j I J ho (by omega) hJ
    · exact hcross j I J (by omega) (by omega) (by omega)
  | add B D ihB ihD =>
    simp only [order, depth] at ho hd
    exact hadd B D (ihB (by omega) (by omega)) (ihD (by omega) (by omega))
  | smul c B ih => exact hsmul c B (ih ho hd)

/-- Induction for the remainder of any nonempty unweighted collision word. -/
theorem remainder_induction {m : ℕ} {P : KernelExpr → Prop} {K : List TransportField}
    (hK : K ≠ []) (hm : K.length ≤ m)
    (hlower : ∀ j I J, j + I.length + J.length ≤ m → I.length < m → J.length + 2 ≤ m →
      P (term j I J))
    (hcross : ∀ j I J, j + I.length ≤ 1 → I.length < m → J.length + 1 = m →
      P (term j I J))
    (hadd : ∀ B D, P B → P D → P (add B D))
    (hsmul : ∀ c B, P B → P (smul c B)) :
    P (remainder 0 K) := by
  exact lower_induction (by rw [order_remainder, zero_add]; exact hm)
    ((depth_remainder 0 K hK).trans_le hm) hlower hcross hadd hsmul

end Boltzmann.KernelExpr
