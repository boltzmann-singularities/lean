module

public import BoltzmannBlowup.Fluid.Advection.Slices
public import BoltzmannBlowup.Fluid.Energy.Spatial

/-!
# Finite-order estimates for temperature products

For each spatial order in §2 (`sec:regular`), `Order.product` bounds
a product in terms of derivatives only through that order.
`velocity_order` gives the constants for the prescribed drift.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Thermal.Advection

open scoped ContDiff
open BoltzmannBlowup.Fluid.Regular
open Pressure (D lap Idx Scalar jet)
open Expansion (xDeriv_append)

open Energy (words mem_words)

/-- Supremum bound through a specified order, at a fixed time. -/
def Order (k : ℕ) (f : Vel → ℝ) (B : ℝ) : Prop :=
  ∀ l : List Idx, l.length ≤ k → ∀ x, |xDeriv l f x| ≤ B

variable {k : ℕ} {f g : Vel → ℝ} {A B : ℝ}

namespace Order

/-- The undifferentiated bound. -/
theorem value (h : Order k f A) (x : Vel) : |f x| ≤ A := h [] (Nat.zero_le _) x

/-- Every upper bound of this form is nonnegative. -/
theorem nonneg (h : Order k f A) : 0 ≤ A := (abs_nonneg _).trans (h.value 0)

/-- Increasing the constant preserves the bound. -/
theorem widen (h : Order k f A) (hAB : A ≤ B) : Order k f B :=
  fun l hl x => (h l hl x).trans hAB

/-- Restriction to lower orders. -/
theorem lower (h : Order (k+1) f A) : Order k f A :=
  fun l hl => h l (hl.trans (Nat.le_succ _))

/-- A first spatial derivative costs one order. -/
theorem coord (h : Order (k+1) f A) (i : Idx) : Order k (D i f) A := by
  intro l hl
  rw [Pressure.D,← xDeriv_append]
  exact h _ (by simp [hl])

/-- Product estimate without loss of spatial derivatives. -/
theorem product (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (ha : Order k f A) (hb : Order k g B) :
    Order k (fun x => f x * g x) (2 ^ k * A * B) := by
  induction k generalizing f g with
  | zero =>
    intro l hl x
    have he : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    simp only [he,xDeriv,abs_mul,pow_zero,one_mul]
    exact mul_le_mul (ha.value x) (hb.value x) (abs_nonneg _) ha.nonneg
  | succ k ih =>
    intro l hl x
    cases l using List.reverseRecOn with
    | nil =>
      have hA := ha.nonneg
      have hB := hb.nonneg
      refine (ih hf hg ha.lower hb.lower [] (Nat.zero_le _) x).trans ?_
      rw [pow_succ]
      linarith only [show 0 ≤ (2:ℝ)^k * A * B by positivity]
    | append_singleton l i =>
      have hl' : l.length ≤ k := by simpa using hl
      rw [Expansion.coordinate_product hf hg]
      refine (abs_add_le ..).trans ((add_le_add
        (ih (Pressure.smooth_D hf i) hg (ha.coord i) hb.lower l hl' x)
        (ih hf (Pressure.smooth_D hg i) ha.lower (hb.coord i) l hl' x)).trans_eq ?_)
      rw [pow_succ]
      ring

end Order

/-- Choose one constant for the finitely many derivative words. -/
theorem Slice.order (h : Slice f) (k : ℕ) : ∃ B : ℝ, Order k f B := by
  choose b hb he using h.bound
  refine ⟨∑ l ∈ words k, b l,fun l hl x => (he l x).trans ?_⟩
  exact Finset.single_le_sum (f := b) (fun j _ => hb j) (mem_words.mpr hl)

/-- The multiplier bounds are uniform in time to any prescribed order. -/
theorem bounded_order {S : ℝ} {f : Scalar} (h : Bounded S f) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 S, Order k (f t) B := by
  choose b hb he using fun l => (h.bound l).sup
  refine ⟨∑ l ∈ words k, b l,Finset.sum_nonneg (fun l _ => hb l),
    fun t ht l hl x => (he l () t ht x).trans ?_⟩
  exact Finset.single_le_sum (f := b) (fun j _ => hb j) (mem_words.mpr hl)

/-- A common derivative bound on all components of the velocity. -/
theorem velocity_order {S : ℝ} {U : Field} {p : Scalar} (hu : HydroSolution S U p) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 S, ∀ i, Order k (component U i t) B := by
  choose b hb he using fun i => bounded_order
    (bounded_of_regular (hu.velocity i).toHydroRegular) k
  refine ⟨∑ i, b i,Finset.sum_nonneg (fun i _ => hb i),fun t ht i =>
    (he i t ht).widen ?_⟩
  exact Finset.single_le_sum (f := b) (fun j _ => hb j) (Finset.mem_univ _)

end BoltzmannBlowup.Fluid.Thermal.Advection
