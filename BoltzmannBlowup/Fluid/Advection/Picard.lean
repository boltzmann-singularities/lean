module

public import BoltzmannBlowup.Fluid.Advection.Evolution
public import BoltzmannBlowup.Fluid.Advection.Weight
public import BoltzmannBlowup.Fluid.Advection.Drift

/-!
# Convergence at each spatial order on the whole slab

For §2 (`sec:regular`), `contraction` chooses an exponential time
weight separately at each spatial order. The iteration itself is
independent of that weight. `term_series` proves geometric bounds
on its terms and all of their spatial derivatives.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Thermal.Advection

open scoped ContDiff
open BoltzmannBlowup.Fluid.Regular
open Pressure (D lap Idx Scalar jet)
open Expansion (xDeriv_append)

variable {S t : ℝ} {U : Field} {p f : Scalar} {ψ : Vel → ℝ}

/-- The terms of the heat expansion, starting from the freely evolved data. -/
def term (U : Field) (ψ : Vel → ℝ) : ℕ → Scalar
  | 0 => fun t => heat t ψ
  | m+1 => response (source U (term U ψ m))

/-- Uniform spatial regularity of every term separately. -/
theorem term_regular (hS : 0 < S) (hu : HydroSolution S U p) (hp : Seed ψ) (m : ℕ) :
    HydroRegular S (term U ψ m) := by
  induction m with
  | zero => exact free_regular S hp
  | succ m ih => exact response_regular hS (source_regular hu (bounded_of_regular ih))

/-- At each spatial order choose a time weight which halves the bound
when the heat response to the drift is applied. -/
theorem contraction (hS : 0 < S) (hu : HydroSolution S U p) (k : ℕ) :
    ∃ n : ℕ, ∀ {f : Scalar} {B : ℝ}, Bounded S f → 0 ≤ B →
      (∀ s ∈ Icc 0 S, Order k (f s) (B * Real.exp (n * s))) →
      ∀ t ∈ Icc 0 S, Order k (response (source U f) t)
        (B * (1/2) * Real.exp (n * t)) := by
  obtain ⟨A,hA,ha⟩ := velocity_order hu k
  let C := 3 * 2 ^ k * A * firstMoment
  have hM := firstMoment_nonneg
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨n,hn⟩ := damping_small hS C
  refine ⟨n,fun {f B} hf hB hb t ht l hl x => ?_⟩
  rw [response_word (bounded_of_regular (source_regular hu hf)) ht]
  unfold response
  refine (weighted_integral ht n (mul_nonneg hC hB) ?_).trans ?_
  · intro s hs
    have hs' : s ∈ Icc 0 S := ⟨hs.1,hs.2.le.trans ht.2⟩
    refine (source_bound hu hf hs' (sub_pos.mpr hs.2) (ha s hs')
      (hb s hs') l hl x).trans_eq ?_
    unfold C
    ring
  · have h := mul_le_mul_of_nonneg_left hn (show 0 ≤ B * Real.exp (n * t) by positivity)
    exact le_trans (le_of_eq (by ring)) (h.trans_eq (by ring))

/-- The series has bounded smooth terms and a summable estimate for
every spatial derivative word. -/
structure Series (S : ℝ) (F : ℕ → Scalar) : Prop where
  /-- Spatial regularity and continuity on the slab. -/
  regular : ∀ m, HydroRegular S (F m)
  /-- A geometric bound, uniform on the slab at each prescribed order. -/
  estimate : ∀ k, ∃ B : ℝ, 0 ≤ B ∧
    ∀ m : ℕ, ∀ t ∈ Icc 0 S, Order k (F m t) (B * (1/2)^m)

/-- The successive heat approximations yield such a series. -/
theorem term_series (hS : 0 < S) (hu : HydroSolution S U p) (hp : Seed ψ) :
    Series S (term U ψ) := by
  have hr := term_regular hS hu hp
  refine ⟨hr,fun k => ?_⟩
  obtain ⟨B,hb⟩ := (seed_slice hp).order k
  have hB := hb.nonneg
  obtain ⟨n,hn⟩ := contraction hS hu k
  have he (m : ℕ) : ∀ t ∈ Icc 0 S, Order k (term U ψ m t) (B * (1/2)^m * Real.exp (n * t)) := by
    induction m with
    | zero =>
      intro t ht l hl x
      rw [term,heat_word (seed_slice hp),pow_zero,mul_one]
      exact (heat_bound (hb l hl) _ _).trans
        (le_mul_of_one_le_right hB (Real.one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg _) ht.1)))
    | succ m ih =>
      intro t ht
      rw [term,pow_succ,← mul_assoc]
      exact hn (bounded_of_regular (hr m)) (by positivity) ih t ht
  refine ⟨B * Real.exp (n * S),by positivity,fun m t ht => (he m t ht).widen ?_⟩
  rw [mul_right_comm B]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg _))) hB) (by positivity)

end BoltzmannBlowup.Fluid.Thermal.Advection
