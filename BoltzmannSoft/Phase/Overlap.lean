module

public import BoltzmannSoft.Phase.Reverse

/-!
# Bounded overlap for a finite sum in H^s

Theorem 1 (`theo:main`), §2.4. As in the manuscript, one counts
supports at all evaluation points in a difference formula. Here
the fifth difference evaluates at six points and involves at most
six times the original overlap by `increment_overlap`.
`sobolev_overlap` bounds the squared norm of a partial sum by a
constant times the sum of squared norms, independently of the
number of summands and including non-integer orders.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Filter BoltzmannSoft.Helmholtz
open scoped FourierTransform RealInnerProductSpace

namespace BoltzmannSoft.PhaseDifference

variable {E : Type*} {F : ℕ → E → ℂ} {I : Finset ℕ} {K : ℕ}

/-- Indices contributing nonzero values at a given point. -/
def active (F : ℕ → E → ℂ) (I : Finset ℕ) (x : E) : Finset ℕ := by
  classical
  exact I.filter fun i => F i x ≠ 0

/-- Membership in the set of contributing indices. -/
theorem mem_active {i : ℕ} {x : E} : i ∈ active F I x ↔ i ∈ I ∧ F i x ≠ 0 :=
  Finset.mem_filter

/-- The Cauchy inequality involves only the number of nonzero summands. -/
theorem active_square {x : E} (h : (active F I x).card ≤ K) :
    ‖∑ i ∈ I, F i x‖ ^ 2 ≤ K * ∑ i ∈ I, ‖F i x‖ ^ 2 := by
  let S := active F I x
  have hs : S ⊆ I := fun _ hi => (mem_active.mp hi).1
  have he : ∑ i ∈ S, F i x = ∑ i ∈ I, F i x := by
    apply Finset.sum_subset hs
    intro i hi h₀
    exact by_contra fun hn => h₀ (mem_active.mpr ⟨hi,hn⟩)
  have hC : (∑ i ∈ S, ‖F i x‖) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖F i x‖ ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => ‖F i x‖)
  rw [← he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans (hC.trans ?_)
  exact mul_le_mul (Nat.cast_le.mpr h)
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)

variable [NormedAddCommGroup E]

/-- A nonzero j-th forward difference has a nonzero field value at
one of the j+1 points on the corresponding arithmetic progression. -/
theorem increment_nonzero {f : E → ℂ} {a x : E} {j : ℕ}
    (h : increment f a j x ≠ 0) : ∃ k ≤ j, f (x + k • a) ≠ 0 := by
  induction j generalizing x with
  | zero => exact ⟨0,le_rfl,by simpa only [increment, zero_smul, add_zero] using h⟩
  | succ j ih =>
    by_cases hx : increment f a j x ≠ 0
    · obtain ⟨k,hk,h₁⟩ := ih hx
      exact ⟨k,by omega,h₁⟩
    have hx' : increment f a j (x+a) ≠ 0 := by
      simpa only [increment,not_ne_iff.mp hx,sub_zero] using h
    obtain ⟨k,hk,h₁⟩ := ih hx'
    exact ⟨k+1,by omega,by rwa [add_smul,one_smul,add_comm (k • a),← add_assoc]⟩

/-- The j-th difference of a family of overlap K has overlap at most
(j+1)K, uniformly in its displacement. -/
theorem increment_overlap (h : ∀ x, (active F I x).card ≤ K) (a : E) (j : ℕ) (x : E) :
    (active (fun i => increment (F i) a j) I x).card ≤ (j+1) * K := by
  let S := fun k : ℕ => active F I (x + k • a)
  have hb := Finset.card_biUnion_le_card_mul (Finset.range (j+1)) S K (fun k _ => h _)
  rw [Finset.card_range] at hb
  refine (Finset.card_le_card ?_).trans hb
  intro i hi
  obtain ⟨hi,hne⟩ := mem_active.mp hi
  obtain ⟨k,hk,hn⟩ := increment_nonzero hne
  exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr (by omega),mem_active.mpr ⟨hi,hn⟩⟩

/-- Forward differences commute with every finite partial sum. -/
theorem increment_sum (F : ℕ → E → ℂ) (I : Finset ℕ) (a : E) (j : ℕ) (x : E) :
    increment (fun x => ∑ i ∈ I, F i x) a j x = ∑ i ∈ I, increment (F i) a j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => simp only [increment, ih, Finset.sum_sub_distrib]

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The squared L² norm of a sum is subadditive up to the overlap factor. -/
theorem integral_active_square (h : ∀ x, (active F I x).card ≤ K)
    (hi : ∀ i ∈ I, Integrable (F i)) (h₂ : ∀ i ∈ I, Integrable (fun x => ‖F i x‖ ^ 2)) :
    Integrable (fun x => ‖∑ i ∈ I, F i x‖ ^ 2) ∧
    (∫ x, ‖∑ i ∈ I, F i x‖ ^ 2) ≤ K * ∑ i ∈ I, ∫ x, ‖F i x‖ ^ 2 := by
  have hm := (integrable_finsetSum I hi).aestronglyMeasurable.norm.pow 2
  have ha := (integrable_finsetSum I h₂).const_mul (K:ℝ)
  have hj : Integrable (fun x => ‖∑ i ∈ I, F i x‖ ^ 2) :=
    ha.mono' hm (ae_of_all _ fun x =>
      (Real.norm_of_nonneg (sq_nonneg _)).le.trans (active_square (h x)))
  rw [← integral_finsetSum _ h₂, ← integral_const_mul]
  exact ⟨hj,integral_mono hj ha fun x => active_square (h x)⟩

/-- Squared difference energies are subadditive with an extra factor
of six from the six evaluation points. -/
theorem integral_increment_sum (h : ∀ x, (active F I x).card ≤ K)
    (hi : ∀ i ∈ I, Integrable (F i)) (h₂ : ∀ i ∈ I, Integrable (fun x => ‖F i x‖ ^ 2))
    (a : E) :
    (∫ x, ‖increment (fun x => ∑ i ∈ I, F i x) a 5 x‖ ^ 2) ≤
    (6 * (K : ℝ)) * ∑ i ∈ I, ∫ x, ‖increment (F i) a 5 x‖ ^ 2 := by
  have H (i : ℕ) (h : i ∈ I) := increment_integrable (hi i h) (h₂ i h) a 5
  simp_rw [increment_sum]
  simpa only [show (5:ℕ) + 1 = 6 from rfl,Nat.cast_mul, Nat.cast_ofNat] using
    (integral_active_square (increment_overlap h a 5)
      (fun i hi => (H i hi).1) (fun i hi => (H i hi).2)).2

variable {s : ℝ}

/-- All dyadic scales of the sum are controlled by the sum of the
individual Sobolev norms with an overlap-dependent constant. -/
theorem sum_dyadic (hl : 1 ≤ 2*s) (hu : 2*s ≤ 9) (h : ∀ x, (active F I x).card ≤ K)
    (hi : ∀ i ∈ I, Integrable (F i)) (h₂ : ∀ i ∈ I, Integrable (fun x => ‖F i x‖ ^ 2))
    (hE : ∀ i ∈ I, Integrable (energy s (F i))) (e : E) (he : ‖e‖ ≤ 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, scale s n *
      ∫ z, ‖increment (fun x => ∑ i ∈ I, F i x) (step n • e) 5 z‖ ^ 2) ≤
    (6*K * (4*(2*π)^10)) * ∑ i ∈ I, ∫ ξ, energy s (F i) ξ := by
  refine (Finset.sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left
    (integral_increment_sum h hi h₂ (step n • e)) (scale_pos s n).le)).trans ?_
  simp_rw [mul_left_comm (scale s _) (6*(K:ℝ))]
  rw [← Finset.mul_sum, mul_assoc (6*(K:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i hii => reverse_dyadic hl hu
    (hi i hii) (h₂ i hii) (hE i hii) he N

/-- Constant in the overlap inequality on a space of dimension m. -/
def overlapConstant (s : ℝ) (m K : ℕ) : ℝ :=
  (4 * (1 + (m : ℝ))) ^ s * (K + (m:ℝ) * (6*K * (4*(2*π)^10)))

/-- Bounded overlap in physical space controls the squared H^s norm
of an arbitrary finite sum, including all critical orders in Theorem 1. -/
theorem sobolev_overlap (hl : 1 ≤ 2*s) (hu : 2*s ≤ 9) (h : ∀ x, (active F I x).card ≤ K)
    (hi : ∀ i ∈ I, Integrable (F i)) (h₂ : ∀ i ∈ I, Integrable (fun x => ‖F i x‖ ^ 2))
    (hE : ∀ i ∈ I, Integrable (energy s (F i))) :
    Integrable (energy s (fun x => ∑ i ∈ I, F i x)) ∧
    (∫ ξ, energy s (fun x => ∑ i ∈ I, F i x) ξ) ≤
    overlapConstant s (Module.finrank ℝ E) K * ∑ i ∈ I, ∫ ξ, energy s (F i) ξ := by
  have hs : 0 ≤ s := by linarith
  obtain ⟨h₂',hsq⟩ := integral_active_square h hi h₂
  have hsum : 0 ≤ ∑ i ∈ I, ∫ ξ, energy s (F i) ξ :=
    Finset.sum_nonneg fun _ _ => integral_nonneg (energy_nonneg _ _)
  have hK := sum_dyadic hl hu h hi h₂ hE
  obtain ⟨ha,hb⟩ := dyadic_sobolev hs (integrable_finsetSum I hi) h₂' (by positivity) hK
  have hbase := hsq.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hii =>
    square_le_energy hs (hi i hii) (h₂ i hii) (hE i hii)) (Nat.cast_nonneg _))
  refine ⟨ha,hb.trans ?_⟩
  unfold overlapConstant
  rw [mul_assoc _ (_ + _), add_mul, mul_assoc (Module.finrank ℝ E : ℝ)]
  exact mul_le_mul_of_nonneg_left (add_le_add hbase le_rfl) (by positivity)

end BoltzmannSoft.PhaseDifference
