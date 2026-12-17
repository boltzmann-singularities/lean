module

public import Boltzmann.Fast.Input
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiation of the collision integral in time

Section 2 after `eq:fast` (2.3): `Bounds.hasDerivAt_term` proves differentiation
under the velocity integral using a single damped radial majorant on a
neighbourhood before time one. `Bounds.iteratedDeriv_collision` then gives
the full binomial expansion by induction, with no assumptions about
interchanging the velocity integral and time derivatives.

See `Fast.Bounds.hasDerivAt_iteratedDeriv_collision` and `Fast.collision_time_derivatives`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast
open MeasureTheory Set Filter Topology

/-- A single collision term, with i derivatives on the slow factor. -/
def term (γ : ℝ) (μ : Measure ℝ) (f : Gas) (x v : Vel) (i j : ℕ) (t : ℝ) : ℝ :=
  collision γ μ (timeD j f t x) (timeD i f t x) v

/-- The order-n Leibniz expansion of the collision term at (t,x,v). -/
def expansion (γ : ℝ) (μ : Measure ℝ) (f : Gas) (x v : Vel) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * term γ μ f x v i (n - i) t

/-- The term is the spatial integral of its pointwise expression. -/
theorem integral_part (γ : ℝ) (μ : Measure ℝ) (f : Gas) (x v : Vel) (i j : ℕ) (t : ℝ) :
    (∫ z, part γ μ f x v i j t z) = term γ μ f x v i j t := rfl

variable {p γ s u u₀ t ε D R : ℝ} {N : Bool} {i j n : ℕ} {x v : Vel}
  {μ : Measure ℝ} {f : Gas}

namespace Bounds
variable (B : Bounds p γ s N μ D ε f x v)
include B

/-- A single majorant for all times separated by at least u₀ from one. -/
theorem norm_part_le (hij : i + j ≤ k p γ s) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hR : 4 ≤ R) (hu₀ : 0 < u₀) (hu : u₀ ≤ 1 - t) (z : Vel) :
    ‖part γ μ f x v i j t z‖ ≤ D ^ 2 * ε ^ 2 * combine p γ s N R v (damped p γ s N u₀) z := by
  rw [Real.norm_eq_abs]
  refine (B.abs_part hij ht z).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa only [sub_sub_cancel] using
    joint_le_damped B.params hij B.position B.velocity hR hu₀ hu z

/-- Each term of the differentiated collision integral is absolutely integrable. -/
theorem integrable_part (hij : i + j ≤ k p γ s) (ht : t ∈ Ioo (0 : ℝ) 1) :
    Integrable (part γ μ f x v i j t) := by
  have hu := sub_pos.mpr ht.2
  have hg := integrableOn_damped B.params (le_refl (4 : ℝ)) hu
  refine ((integrable_combine B.params v hg).const_mul (D ^ 2 * ε ^ 2)).mono'
    (B.measurable_part hij ht).aestronglyMeasurable ?_
  exact Eventually.of_forall (B.norm_part_le hij ht le_rfl hu le_rfl)

/-- The velocity integral is bounded by the local and damped radial costs. -/
theorem abs_term_le (hij : i + j ≤ k p γ s) (hu : u ∈ Ioo (0 : ℝ) 1) (hR : 4 ≤ R) :
    |term γ μ f x v i j (1 - u)| ≤ D ^ 2 * ε ^ 2 * cost p γ s N R (damped p γ s N u) := by
  have hg := integrableOn_damped B.params hR hu.1
  rw [← integral_part, ← Real.norm_eq_abs, ← integral_combine B.params v hg,
    ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((integrable_combine B.params v hg).const_mul _)
  exact Eventually.of_forall
    (B.norm_part_le hij (inside_before hu) hR hu.1 (by rw [sub_sub_cancel]))

/-- Terms with a derivative on J have no growth in the remaining time u. -/
theorem abs_term_le_remainder (hij : i + j ≤ k p γ s) (hi : 1 ≤ i)
    (hu : u ∈ Ioo (0 : ℝ) 1) (hR : 4 ≤ R) :
    |term γ μ f x v i j (1 - u)| ≤ D ^ 2 * ε ^ 2 * cost p γ s N R (remainder p γ s N i) := by
  have hg := integrableOn_remainder B.params hR hi
  rw [← integral_part, ← Real.norm_eq_abs, ← integral_combine B.params v hg,
    ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((integrable_combine B.params v hg).const_mul _)
  filter_upwards with z
  rw [Real.norm_eq_abs]
  exact (B.abs_part hij (inside_before hu) z).trans (mul_le_mul_of_nonneg_left
    (joint_le_remainder B.params hij B.position B.velocity hR u z) (by positivity))

/-- Product rule for the velocity integral itself. Both derivatives admit
a common integrable bound for times below (1+t)/2. -/
theorem hasDerivAt_term (hij : i + j < k p γ s) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (term γ μ f x v i j)
      (term γ μ f x v i (j + 1) t + term γ μ f x v (i + 1) j t) t := by
  have hi : i + 1 + j ≤ k p γ s := by omega
  have hj : i + (j + 1) ≤ k p γ s := by omega
  have hj' := B.integrable_part hj ht
  have hi' := B.integrable_part hi ht
  let u₀ := (1 - t) / 2
  have hu₀ : 0 < u₀ := by unfold u₀; linarith [ht.2]
  have ht' : t < 1 - u₀ := by unfold u₀; linarith [ht.2]
  let G := combine p γ s N 4 v (damped p γ s N u₀)
  have hG : Integrable G :=
    integrable_combine B.params v (integrableOn_damped B.params le_rfl hu₀)
  let F' := fun a z => part γ μ f x v i (j + 1) a z + part γ μ f x v (i + 1) j a z
  have hdiff : HasDerivAt (fun a => ∫ z, part γ μ f x v i j a z) (∫ z, F' t z) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := part γ μ f x v i j) (F' := F') (bound := fun z => (2 * (D ^ 2 * ε ^ 2)) * G z)
      (Ioo_mem_nhds ht.1 ht') ?_ (B.integrable_part hij.le ht)
      (hj'.add hi').aestronglyMeasurable ?_ (hG.const_mul _) ?_).2
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with a ha
      exact (B.measurable_part hij.le ha).aestronglyMeasurable
    · filter_upwards with z
      intro a ha
      have ha' : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1, by linarith [ha.2]⟩
      have hu : u₀ ≤ 1 - a := by linarith [ha.2]
      refine (norm_add_le _ _).trans ?_
      rw [mul_assoc, two_mul]
      exact add_le_add (B.norm_part_le hj ha' le_rfl hu₀ hu z)
        (B.norm_part_le hi ha' le_rfl hu₀ hu z)
    · filter_upwards with z
      intro a ha
      exact B.hasDerivAt_part hij ⟨ha.1, by linarith [ha.2]⟩ z
  refine hdiff.congr_deriv ?_
  unfold F'
  rw [integral_add hj' hi', integral_part, integral_part]

end Bounds

/-- Pascal's identity arranged for differentiating a binomial expansion.
The two endpoints of the sum are included by extending a zero coefficient. -/
theorem binomial_succ (n : ℕ) (F : ℕ → ℝ) :
    (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (F i + F (i + 1))) =
      ∑ i ∈ Finset.range (n + 1 + 1), ((n + 1).choose i : ℝ) * F i := by
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_range_succ'
    (fun i => ((n + 1).choose i : ℝ) * F i)]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib,
    Nat.choose_zero_right, Nat.cast_one, one_mul]
  have he : (∑ i ∈ Finset.range (n + 1), (n.choose (i + 1) : ℝ) * F (i + 1)) + F 0 =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * F i := by
    have h := (Finset.sum_range_succ' (fun i => (n.choose i : ℝ) * F i) (n + 1)).symm
    rw [Finset.sum_range_succ (fun i => (n.choose i : ℝ) * F i) (n + 1)] at h
    simpa using h
  rw [add_assoc, he, add_comm]

namespace Bounds
variable (B : Bounds p γ s N μ D ε f x v)
include B

/-- Derivative of the order-n binomial expansion. -/
theorem hasDerivAt_expansion (hn : n < k p γ s) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (expansion γ μ f x v n) (expansion γ μ f x v (n + 1) t) t := by
  let F := fun i => term γ μ f x v i (n + 1 - i) t
  change HasDerivAt (expansion γ μ f x v n)
    (∑ i ∈ Finset.range (n + 1 + 1), ((n + 1).choose i : ℝ) * F i) t
  rw [← binomial_succ]
  refine HasDerivAt.fun_sum
    (A := fun i a => (n.choose i : ℝ) * term γ μ f x v i (n - i) a) ?_
  intro i hi
  have h := Finset.mem_range.mp hi
  unfold F
  rw [show n + 1 - i = n - i + 1 by omega, show n + 1 - (i + 1) = n - i by omega]
  exact (B.hasDerivAt_term (i := i) (j := n - i) (by omega) ht).const_mul _

/-- Differentiation under the complete velocity integral in §2 for all
orders through k, justified locally for 0 < t < 1. -/
theorem iteratedDeriv_collision (hn : n ≤ k p γ s) (ht : t ∈ Ioo (0 : ℝ) 1) :
    iteratedDeriv n (fun a => collision γ μ (f a x) (f a x) v) t =
      expansion γ μ f x v n t := by
  induction n generalizing t with
  | zero => simp [expansion, term]
  | succ n ih =>
    have he : iteratedDeriv n (fun a => collision γ μ (f a x) (f a x) v) =ᶠ[𝓝 t]
        expansion γ μ f x v n := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with a ha
      exact ih (by omega) ha
    rw [iteratedDeriv_succ, he.deriv_eq]
    exact (B.hasDerivAt_expansion hn ht).deriv

/-- All successive differentiations needed for the expansion are genuine
derivatives on the open interval. -/
theorem hasDerivAt_iteratedDeriv_collision
    (hn : n < k p γ s) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (iteratedDeriv n (fun a => collision γ μ (f a x) (f a x) v))
      (iteratedDeriv (n + 1) (fun a => collision γ μ (f a x) (f a x) v) t) t := by
  rw [B.iteratedDeriv_collision hn ht]
  apply (B.hasDerivAt_expansion hn ht).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with a ha
  exact B.iteratedDeriv_collision hn.le ha

end Bounds

/-- The binomial rule of §2 with the regularity and approximation assumptions
of Theorem 1(ii) only. -/
theorem collision_time_derivatives (hp : Parameters p γ s N) (L : AngularLaw s N)
    {C : ℕ → ℝ} {g : Gas} (hε : 0 < ε) (hf : PhaseRegular (k p γ s) f)
    (ha : Approximation p ε (k p γ s) C f g) (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∀ n ≤ k p γ s, iteratedDeriv n (fun a => collision γ L.μ (f a x) (f a x) v) t =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        collision γ L.μ (timeD (n - i) f t x) (timeD i f t x) v) ∧
    (∀ n < k p γ s,
      HasDerivAt (iteratedDeriv n (fun a => collision γ L.μ (f a x) (f a x) v))
        (iteratedDeriv (n + 1) (fun a => collision γ L.μ (f a x) (f a x) v) t) t) := by
  obtain ⟨_, _, _, h⟩ := exists_bounds hp L C
  have B := h hε hf ha hx hv
  exact ⟨fun _ hn => B.iteratedDeriv_collision hn ht,
    fun _ hn => B.hasDerivAt_iteratedDeriv_collision hn ht⟩

end Boltzmann.Fast
