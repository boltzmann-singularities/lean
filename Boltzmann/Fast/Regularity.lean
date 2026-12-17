module

public import Boltzmann.Fast.WordPair
public import Boltzmann.Fast.Joint

/-!
# The uniform mixed-derivative estimate

The proof of `eq:approx` (1.3) at the end of §5 proceeds simultaneously
for the solution and its difference from the free profile. Each step
takes an actual time derivative on the closed slab, then commutes any
word through the resulting equation. The constants in the final theorem
are common to the entire family of amplitudes and velocity truncations.

See `Fast.approximation_of_control` and `Fast.regularity`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast

open Set Filter Topology MeasureTheory
open scoped ContDiff

/-- The induction invariant for a family of solutions or errors, including
all transport words at all available time orders. -/
structure ControlledEvolution {α : Type*} (p γ : ℝ) (μ : Measure ℝ) (ε : α → ℝ)
    (F G : α → Gas) (n : ℕ) : Prop where
  /-- The differentiated equation on the closed slab. -/
  evolution : ∀ a, Evolution (Icc 0 2) γ μ (F a) (G a) n
  /-- A common envelope at each time order. -/
  words : ∀ i ≤ n, Control (timeWeight p i ε) (fun a => slabD i (G a))

variable {α : Type*} {ε ζ : α → ℝ} {F G : α → Gas}
  {p γ s : ℝ} {N : Bool} {μ : Measure ℝ} {n : ℕ}

/-- The zeroth-order induction hypotheses follow from the limit word
estimates and the phase derivatives obtained by compactness. -/
theorem controlled_zero (γ : ℝ) (μ : Measure ℝ) (F : α → Gas)
    (hG : ∀ a, Jets (Icc 0 2) (G a))
    (hW : ∀ I, Envelope (fun a t x v => ε a * W p t x v) (fun a => word I (G a))) :
    ControlledEvolution p γ μ ε F G 0 := by
  refine ⟨fun a => evolution_zero _ _ _ (hG a), fun i hi => ?_⟩
  obtain rfl : i = 0 := by omega
  simp only [timeWeight_zero, slabD_zero]
  exact ⟨fun a => (hG a).smooth, hW⟩

/-- All derivatives of the nonlinear term cost one more power of V and
are quadratic in the amplitude. -/
theorem controlled_nonlinear (hp : Parameters p γ s N) (L : AngularLaw s N)
    (hε : ∀ a, 0 ≤ ε a) (hn : n < k p γ s)
    (hF : ControlledEvolution p γ L.μ ε F F n) :
    Control (timeWeight p (n + 1) (fun a => ε a ^ 2))
      (fun a => nonlinear (Icc 0 2) γ L.μ (F a) n) := by
  let P (i : ℕ) (a : α) := pair γ L.μ (slabD (n - i) (F a)) (slabD i (F a))
  have h (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      Control (timeWeight p (n + 1) (fun a => ε a ^ 2)) ((n.choose i : ℝ) • P i) := by
    rw [Finset.mem_range] at hi
    have he := (pair_control hp L (show n - i + i < k p γ s by omega)
      hε (hF.words (n-i) (by omega)) (hF.words i (by omega))).smul (n.choose i)
    rw [Nat.sub_add_cancel (show i ≤ n by omega)] at he
    exact he
  refine (control_sum (H := fun i => (n.choose i : ℝ) • P i) h).congr ?_
  intro a t _
  simp only [Finset.sum_apply, Pi.smul_apply, nonlinear, P, withinD_slab]

/-- Inductive step for either profile. The derivative of F supplies the
same quadratic term regardless of which error profile G is used. -/
theorem ControlledEvolution.succ (hp : Parameters p γ s N) (L : AngularLaw s N)
    (hε : ∀ a, 0 ≤ ε a) (hζ : ∀ a, ε a ^ 2 ≤ ζ a) (hn : n < k p γ s)
    (hF : ControlledEvolution p γ L.μ ε F F n)
    (hG : ControlledEvolution p γ L.μ ζ F G n)
    (h₀ : ∀ a, Along 0 2 γ L.μ (F a) (G a)) :
    ControlledEvolution p γ L.μ ζ F G (n + 1) := by
  have he (a) := (hG.evolution a).succ L hp (by norm_num) (hF.evolution a)
    (fun i hi => (hF.words i hi).jetDecay hp (hi.trans_lt hn) hε (a := a)
      (Subset.refl _) ((hF.evolution a).jets i hi)) (h₀ a)
  refine ⟨he, fun i hi => ?_⟩
  rcases Nat.eq_or_lt_of_le hi with rfl | hi
  · have hC : Control (timeWeight p (n + 1) ζ)
        (fun a => nonlinear (Icc 0 2) γ L.μ (F a) n) := by
      refine (controlled_nonlinear hp L hε hn hF).mono ?_
      intro a t _ x v
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hζ a)
        (pow_nonneg (bracket_pos v).le _)) (W_pos _ _ _ _).le
    exact (hC.sub (hG.words n le_rfl).drift).congr
      fun a t ht => ((he a).equation n (by omega) t ht).symm
  · exact hG.words i (by omega)

/-- Finite time orders admit one common constant for each phase order. -/
theorem ControlledEvolution.tensor (hG : ControlledEvolution p γ μ ε F G n)
    (hε : ∀ a, 0 ≤ ε a) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ a, ∀ i ≤ n, ∀ j, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
      ‖phaseD j (slabD i (G a)) t x v‖ ≤ C j * ε a * bracket v ^ i * W p t x v := by
  have h (j : ℕ) (i : Fin (n + 1)) :=
    phaseD_envelope (timeWeight_nonneg hε p i) (hG.words i (by omega)).smooth
      (hG.words i (by omega)).words j
  choose C hC hb using h
  refine ⟨fun j => ∑ i, C j i, fun j => Finset.sum_nonneg fun i _ => hC j i,
    fun a i hi j t ht x v => ?_⟩
  let m : Fin (n + 1) := ⟨i, by omega⟩
  refine (hb j m a t ht x v).trans ?_
  have he := Finset.single_le_sum (f := C j) (fun i _ => hC j i) (Finset.mem_univ m)
  exact (mul_le_mul_of_nonneg_right he (timeWeight_nonneg hε p m a t x v)).trans_eq
    (by simp only [timeWeight, m, mul_assoc])

/-- Simultaneous induction on the two profiles in the uniform approximation. -/
theorem controlled_evolution (hp : Parameters p γ s N) (L : AngularLaw s N)
    (hε : ∀ a, ε a ∈ Ioc (0 : ℝ) 1)
    (hf : ∀ a, Jets (Icc 0 2) (F a)) (hg : ∀ a, Jets (Icc 0 2) (G a))
    (h : ∀ a, Along 0 2 γ L.μ (F a) (F a))
    (hfree : ∀ a t y v, G a t (y + t • v) v = G a 0 y v)
    (hF : ∀ I, Envelope (fun a t x v => ε a * W p t x v) (fun a => word I (F a)))
    (hE : ∀ I, Envelope (fun a t x v => ε a ^ 2 * W p t x v)
      (fun a => word I (F a - G a))) (hn : n ≤ k p γ s) :
    ControlledEvolution p γ L.μ ε F F n ∧
      ControlledEvolution p γ L.μ (fun a => ε a ^ 2) F (F - G) n := by
  induction n with
  | zero =>
    exact ⟨controlled_zero γ L.μ F hf hF,
      controlled_zero γ L.μ F (fun a => (hf a).sub (hg a)) hE⟩
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    have h₃ (a) := (hε a).1.le
    have h₄ (a) : ε a ^ 2 ≤ ε a := by
      rw [sq]
      exact mul_le_of_le_one_right (h₃ a) (hε a).2
    exact ⟨ControlledEvolution.succ hp L h₃ h₄ hn h₁ h₁ h,
      ControlledEvolution.succ hp L h₃ (fun _ => le_rfl) hn h₁ h₂
        (fun a => (h a).sub_free (hfree a))⟩

/-- Combine the linear and quadratic estimates, with a single constant
for each phase order and no dependence on amplitude or truncation. -/
theorem approximation_of_control
    (hf : ControlledEvolution p γ μ ε F F n)
    (he : ControlledEvolution p γ μ (fun a => ε a ^ 2) F (F - G) n)
    (hε : ∀ a, 0 < ε a) :
    ∃ C : ℕ → ℝ, ∀ a, Approximation p (ε a) n C (F a) (G a) := by
  obtain ⟨A, _, ha⟩ := hf.tensor (fun a => (hε a).le)
  obtain ⟨D, _, hd⟩ := he.tensor (fun a => sq_nonneg (ε a))
  refine ⟨fun j => A j + D j, fun a i hi j t ht x v => ?_⟩
  have h := hε a
  refine (add_le_add (ha a i hi j t ht x v)
    (mul_le_mul_of_nonneg_left (hd a i hi j t ht x v) (inv_pos.mpr h).le)).trans_eq ?_
  field_simp

/-- The mixed-derivative estimate `eq:approx` (1.3) for a family of limit
solutions. The free profiles can be the original data or the truncated
data transported along the free characteristics. -/
theorem regularity (hp : Parameters p γ s N) (L : AngularLaw s N)
    (hε : ∀ a, ε a ∈ Ioc (0 : ℝ) 1)
    (hf : ∀ a, PhaseRegular 0 (F a))
    (hs : ∀ a, Solves γ L.μ (G a 0) (F a))
    (hg : ∀ a, ContDiff ℝ ∞ (jointGas (G a)))
    (hfree : ∀ a t y v, G a t (y + t • v) v = G a 0 y v)
    (hF : ∀ I, Envelope (fun a t x v => ε a * W p t x v) (fun a => word I (F a)))
    (hE : ∀ I, Envelope (fun a t x v => ε a ^ 2 * W p t x v)
      (fun a => word I (F a - G a))) :
    (∀ a, PhaseRegular (k p γ s) (F a)) ∧
      ∃ C : ℕ → ℝ, ∀ a, Approximation p (ε a) (k p γ s) C (F a) (G a) := by
  have h (a) : Jets (Icc 0 2) (F a) := by
    simpa only [slabD_zero] using jets_slabD (hf a) (le_refl 0)
  obtain ⟨h₁, h₂⟩ := controlled_evolution hp L hε h (fun a => jets_of_smooth _ (hg a))
    (fun a => along_solves (hs a) le_rfl le_rfl) hfree hF hE le_rfl
  exact ⟨fun a => (h₁.evolution a).phaseRegular,
    approximation_of_control h₁ h₂ (fun a => (hε a).1)⟩

end Boltzmann.Fast
