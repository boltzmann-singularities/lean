module

public import BoltzmannBlowup.Fluid.Energy.Basic

/-!
# Spatial energy for a single time slice

Our squared Sobolev norm `energy` in `sec:regular` is a sum over all words
of length at most six. `RegularSlice` collects the integrability and
regularity properties used at a fixed time. `Controlled.regularSlice`
and `Controlled.energy_le` pass from the space-time assumptions to this
setting.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.Energy

open Regular

/-- Lists of coordinate directions used up to order `k`. -/
def words (k : ℕ) : Finset (List (Fin 3)) :=
  (List.finite_length_le (Fin 3) k).toFinset

/-- A word occurs up to its length. -/
@[simp] theorem mem_words {k : ℕ} {l : List (Fin 3)} : l ∈ words k ↔ l.length ≤ k :=
  Set.Finite.mem_toFinset _

/-- The finite number of terms in the spatial energy. -/
def count : ℝ := (words 6).card

/-- Counting the empty list already gives at least one term. -/
theorem one_le_count : 1 ≤ count := by
  have h : 0 < (words 6).card :=
    Finset.card_pos.mpr ⟨[], mem_words.mpr (by simp)⟩
  unfold count
  exact_mod_cast h

/-- The squared norm on phase space. -/
def energy (f : Vel → Vel → ℝ) : ℝ :=
  ∑ l ∈ words 6, ∫ z, jetSquare l f z

/-- `energy` cannot be negative. -/
theorem energy_nonneg (f : Vel → Vel → ℝ) : 0 ≤ energy f :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

/-- The energy dominates each summand. -/
theorem jet_le_energy (f : Vel → Vel → ℝ) {l : List (Fin 3)} (hl : l.length ≤ 6) :
    (∫ z, jetSquare l f z) ≤ energy f :=
  Finset.single_le_sum (f := fun l => ∫ z, jetSquare l f z)
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (mem_words.mpr hl)

/-- A bound on each summand bounds the energy. -/
theorem energy_le_of_jets {f : Vel → Vel → ℝ} {B : ℝ}
    (h : ∀ l : List (Fin 3), l.length ≤ 6 → (∫ z, jetSquare l f z) ≤ B) :
    energy f ≤ count * B := by
  unfold energy
  refine (Finset.sum_le_sum fun l hl => h l (mem_words.mp hl)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  rfl

/-- The classical derivatives of each spatial slice and their L² integrability. -/
structure RegularSlice (f : Vel → Vel → ℝ) : Prop where
  /-- Smooth dependence on position at fixed velocity. -/
  smooth : ∀ v, ContDiff ℝ ∞ (fun x => f x v)
  /-- Continuity of the derivatives in both variables. -/
  cont : ∀ l : List (Fin 3), l.length ≤ 6 →
    Continuous (fun z : Phase => xJet l f z.1 z.2)
  /-- Existence of every velocity integral in the energy. -/
  slice : ∀ l : List (Fin 3), l.length ≤ 6 → ∀ x, Integrable (fun v => xJet l f x v ^ 2)
  /-- Existence of each phase integral in the energy. -/
  phase : ∀ l : List (Fin 3), l.length ≤ 6 → Integrable (jetSquare l f)

/-- The spatial regularity hypotheses hold at each time in the strip. -/
theorem Controlled.regularSlice {S B t : ℝ} {f : Gas} (hf : Controlled S f B)
    (ht : t ∈ Icc 0 S) : RegularSlice (f t) where
  smooth := hf.smooth t ht
  cont l hl := (hf.xcont l hl).comp_continuous
    (f := fun z : Phase => (t, z)) (by fun_prop) (fun _ => ⟨ht, mem_univ _⟩)
  slice l hl := hf.slice l hl t ht
  phase l hl := (hf.phase l hl t ht).1

/-- Uniform spatial energy bound. -/
theorem Controlled.energy_le {S B t : ℝ} {f : Gas} (hf : Controlled S f B)
    (ht : t ∈ Icc 0 S) : energy (f t) ≤ count * B :=
  energy_le_of_jets fun l hl => (hf.phase l hl t ht).2

/-- Smoothness is preserved on iterating coordinate derivatives. -/
theorem smooth_xDeriv {f : Vel → ℝ} (hf : ContDiff ℝ ∞ f) (l : List (Fin 3)) :
    ContDiff ℝ ∞ (xDeriv l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    rw [xDeriv]
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

/-- A spatial derivative evaluated on an axial line. -/
theorem jet_line {f : Vel → Vel → ℝ} (hf : RegularSlice f)
    (l : List (Fin 3)) (x v : Vel) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun u : ℝ => xJet l f (x + u • axis i) v)
      (xJet (i :: l) f (x + t • axis i) v) t := by
  have hl : HasDerivAt (fun u : ℝ => x + u • axis i) (axis i) t := by
    simpa using (((hasDerivAt_id' t).smul_const (axis i)).const_add x)
  exact (((smooth_xDeriv (hf.smooth v) l).differentiable (by simp)
    (x + t • axis i)).hasFDerivAt).comp_hasDerivAt t hl

end BoltzmannBlowup.Fluid.Energy
