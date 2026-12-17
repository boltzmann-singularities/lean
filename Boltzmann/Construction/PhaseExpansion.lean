module

public import Boltzmann.Construction.Fields
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Recovering ordinary phase derivatives from transport words

This supplies the phase-derivative step after (4.6) `eq:uniform` in §4. Each
scalar coordinate of a full derivative is an exact combination of transport words
with time-polynomial coefficients. A single continuous linear map at each order
recovers the whole multilinear derivative from these numbers.

Main declarations
* `phaseD_combination`
* `phaseD_envelope`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set
open scoped ContDiff

/-- Reconstruction of a velocity from Cartesian coordinates. -/
theorem sum_coord (v : Vel) : ∑ i, v i • coord i = v := by
  ext j
  change EuclideanSpace.proj j (∑ i, v i • coord i) = v j
  rw [map_sum]
  change (∑ i, (v i • coord i) j) = _
  simp [coord, EuclideanSpace.single, PiLp.single_apply]

/-- Six coordinate labels for the product of position and velocity. -/
abbrev PhaseIndex := Fin 3 ⊕ Fin 3

/-- The corresponding constant tangent vector. -/
def phaseAxis : PhaseIndex → Vel × Vel
  | .inl i => (coord i, 0)
  | .inr i => (0, coord i)

/-- Cartesian coordinates in phase space. -/
def phaseComponent (z : Vel × Vel) : PhaseIndex → ℝ
  | .inl i => z.1 i
  | .inr i => z.2 i

/-- Reconstruction in the product. -/
theorem sum_phaseAxis (z : Vel × Vel) :
    ∑ i, phaseComponent z i • phaseAxis i = z := by
  rw [Fintype.sum_sum_type]
  apply Prod.ext
  · simp [Prod.fst_sum, phaseComponent, phaseAxis, sum_coord]
  · simp [Prod.snd_sum, phaseComponent, phaseAxis, sum_coord]

/-- Multilinear maps of phase order j. -/
abbrev PhaseTensor (j : ℕ) := (Vel × Vel) [×j]→L[ℝ] ℝ

/-- Evaluation on all ordered tuples of coordinate vectors. -/
def evalAxes (j : ℕ) :
    PhaseTensor j →ₗ[ℝ] ((Fin j → PhaseIndex) → ℝ) where
  toFun M J := M fun i => phaseAxis (J i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A multilinear tensor is determined by all its coordinate entries. -/
theorem evalAxes_injective (j : ℕ) : Function.Injective (evalAxes j) := by
  intro A B h
  ext d
  have e : d = fun i => ∑ l, phaseComponent (d i) l • phaseAxis l :=
    funext fun i => (sum_phaseAxis (d i)).symm
  rw [e, ContinuousMultilinearMap.map_sum, ContinuousMultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro J _
  rw [ContinuousMultilinearMap.map_smul_univ, ContinuousMultilinearMap.map_smul_univ]
  exact congrArg (_ • ·) (congrFun h J)

/-- A fixed continuous reconstruction at each order, also valid at order zero. -/
theorem exists_reconstruction (j : ℕ) :
    ∃ R : ((Fin j → PhaseIndex) → ℝ) →L[ℝ] PhaseTensor j, ∀ M, R (evalAxes j M) = M := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (evalAxes j)
    (LinearMap.ker_eq_bot.mpr (evalAxes_injective j))
  exact ⟨LinearMap.toContinuousLinearMap g, fun M => DFunLike.congr_fun hg M⟩

variable {α : Type*} {F G H : α → Gas}

/-- All phase slices of the family are smooth. -/
def PhaseSmooth (F : α → Gas) : Prop :=
  ∀ a, ∀ t ∈ Icc (0 : ℝ) 2, ContDiff ℝ ∞ (fun z : Vel × Vel => F a t z.1 z.2)

/-- Combinations of words used to expand phase derivatives on the closed slab.
The family index carries, for instance, the regularisation and amplitude. -/
inductive WordCombination (F : α → Gas) : (α → Gas) → Prop where
  /-- Any transport word is available. -/
  | ofWord (I : List TransportField) : WordCombination F (fun a => word I (F a))
  /-- Subtraction accounts for the difference of boosts and translations. -/
  | sub {G H : α → Gas} : WordCombination F G → WordCombination F H → WordCombination F (G - H)
  /-- Powers of time appear when unravelling the boosts. -/
  | timeMul {G : α → Gas} : WordCombination F G → WordCombination F (fun a t x v => t * G a t x v)
  /-- No values outside the slab are relevant. -/
  | congr {G H : α → Gas} : WordCombination F G →
      (∀ a, ∀ t ∈ Icc (0 : ℝ) 2, G a t = H a t) → WordCombination F H

/-- Smoothness in phase is preserved by every such combination. -/
theorem WordCombination.smooth (hF : PhaseSmooth F) (h : WordCombination F G) :
    PhaseSmooth G := by
  intro a t ht
  induction h with
  | ofWord I => exact word_contDiff (hF a t ht) I
  | sub _ _ hg hh => exact hg.sub hh
  | timeMul _ hg => exact contDiff_const.mul hg
  | congr _ h hg => simpa only [h a t ht] using hg

/-- The phase differentiation rules preserve combinations on the slab. -/
theorem WordCombination.act (hF : PhaseSmooth F) (h : WordCombination F G)
    (Z : TransportField) : WordCombination F (fun a => Z.act (G a)) := by
  induction h with
  | ofWord I => exact .ofWord (Z :: I)
  | sub hg hh ihg ihh =>
    refine (ihg.sub ihh).congr ?_
    intro a t ht
    funext x v
    simp only [Pi.sub_apply, TransportField.act]
    rw [fderiv_fun_sub ((hg.smooth hF a t ht).differentiable (by simp) (x, v))
      ((hh.smooth hF a t ht).differentiable (by simp) (x, v))]
    rfl
  | timeMul hg ih =>
    refine ih.timeMul.congr ?_
    intro a t ht
    funext x v
    simp only [TransportField.act, ← smul_eq_mul]
    rw [fderiv_fun_const_smul ((hg.smooth hF a t ht).differentiable (by simp) (x, v))]
    rfl
  | congr _ h ih =>
    refine ih.congr ?_
    intro a t ht
    funext x v
    simp only [TransportField.act, h a t ht]

/-- A single Cartesian phase derivative, expressed using translations and boosts. -/
theorem WordCombination.axis (hF : PhaseSmooth F) (h : WordCombination F G) (i : PhaseIndex) :
    WordCombination F (fun a t x v =>
      fderiv ℝ (fun z : Vel × Vel => G a t z.1 z.2) (x, v) (phaseAxis i)) := by
  cases i with
  | inl i => exact h.act hF (.space i)
  | inr i =>
    refine ((h.act hF (.boost i)).sub (h.act hF (.space i)).timeMul).congr ?_
    intro a t _
    funext x v
    simp only [Pi.sub_apply, TransportField.act, TransportField.dir, phaseAxis]
    rw [← smul_eq_mul, ← map_smul, ← map_sub]
    simp

/-- All coordinates of the Fréchet derivative are combinations of words. -/
theorem phaseD_combination (hF : PhaseSmooth F) (j : ℕ) (J : Fin j → PhaseIndex) :
    WordCombination F (fun a t x v => evalAxes j (phaseD j (F a) t x v) J) := by
  induction j with
  | zero =>
    refine (WordCombination.ofWord (F := F) []).congr ?_
    intro a t _
    funext x v
    exact (iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := fun z : Vel × Vel => F a t z.1 z.2)
      (x := (x, v)) (fun i => phaseAxis (J i))).symm
  | succ j ih =>
    refine ((ih (Fin.tail J)).axis hF (J 0)).congr ?_
    intro a t ht
    funext x v
    have hd := (hF a t ht).differentiable_iteratedFDeriv (m := j)
      (by exact_mod_cast ENat.natCast_lt_top j) (x, v)
    exact (hd.iteratedFDeriv_succ_apply_left' (m := fun i => phaseAxis (J i))).symm

/-- A common envelope controls a family uniformly in its index. -/
def Envelope (M G : α → Gas) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, |G a t x v| ≤ C * M a t x v

/-- Combining finitely many words preserves their common envelope. -/
theorem WordCombination.envelope {M : α → Gas}
    (hW : ∀ I, Envelope M (fun a => word I (F a))) (h : WordCombination F G) :
    Envelope M G := by
  induction h with
  | ofWord I => exact hW I
  | sub _ _ hg hh =>
    obtain ⟨C, hC, hg⟩ := hg
    obtain ⟨D, hD, hh⟩ := hh
    refine ⟨C + D, add_nonneg hC hD, fun a t ht x v => ?_⟩
    rw [add_mul]
    exact (abs_sub _ _).trans (add_le_add (hg a t ht x v) (hh a t ht x v))
  | timeMul _ ih =>
    obtain ⟨C, hC, hg⟩ := ih
    refine ⟨2 * C, by positivity, fun a t ht x v => ?_⟩
    rw [abs_mul, abs_of_nonneg ht.1, mul_assoc]
    exact mul_le_mul ht.2 (hg a t ht x v) (abs_nonneg _) (by norm_num)
  | congr _ h ih =>
    obtain ⟨C, hC, hg⟩ := ih
    exact ⟨C, hC, fun a t ht x v => by rw [← h a t ht]; exact hg a t ht x v⟩

/-- The first and third bounds of `eq:uniform` therefore also control every
ordinary phase derivative, with no change in the weight or amplitude. -/
theorem phaseD_envelope {M : α → Gas} (hM : ∀ a t x v, 0 ≤ M a t x v)
    (hF : PhaseSmooth F) (hW : ∀ I, Envelope M (fun a => word I (F a))) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
      ‖phaseD j (F a) t x v‖ ≤ C * M a t x v := by
  have hc := fun J => (phaseD_combination hF j J).envelope hW
  unfold Envelope at hc
  choose C hC hb using hc
  obtain ⟨R, hR⟩ := exists_reconstruction j
  have hs : 0 ≤ ∑ J, C J := Finset.sum_nonneg fun J _ => hC J
  refine ⟨‖R‖ * ∑ J, C J, by positivity, fun a t ht x v => ?_⟩
  rw [← hR (phaseD j (F a) t x v), mul_assoc]
  apply (R.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hs (hM a t x v))).mpr
  intro J
  rw [Real.norm_eq_abs]
  exact (hb J a t ht x v).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun J _ => hC J) (Finset.mem_univ J)) (hM a t x v))

end Boltzmann
