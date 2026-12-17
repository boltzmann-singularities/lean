module

public import Boltzmann.Construction.PhaseExpansion
public import Boltzmann.Fast.Transport
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Reconstructing the phase and joint derivatives

For §5, the singular operator is differentiated first along ordinary
coordinate lines. A telescoping application of the mean value theorem
recovers its Fréchet derivative. The same argument works for a time
increment within an interval, including one-sided derivatives.

Section 5 (`sec:limit`). See `Fast.phase_from_lines` and `Fast.joint_from_phase`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast

open Set Filter Topology
open scoped ContDiff

/-- One term of the telescoping difference along coordinate lines.
The previous coordinates have already been changed by the map p. -/
theorem coordinate_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F D : E → ℝ} {x e : E} {p : E → E} {S : Set E}
    (d : E →L[ℝ] ℝ) (hd : ∀ z, ‖d z‖ ≤ ‖z‖)
    (hc : ContinuousWithinAt D S x) (hp : Continuous p) (hx : p x = x)
    (hm : ∀ y ∈ S, ∀ r ∈ Icc (0 : ℝ) 1, p y + (r * d (y - x)) • e ∈ S)
    (h : ∀ y ∈ S, ∀ r ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun b => F (p y + (b * d (y - x)) • e))
        (D (p y + (r * d (y - x)) • e) * d (y - x)) (Icc 0 1) r) :
    HasFDerivWithinAt (fun y => F (p y + d (y - x) • e) - F (p y)) (D x • d) S x := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp hc ε hε
  have h₀ : Continuous (fun y => dist (p y) x + ‖d (y - x)‖ * ‖e‖) := by fun_prop
  have hδ' : dist (p x) x + ‖d (x - x)‖ * ‖e‖ < δ := by simpa [hx]
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (h₀.continuousAt.eventually (gt_mem_nhds hδ'))] with y hy hh
  let c := d (y - x)
  have hb (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : dist (p y + (r * c) • e) x < δ := by
    refine lt_of_le_of_lt ?_ hh
    rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, norm_mul, Real.norm_of_nonneg hr.1]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg c) hr.2) (norm_nonneg _)
  have h₁ (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun b => F (p y + (b * c) • e) - b * (D x * c))
        ((D (p y + (r * c) • e) - D x) * c) (Icc 0 1) r := by
    refine ((h y hy r hr).sub ((hasDerivAt_id' r).mul_const (D x * c)).hasDerivWithinAt).congr_deriv ?_
    rw [sub_mul, one_mul]
  have h₂ (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) :
      ‖(D (p y + (r * c) • e) - D x) * c‖ ≤ ε * ‖y - x‖ := by
    have hr' := Ico_subset_Icc_self hr
    have hc' := hclose (hm y hy r hr') (hb r hr')
    rw [norm_mul, ← dist_eq_norm]
    exact mul_le_mul hc'.le (hd _) (norm_nonneg _) hε.le
  have ht := norm_image_sub_le_of_norm_deriv_le_segment_01' h₁ h₂
  simp only [one_mul, zero_mul, zero_smul, add_zero, sub_zero, c] at ht
  simp only [sub_self, map_zero, zero_smul, add_zero, sub_zero,
    smul_apply, smul_eq_mul]
  rwa [sub_right_comm] at ht

/-- Cartesian projection as a continuous linear functional. -/
def component : PhaseIndex → (Vel × Vel) →L[ℝ] ℝ
  | .inl i => (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ Vel Vel)
  | .inr i => (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ Vel Vel)

/-- The coordinates used in the expansion of phase tensors. -/
theorem component_apply (i : PhaseIndex) (z : Vel × Vel) :
    component i z = phaseComponent z i := by cases i <;> rfl

/-- Coordinate projections have operator norm at most one. -/
theorem norm_component_le (i : PhaseIndex) (z : Vel × Vel) : ‖component i z‖ ≤ ‖z‖ := by
  rw [Prod.norm_def, component_apply]
  cases i with
  | inl i => exact (PiLp.norm_apply_le z.1 i).trans (le_max_left _ _)
  | inr i => exact (PiLp.norm_apply_le z.2 i).trans (le_max_right _ _)

/-- Continuous partial derivatives along the six phase directions give a
Fréchet derivative. The parameter along each line is arbitrary. -/
theorem phase_from_lines {F : Vel × Vel → ℝ} {D : PhaseIndex → Vel × Vel → ℝ}
    (hc : ∀ i, Continuous (D i))
    (h : ∀ i z a, HasDerivAt (fun b : ℝ => F (z + b • phaseAxis i))
      (D i (z + a • phaseAxis i)) a) (x : Vel × Vel) :
    HasFDerivAt F (∑ i, D i x • component i) x := by
  let P (A : Finset PhaseIndex) (y : Vel × Vel) :=
    x + ∑ i ∈ A, component i (y - x) • phaseAxis i
  have hP (A : Finset PhaseIndex) :
      HasFDerivAt (fun y => F (P A y)) (∑ i ∈ A, D i x • component i) x := by
    induction A using Finset.induction_on with
    | empty => simpa [P] using hasFDerivAt_const (𝕜 := ℝ) (F x) x
    | @insert i A hi ih =>
      have hs : HasFDerivWithinAt
          (fun y => F (P A y + component i (y - x) • phaseAxis i) - F (P A y))
          (D i x • component i) univ x := by
        refine coordinate_step (component i) (norm_component_le i)
          (hc i).continuousWithinAt ?_ ?_ (fun _ _ _ _ => mem_univ _) ?_
        · unfold P
          fun_prop
        · simp [P]
        · intro y _ r _
          have hd := (hasDerivAt_id' r).mul_const (component i (y - x))
          simpa only [one_mul, Function.comp_def] using
            ((h i (P A y) _).comp r hd).hasDerivWithinAt (s := Icc 0 1)
      have ht := (hasFDerivWithinAt_univ.mp hs).add ih
      rw [Finset.sum_insert hi]
      convert ht using 1
      funext y
      simp only [P, Finset.sum_insert hi, Pi.add_apply, sub_add_cancel]
      rw [add_comm (component i _ • _), ← add_assoc]
  have he : P Finset.univ = id := by
    funext y
    simp only [P, component_apply, sum_phaseAxis, add_sub_cancel, id]
  simpa only [he, id] using hP Finset.univ

/-- Combining phase differentiability and a continuous one-sided time
partial gives joint differentiability on a time interval. -/
theorem joint_from_phase {S : Set ℝ} (hS : Convex ℝ S) {f g : Gas}
    (hc : ContinuousOn (jointGas g) (S ×ˢ univ))
    (ht : ∀ t ∈ S, ∀ x v, HasDerivWithinAt (fun a => f a x v) (g t x v) S t)
    {z : ℝ × Vel × Vel} (hz : z ∈ S ×ˢ univ) {A : Vel × Vel →L[ℝ] ℝ}
    (hf : HasFDerivAt (fun w : Vel × Vel => f z.1 w.1 w.2) A z.2) :
    HasFDerivWithinAt (jointGas f)
      (jointGas g z • ContinuousLinearMap.fst ℝ ℝ (Vel × Vel) +
        A.comp (ContinuousLinearMap.snd ℝ ℝ (Vel × Vel))) (S ×ˢ univ) z := by
  let p : ℝ × Vel × Vel → ℝ × Vel × Vel := fun y => (z.1, y.2)
  let d := ContinuousLinearMap.fst ℝ ℝ (Vel × Vel)
  have hd (y : ℝ × Vel × Vel) : ‖d y‖ ≤ ‖y‖ := by
    rw [Prod.norm_def]
    exact le_max_left _ _
  have hm (y : ℝ × Vel × Vel) (hy : y ∈ S ×ˢ (univ : Set (Vel × Vel)))
      (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : z.1 + r * (y.1 - z.1) ∈ S := by
    convert hS hz.1 hy.1 (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r) using 1
    simp only [smul_eq_mul]
    ring
  have hs := coordinate_step (F := jointGas f) (e := (1, 0)) (p := p) d hd (hc z hz)
    (by unfold p; fun_prop) rfl
    (by intro y hy r hr; exact ⟨by simpa [p, d] using hm y hy r hr, mem_univ _⟩)
    (by
      intro y hy r hr
      have h₀ := ((hasDerivAt_id' r).mul_const (y.1 - z.1)).const_add z.1
      have h₁ := (ht _ (hm y hy r hr) y.2.1 y.2.2).comp r h₀.hasDerivWithinAt (hm y hy)
      simpa [p, d, Function.comp_def, jointGas] using h₁)
  have hb := hf.comp z (hasFDerivAt_snd (𝕜 := ℝ))
  have he := hs.add hb.hasFDerivWithinAt
  convert he using 1
  funext y
  simp [Pi.add_apply, Function.comp_def, jointGas, p, d]

end Boltzmann.Fast
