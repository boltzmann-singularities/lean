module

public import BoltzmannBlowup.Fluid.Conclusion.Equation
public import BoltzmannBlowup.Fluid.Mild.Moments
public import BoltzmannBlowup.Fluid.Moments.Fubini

/-!
# Uniform smallness before the focus

The estimates after `eq:diff` can be arranged on any compact
earlier interval by taking the pulse sufficiently small. Both the
uniform in x and integrated velocity moment estimates are retained
for the initial data in Remark 4.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

open Mild Moments
open BoltzmannBlowup.Regular (norm_le_bracket)

variable {ε T S U B c D δ t : ℝ} {b : Bool} {F G H : Gas}

/-- Estimates on the difference L = F − G used in choosing the parameters. -/
structure Small (ε S : ℝ) (G F : Gas) : Prop where
  /-- Initial second moment of the perturbation. -/
  phase_cost : Moments.Bound 2 (F 0 - G 0) (ε ^ 4 / 3)
  /-- Variation of the entropy before rescaling. -/
  entropy_cost : |entropy (F 0) - entropy (G 0)| ≤ ε^4/3
  /-- Uniform bound on the second moment on the shorter interval. -/
  local_cost : ∀ t ∈ Icc 0 S, ∀ x, VBound 2 (F t x - G t x) (ε ^ 4 / 3)

private theorem third_le (ε : ℝ) : ε^4/3 ≤ ε^4 := by
  linarith only [show 0 ≤ ε^4 by positivity]

/-- The initial phase distance is of fourth order. -/
theorem Small.phase (h : Small ε S G F) : Moments.Bound 2 (F 0 - G 0) (ε ^ 4) :=
  h.phase_cost.widen (third_le ε)

/-- The entropy difference is of fourth order. -/
theorem Small.entropy_gap (h : Small ε S G F) :
    |entropy (F 0) - entropy (G 0)| ≤ ε^4 :=
  h.entropy_cost.trans (third_le ε)

/-- The local second moment is uniformly small on the shorter interval. -/
theorem Small.local_bound (h : Small ε S G F) (t : ℝ) (ht : t ∈ Icc 0 S) (x : Vel) :
    VBound 2 (F t x - G t x) (ε ^ 4) :=
  let hm := h.local_cost t ht x
  ⟨hm.measurable, hm.integrable, hm.le.trans (third_le ε)⟩

/-- The sum of all three terms in the choice of parameters in §6,
with the spatial supremum taken over the full shorter time slab. -/
theorem Small.combined (h : Small ε S G F) (hS : 0 ≤ S) :
    phaseNorm 2 (F 0 - G 0) + |entropy (F 0) - entropy (G 0)| +
      (⨆ t : Icc (0:ℝ) S, ⨆ x : Vel, moment 2 (F t x - G t x)) ≤ ε^4 := by
  have : Nonempty (Icc (0:ℝ) S) := ⟨⟨0,le_rfl,hS⟩⟩
  refine le_trans (add_le_add (add_le_add h.phase_cost.le h.entropy_cost)
    (ciSup_le fun t => ciSup_le fun x => (h.local_cost t t.2 x).le)) ?_
  exact le_of_eq (by ring)

/-- The same comparison estimates hold for the unperturbed family. -/
theorem small_refl (ε S : ℝ) (F : Gas) : Small ε S F F := by
  refine ⟨by rw [sub_self]; exact (Moments.Bound.zero 2).widen (by positivity),
    by rw [sub_self,abs_zero]; positivity,fun _ _ _ => ?_⟩
  rw [sub_self]
  have he : vWeight 2 (0 : Vel → ℝ) = (0 : Vel → ℝ) := by funext v; simp [vWeight]
  exact ⟨measurable_const,by rw [he]; simp,by unfold moment; simp only [he,Pi.zero_apply,integral_zero]; positivity⟩

/-- Short-interval control gives the absolute local second-moment estimate. -/
theorem small_local (hs : ShortControl ε T S D δ G H F) (hD : D*δ ≤ ε^4/3)
    (ht : t ∈ Icc 0 S) (x : Vel) (hm : Measurable (F t x - G t x)) :
    VBound 2 (F t x - G t x) (ε ^ 4 / 3) := by
  have hb := (hs.difference_moment _ ht x).enlarge hD
  have hi := hb.integrable ((bracket_contDiff.continuous.measurable.pow_const (2:ℕ)).mul hm)
  have he : vWeight 2 (F t x - G t x) =
      fun v => |bracket v ^ 2 * (F t x v - G t x v)| := by
    funext v
    simp only [vWeight,Pi.sub_apply,abs_mul,abs_of_nonneg (sq_nonneg (bracket v))]
    norm_num
  refine ⟨hm,?_,?_⟩
  · rw [he]
    exact hi.abs
  · rw [moment,he]
    exact hb.integral_abs_le

/-- The square integral of the initial moment is bounded by the product
of its uniform and integral bounds. -/
theorem Small.initial_square (hs : Small ε S G F) (hS : 0 ≤ S) :
    Integrable (fun x => (moment 2 (F 0 x - G 0 x)) ^ 2) ∧
    (∫ x, (moment 2 (F 0 x - G 0 x)) ^ 2) ≤ ε ^ 8 := by
  have hi := hs.phase.moment_int
  have he := hs.phase.le
  rw [hs.phase.phase_eq] at he
  let m (x : Vel) := moment 2 (F 0 x - G 0 x)
  have hb (x) : ‖m x ^ 2‖ ≤ ε ^ 4 * m x := by
    rw [Real.norm_of_nonneg (sq_nonneg _),sq]
    exact mul_le_mul_of_nonneg_right (hs.local_bound 0 ⟨le_rfl,hS⟩ x).le (moment_nonneg _ _)
  have h : Integrable (fun x => m x ^ 2) :=
    (hi.const_mul (ε ^ 4)).mono' (hi.aestronglyMeasurable.pow 2) (.of_forall hb)
  refine ⟨h,?_⟩
  have hx := integral_mono h (hi.const_mul (ε ^ 4))
    (fun x => (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hb x))
  rw [integral_const_mul] at hx
  exact hx.trans ((mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ε ^ 4)).trans_eq (by ring))

/-- The factor ε⁻¹ in the current loses one order of smallness. -/
theorem Small.moments (hs : Small ε S G F) (hε : 0 < ε) (ht : t ∈ Icc 0 S)
    (x : Vel) (hf : Integrable (F t x)) (hg : Integrable (G t x))
    (hf' : Integrable (fun v => F t x v • v)) (hg' : Integrable (fun v => G t x v • v)) :
    |rho F t x - rho G t x| ≤ ε^4 ∧
    ‖current ε F t x - current ε G t x‖ ≤ ε^3 := by
  have h := hs.local_bound t ht x
  constructor
  · rw [rho,rho,mass,mass,← integral_sub hf hg]
    exact h.mass_le (by norm_num)
  rw [current,current,← smul_sub,← integral_sub hf' hg',norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hε).le,inv_mul_le_iff₀ hε,← pow_succ']
  refine (norm_integral_le_of_norm_le h.integrable (.of_forall fun v => ?_)).trans h.le
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,mul_comm,vWeight,Pi.sub_apply]
  refine mul_le_mul_of_nonneg_right ((norm_le_bracket v).trans ?_) (abs_nonneg _)
  norm_num
  exact le_self_pow₀ (bracket_one v) (by decide)

end BoltzmannBlowup.Fluid
