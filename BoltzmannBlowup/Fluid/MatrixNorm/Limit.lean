module

public import BoltzmannBlowup.Fluid.MatrixNorm.Basic

/-!
# Matching in X with the Euclidean gradient norm

For Theorem 1 (iii), `eq:match`, the statements `Matches.matrix_limit`
and `RoughMatches.matrix_limit` use the L² norm of the full gradient.
Each has a version displaying the integral of all nine squared entries,
and a version in the weak derivative graph `CompactProfile.MatrixX`.
For smooth targets we use membership of the target in X from (H)
to check finiteness of the norms on each slice. For weak targets
`RoughMatches.regular` already contains the weak derivative identities
and finiteness for the rescaled error.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

open Rough CompactProfile MatrixNorm

variable {ε T t : ℝ} {w : Field} {dw : Gradient} {F : Gas}

/-- Every classical error slice represents an element of the weak
gradient graph. -/
theorem Matches.matrix_regular (h : Matches ε T w F) (hw : Profile T w) (ht : t ∈ Ico 0 T) :
    let a := classical (rescale (ell T t) (current ε F t - w t))
    FiniteX a ∧ Weak a := by
  have hm := ((h.mem t ht).sub (hw.mem t ht)).rescale
    (Real.sqrt_pos.mpr (sub_pos.mpr ht.2) : 0 < ell T t)
  exact ⟨finite_classical hm,weak_classical (hm.1.of_le (by simp))⟩

/-- Matching (iii) for a classical target, using the Euclidean matrix norm. -/
theorem Matches.matrix_limit (h : Matches ε T w F) (hT : 0 < T) (hw : Profile T w) :
    Tendsto (fun t => (eLpNorm (rescale (ell T t) (current ε F t - w t)) 6 volume).toReal +
      homogeneous (classical (rescale (ell T t) (current ε F t - w t))).2)
      (𝓝[<] T) (𝓝 0) := by
  let a := fun t => classical (rescale (ell T t) (current ε F t - w t))
  have hm : ∀ᶠ t in 𝓝[<] T, FiniteX (a t) :=
    (eventually_time hT).mono fun _ ht => (h.matrix_regular hw ht).1
  exact (tendsto_full_iff hm).mpr h.limit

/-- Matching (iii) for the independently prescribed weak target of Remark 2. -/
theorem RoughMatches.matrix_limit (h : RoughMatches ε T w dw F) (hT : 0 < T) :
    Tendsto (fun t => (eLpNorm (rescale (ell T t) (current ε F t - w t)) 6 volume).toReal +
      homogeneous (error T (current ε F) w dw t).2) (𝓝[<] T) (𝓝 0) := by
  have hm := (eventually_time hT).mono fun t ht => (h.regular t ht).1
  have hl := (tendsto_full_iff hm).mpr h.limit
  simpa only [full,error_value] using hl

/-- Expanded norm in (iii) for the smooth target. The square root contains
the integral of all nine squared partial derivatives of the rescaled error. -/
theorem Matches.matrix_limit_entries (h : Matches ε T w F) (hT : 0 < T) (hw : Profile T w) :
    Tendsto (fun t =>
      let v := rescale (ell T t) (current ε F t - w t)
      (eLpNorm v 6 volume).toReal + Real.sqrt (∫ x, ∑ i, ∑ j, (spatialDerivative i v x j) ^ 2))
      (𝓝[<] T) (𝓝 0) := by
  refine (h.matrix_limit hT hw).congr' ?_
  filter_upwards [eventually_time hT] with t ht
  rw [homogeneous_integral (h.matrix_regular hw ht).1]
  rfl

/-- Expanded norm in (iii) with the weak derivatives of the rescaled error. -/
theorem RoughMatches.matrix_limit_entries (h : RoughMatches ε T w dw F) (hT : 0 < T) :
    Tendsto (fun t => (eLpNorm (rescale (ell T t) (current ε F t - w t)) 6 volume).toReal +
      Real.sqrt (∫ x, ∑ i, ∑ j, ((error T (current ε F) w dw t).2 i x j) ^ 2))
      (𝓝[<] T) (𝓝 0) := by
  refine (h.matrix_limit hT).congr' ?_
  filter_upwards [eventually_time hT] with t ht
  rw [homogeneous_integral (h.regular t ht).1]

/-- The rescaled classical differences converge to zero as elements of
the Banach space X with Euclidean matrix norm. -/
theorem Matches.matrix_graph (h : Matches ε T w F) (hT : 0 < T) (hw : Profile T w) :
    ∃ g : ℝ → MatrixX, Tendsto g (𝓝[<] T) (𝓝 0) ∧ ∀ t ∈ Ico 0 T,
      let v := rescale (ell T t) (current ε F t - w t)
      (g t).val.fst =ᵐ[volume] v ∧ ∀ i, (g t).val.snd i =ᵐ[volume] spatialDerivative i v :=
  tendsto_graph (a := fun t => classical (rescale (ell T t) (current ε F t - w t))) hT
    (fun _ ht => h.matrix_regular hw ht) (h.matrix_limit hT hw)

/-- The independently prescribed target gives convergence of the actual
weak derivative graphs, including all three weak columns. -/
theorem RoughMatches.matrix_graph (h : RoughMatches ε T w dw F) (hT : 0 < T) :
    ∃ g : ℝ → MatrixX, Tendsto g (𝓝[<] T) (𝓝 0) ∧ ∀ t ∈ Ico 0 T,
      (g t).val.fst =ᵐ[volume] rescale (ell T t) (current ε F t - w t) ∧
      ∀ i, (g t).val.snd i =ᵐ[volume] (error T (current ε F) w dw t).2 i := by
  have hl : Tendsto (fun t => full (error T (current ε F) w dw t)) (𝓝[<] T) (𝓝 0) := by
    simpa only [full,error_value] using h.matrix_limit hT
  simpa only [error_value] using tendsto_graph hT h.regular hl

end BoltzmannBlowup.Fluid
