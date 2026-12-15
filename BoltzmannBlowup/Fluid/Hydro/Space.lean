module

public import BoltzmannBlowup.Fluid.Hydro.Envelope
public import BoltzmannBlowup.Fluid.Space.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Smooth fluid slices in the profile space

We deduce the spatial integrability required in `eq:profile` and the
divergence equation for the vector representative from the component
bounds in `eq:NS`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

open Regular

variable {ν S T t : ℝ} {u : Field} {p : ℝ → Vel → ℝ}

/-- Decompose the vector norm into a sum of scalar bounds. -/
theorem norm_le_axis_sum (v : Vel) : ‖v‖ ≤ ∑ i, |v i| := by
  calc
    _ = ‖∑ i, v i • axis i‖ := by rw [sum_axis]
    _ ≤ ∑ i, ‖v i • axis i‖ := norm_sum_le _ _
    _ = _ := by simp [norm_smul, axis]

/-- Continuity of each component gives continuity of a vector-valued function. -/
theorem continuousOn_vel {α : Type*} [TopologicalSpace α] {s : Set α} {v : α → Vel}
    (hv : ∀ i, ContinuousOn (fun x => v x i) s) : ContinuousOn v s := by
  refine (continuousOn_finsetSum Finset.univ
    (fun i _ => (hv i).smul (continuousOn_const (c := axis i)))).congr fun x _ => ?_
  exact (sum_axis (v x)).symm

/-- L² membership and a uniform pointwise bound imply L⁶ membership. -/
theorem memLp_six_of_two {E : Type*} [NormedAddCommGroup E]
    {f : Vel → E} (hf : MemLp f 2 volume) {C : ℝ} (hc : ∀ x, ‖f x‖ ≤ C) :
    MemLp f 6 volume := by
  apply (integrable_norm_rpow_iff hf.aestronglyMeasurable (by norm_num : (6:ℝ≥0∞) ≠ 0)
    (by norm_num)).mp
  norm_num
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  refine (hi.const_mul (C^4)).mono'
    (hf.aestronglyMeasurable.norm.pow 6) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity), show (6:ℕ) = 4+2 by rfl, pow_add]
  gcongr
  exact hc x

/-- Derivatives of the coordinates agree with the coordinates of the derivative. -/
theorem component_spatialDerivative {v : Vel → Vel} (hv : Differentiable ℝ v)
    (i j : Fin 3) (x : Vel) :
    spatialDerivative j v x i = xDeriv [j] (fun y => v y i) x := by
  have H := (EuclideanSpace.proj i (𝕜 := ℝ)).hasFDerivAt.comp x (hv x).hasFDerivAt
  change _ = fderiv ℝ (EuclideanSpace.proj i ∘ v) x (axis j)
  rw [H.fderiv]
  rfl

/-- Smoothness of the vector-valued velocity. -/
theorem NavierStokes.smooth (h : NavierStokes ν S u p) (ht : t ∈ Icc 0 S) :
    ContDiff ℝ ∞ (u t) :=
  contDiff_euclidean.mpr fun i => (h.velocity i).smooth _ ht

/-- Joint continuity of the vector-valued velocity. -/
theorem NavierStokes.continuous (h : NavierStokes ν S u p) :
    ContinuousOn (Function.uncurry u) (Icc 0 S ×ˢ univ) :=
  continuousOn_vel fun i => (h.velocity i).continuous []

/-- All spatial derivatives of the scalar components are square-integrable. -/
theorem HydroRegular.memLp_two {f : ℝ → Vel → ℝ} (h : HydroRegular S f) (ht : t ∈ Icc 0 S)
    (l : List (Fin 3)) : MemLp (xDeriv l (f t)) 2 volume := by
  obtain ⟨_, _, hC⟩ := h.bounds l
  exact (memLp_two_iff_integrable_sq
    (smooth_xDeriv (h.smooth _ ht) l).continuous.aestronglyMeasurable).mpr (hC t ht).2.1

/-- The velocity is square-integrable. -/
theorem NavierStokes.memLp_two (h : NavierStokes ν S u p) (ht : t ∈ Icc 0 S) :
    MemLp (u t) 2 volume :=
  memLp_piLp_iff.mpr fun i => (h.velocity i).memLp_two ht []

/-- A uniform supremum bound for the velocity. -/
theorem NavierStokes.bound (h : NavierStokes ν S u p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 S, ∀ x, ‖u t x‖ ≤ C := by
  choose C hc hC using fun i => (h.velocity i).bounds []
  refine ⟨∑ i, C i, Finset.sum_nonneg fun _ _ => hc _, fun t ht x => ?_⟩
  exact (norm_le_axis_sum _).trans (Finset.sum_le_sum fun i _ => (hC i t ht).1 x)

/-- Every smooth fluid slice belongs to X. -/
theorem NavierStokes.memX (h : NavierStokes ν S u p) (ht : t ∈ Icc 0 S) : MemX (u t) := by
  obtain ⟨_, _, hC⟩ := h.bound
  refine ⟨h.smooth ht, memLp_six_of_two (h.memLp_two ht) (hC _ ht), fun j => ?_⟩
  apply memLp_piLp_iff.mpr
  intro i
  simp only [component_spatialDerivative ((h.smooth ht).differentiable (by simp))]
  exact (h.velocity i).memLp_two ht [j]

/-- Component formulation of incompressibility implies the vector formulation. -/
theorem NavierStokes.solenoidal (h : NavierStokes ν S u p) (ht : t ∈ Icc 0 S) :
    solenoidal (u t) := by
  intro x
  simp only [component_spatialDerivative ((h.smooth ht).differentiable (by simp))]
  exact h.div _ ht x

/-- Find a compact slab containing any time strictly before the terminal time. -/
theorem StrongFlow.slab (h : StrongFlow ν T u) (ht : t ∈ Ico 0 T) :
    ∃ S ∈ Ioo t T, ∃ p, NavierStokes ν S u p := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨S, hS, hS'⟩ := exists_between ht.2
  exact ⟨S, ⟨hS,hS'⟩, p, hp S ⟨ht.1.trans_lt hS, hS'⟩⟩

/-- Membership before the singular time, without any assumption on the profile. -/
theorem StrongFlow.memX (h : StrongFlow ν T u) (ht : t ∈ Ico 0 T) : MemX (u t) := by
  obtain ⟨_, hS, _, h⟩ := h.slab ht
  exact h.memX ⟨ht.1,hS.1.le⟩

/-- Solenoidality on the full interval of existence. -/
theorem StrongFlow.solenoidal (h : StrongFlow ν T u) (ht : t ∈ Ico 0 T) :
    solenoidal (u t) := by
  obtain ⟨_, hS, _, h⟩ := h.slab ht
  exact h.solenoidal ⟨ht.1,hS.1.le⟩

end BoltzmannBlowup.Fluid
