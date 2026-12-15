module

public import BoltzmannBlowup.Fluid.Moments.Transport

/-!
# The broad uniqueness class of nonnegative mild solutions

Remark after `sec:conclude`. Here only the fluctuation belongs to the
phase L¹ space. We use jointly measurable representatives on the closed
time slab, a characteristic identity almost everywhere in phase for
each time, and an integrable majorant of the essential supremum of
the spatial density. No upper or lower pointwise velocity weight is
imposed on the comparison solution.
The main declarations are `Admissible.bound` and `Admissible.difference`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open BoltzmannBlowup.Fluid.Moments

namespace BoltzmannBlowup.Fluid.Uniqueness

/-- An L¹ in time majorant for the essential supremum of the density.
This condition ignores exceptional times and spatial null sets. -/
def DensityBound (U : ℝ) (F : Gas) (a : ℝ → ℝ) : Prop :=
  IntegrableOn a (Icc 0 U) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 U), ∀ᵐ x ∂volume, rho F t x ≤ a t

/-- Nonnegativity in spacetime, up to null sets. -/
def Nonnegative (U : ℝ) (F : Gas) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc 0 U), ∀ᵐ x ∂volume, ∀ᵐ v ∂volume, 0 ≤ F t x v

/-- Mild solutions in the uniqueness class of the local continuation remark.
For measurability, the values outside the slab are replaced by endpoint
values. This places no restrictions on the original gas outside the slab. -/
structure Admissible (ε U : ℝ) (F : Gas) : Prop where
  /-- Joint measurability up to the endpoints. -/
  measurable : Joint (extend U F)
  /-- Nonnegativity for almost every time, position and velocity. -/
  nonnegative : Nonnegative U F
  /-- Integrable density majorant. -/
  density : ∃ a, DensityBound U F a
  /-- The spatially homogeneous part must be subtracted before using L¹. -/
  fluctuation : ∀ t ∈ Icc 0 U, Integrable (Function.uncurry (F t - equilibrium))
    (volume.prod volume)
  /-- Continuity of the fluctuation in the phase L¹ norm. -/
  continuous : ∀ t ∈ Icc 0 U,
    Tendsto (fun s => phaseNorm 0 (F s - F t)) (𝓝[Icc 0 U] t) (𝓝 0)
  /-- Existence of the integrals in the characteristic formula. -/
  flight : ∀ᵐ z : Phase ∂volume.prod volume, IntegrableOn
    (fun s => Mild.signed ε F s (freeX ε s z.1 z.2) z.2) (Icc 0 U)
  /-- The initial value plus the signed source integral, for each time. -/
  mild : ∀ t ∈ Icc 0 U, ∀ᵐ z : Phase ∂volume.prod volume,
    F t (freeX ε t z.1 z.2) z.2 = F 0 z.1 z.2 +
      ∫ s in Icc 0 t, Mild.signed ε F s (freeX ε s z.1 z.2) z.2

/-- Equality in phase space up to null sets. -/
def Same (f g : Vel → Vel → ℝ) : Prop :=
  Function.uncurry f =ᵐ[volume.prod volume] Function.uncurry g

variable {ε U : ℝ} {F G : Gas} {s t : ℝ}

/-- Measurability at every time of an admissible gas. -/
theorem Admissible.slice (hf : Admissible ε U F) (ht : t ∈ Icc 0 U) :
    Measurable (Function.uncurry (F t)) := by
  rw [← extend_eq F ht]
  exact hf.measurable.slice t

/-- Zero-order phase weight is just the absolute value. -/
theorem phaseWeight_zero (f : Vel → Vel → ℝ) (z : Phase) :
    phaseWeight 0 f z = |f z.1 z.2| := by simp [phaseWeight]

/-- A quantitative bound at the exact zero-order norm. -/
theorem Admissible.bound (hf : Admissible ε U F) (ht : t ∈ Icc 0 U) :
    Bound 0 (F t - equilibrium) (phaseNorm 0 (F t - equilibrium)) := by
  have hm : Measurable (Function.uncurry equilibrium) := by
    unfold Function.uncurry equilibrium M
    fun_prop
  refine ⟨(hf.slice ht).sub hm,?_,le_rfl⟩
  unfold phaseWeight
  simpa only [Real.rpow_zero, one_mul, Function.uncurry]
    using (hf.fluctuation _ ht).abs

/-- The distance of any two admissible slices is finite. -/
theorem Admissible.difference (hf : Admissible ε U F) (hg : Admissible ε U G)
    (hs : s ∈ Icc 0 U) (ht : t ∈ Icc 0 U) :
    Bound 0 (F s - G t) (phaseNorm 0 (F s - G t)) := by
  have hi := (hf.bound hs).sub (hg.bound ht)
  rw [sub_sub_sub_cancel_right] at hi
  exact hi.exact_norm

end BoltzmannBlowup.Fluid.Uniqueness
