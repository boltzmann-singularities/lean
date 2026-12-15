module

public import BoltzmannBlowup.Fluid.ExactRegular.Basic
public import BoltzmannBlowup.Fluid.Regular.Through

/-!
# The exact thermal preparation as a classical solution

The derivative, positivity and decay estimates of `sec:regular`
give classical solutions in the sense of `th:main`. The upper
Gaussian bound makes the collision integrals and the full first
moment finite even at the two endpoints of the longer interval.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.Thermal

open BoltzmannBlowup.Fluid.Regular

variable {ε S T a t : ℝ} {G : ℝ → Gas}

/-- Classical initial regularity of the exact preparation. -/
theorem RegularGas.initial (h : RegularGas ε S G) (hS : 0 ≤ S)
    (ha : a ∈ parameters ε) : Initial (G a) := by
  have h₀ : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl,hS⟩
  refine ⟨h.positive a ha 0 h₀,h.phase a ha 0 h₀,fun m _ => ?_,fun m k _ => ?_⟩
  · obtain ⟨C,_,hc⟩ := h.velocity m 0
    exact ⟨C,fun z => by simpa only [pow_zero,one_mul] using hc a ha 0 h₀ z⟩
  · obtain ⟨C,_,hc⟩ := h.velocity m k
    exact ⟨C,fun x v _ => hc a ha 0 h₀ (x,v)⟩

/-- Absolute integrability of the velocity moment and the collision terms. -/
theorem RegularGas.collision (h : RegularGas ε S G) (ha : a ∈ parameters ε)
    (ht : t ∈ Icc 0 S) (x : Vel) :
    Integrable (G a t x) ∧ Integrable (fun v => G a t x v • v) ∧
      ∀ v, Integrable (QplusTerm (G a t x) (G a t x) v) collisionMeasure := by
  obtain ⟨_,C,_,hC,hb⟩ := h.gaussian
  have hc : Continuous (G a t x) :=
    (h.phase a ha t ht).continuous.comp (f := fun v => (x,v)) (by fun_prop)
  exact gaussian_integrals hc hC (fun v =>
    (abs_of_pos (h.positive a ha t ht x v)).trans_le (hb a ha t ht x v).2)

/-- Classical solvability on every subinterval starting at zero. -/
theorem RegularGas.classical (h : RegularGas ε S G) (hT : T ≤ S)
    (ha : a ∈ parameters ε) : ClassicalSolution ε T (G a) := by
  have hs : Ico 0 T ⊆ Icc 0 S := fun _ ht => ⟨ht.1,ht.2.le.trans hT⟩
  obtain ⟨_,C,_,hC,hb⟩ := h.gaussian
  obtain ⟨K,_,hk⟩ := sqrtM_bound
  exact ⟨⟨C*K,fun t ht x v => (hb a ha t (hs ht) x v).2.trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hk v)) hC.le)⟩,
    fun t ht => h.positive a ha t (hs ht),
    ((h.smooth a ha).mono (Set.prod_mono hs Subset.rfl)).of_le (by simp),
    fun t ht => h.phase a ha t (hs ht),fun _ ht => h.collision ha (hs ht),
    fun t ht y v => (h.flow a ha t (hs ht) y v).mono hs⟩

/-- Smooth continuation through every time below the regular horizon. -/
theorem RegularGas.smooth_through (h : RegularGas ε S G) (hT : T < S)
    (ha : a ∈ parameters ε) : SmoothThrough ε T (G a) :=
  ⟨S,hT,h.classical le_rfl ha,h.smooth a ha⟩

end BoltzmannBlowup.Fluid.Thermal
