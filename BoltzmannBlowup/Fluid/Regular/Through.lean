module

public import BoltzmannBlowup.Fluid.Regular.Classical
public import BoltzmannBlowup.Fluid.Statement

/-!
# The solutions smooth through the designated time

For the final assertion of Theorem 1 (`th:main`), each member of the
regular family satisfies the same classical-solution and initial-data
conditions as the singular families. In particular the two collision
integrals and velocity moment converge absolutely, including on the
longer interval from `sec:regular`.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.Regular

variable {ε S T a : ℝ} {G : ℝ → Gas}

/-- Initial regularity, positivity and rapid local velocity decay in
the sense of Theorem 1. -/
theorem RegularFamily.initial (h : RegularFamily ε S G) (hS : 0 ≤ S)
    (ha : a ∈ parameters ε) : Initial (G a) := by
  have h₀ : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl,hS⟩
  refine ⟨h.positive a ha 0 h₀,h.phase a ha 0 h₀,fun m _ => ?_,fun m k _ => ?_⟩
  · obtain ⟨C,_,hc⟩ := h.velocity m 0
    exact ⟨C,fun z => by simpa only [pow_zero,one_mul] using hc a ha 0 h₀ z⟩
  · obtain ⟨C,_,hc⟩ := h.velocity m k
    exact ⟨C,fun x v _ => hc a ha 0 h₀ (x,v)⟩

/-- A continuous density with square-root Maxwellian upper envelope has
a finite mass, a finite first moment and finite gain at every velocity. -/
theorem gaussian_integrals {F : Vel → ℝ} {C : ℝ}
    (hc : Continuous F) (hC : 0 < C) (hb : ∀ v, |F v| ≤ C * sqrtM v) :
    Integrable F ∧ Integrable (fun v => F v • v) ∧
      ∀ v, Integrable (QplusTerm F F v) collisionMeasure := by
  refine ⟨(integrable_sqrtM.const_mul C).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact hb v),?_,fun v => ?_⟩
  · refine ((integrable_norm_pow_mul_sqrtM 1).const_mul C).mono'
      (hc.smul continuous_id).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [norm_smul,Real.norm_eq_abs,pow_one]
    exact (mul_le_mul_of_nonneg_right (hb v) (norm_nonneg _)).trans_eq (by ring)
  have hq : Continuous (QplusTerm F F v) := by unfold QplusTerm postV postW; fun_prop
  refine (partner_integrable.const_mul (C^2 * sqrtM v)).mono'
    hq.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs,QplusTerm,abs_mul]
  refine (mul_le_mul (hb _) (hb _) (abs_nonneg _)
    (mul_nonneg hC.le (sqrtM_pos _).le)).trans_eq ?_
  rw [mul_mul_mul_comm,sqrtM_pair,← sq,mul_assoc]

/-- The initial family gives classical solutions on every shorter
or equal interval. -/
theorem RegularFamily.classical (h : RegularFamily ε S G) (hT : T ≤ S)
    (ha : a ∈ parameters ε) : ClassicalSolution ε T (G a) := by
  have hs : Ico 0 T ⊆ Icc 0 S := fun _ ht => ⟨ht.1,ht.2.le.trans hT⟩
  refine ⟨?_,fun t ht => h.positive a ha t (hs ht),
    ((h.smooth a ha).mono (Set.prod_mono hs Subset.rfl)).of_le (by simp),
    fun t ht => h.phase a ha t (hs ht),?_,fun t ht y v =>
      (h.flow a ha t (hs ht) y v).mono hs⟩
  · obtain ⟨C,_,hc⟩ := h.velocity 0 0
    refine ⟨C,fun t ht x v => ?_⟩
    exact (le_abs_self _).trans (by
      simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,one_mul,Function.uncurry]
        using hc a ha t (hs ht) (x,v))
  intro t ht x
  obtain ⟨_,C,_,hC,hb⟩ := h.gaussian
  have hc : Continuous (G a t x) :=
    (h.phase a ha t (hs ht)).continuous.comp (f := fun v => (x,v)) (by fun_prop)
  exact gaussian_integrals hc hC (fun v =>
    (abs_of_pos (h.positive a ha t (hs ht) x v)).trans_le (hb a ha t (hs ht) x v).2)

/-- The regular gas is smooth through every time less than the right
endpoint of the common interval. -/
theorem RegularFamily.smooth_through (h : RegularFamily ε S G) (hT : T < S)
    (ha : a ∈ parameters ε) : SmoothThrough ε T (G a) :=
  ⟨S,hT,h.classical le_rfl ha,h.smooth a ha⟩

end BoltzmannBlowup.Fluid.Regular
