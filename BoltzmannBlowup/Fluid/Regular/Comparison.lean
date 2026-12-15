module

public import BoltzmannBlowup.Fluid.Regular.Global
public import BoltzmannBlowup.Fluid.Energy.Comparison
public import BoltzmannBlowup.Fluid.Energy.Restrictions
public import BoltzmannBlowup.Fluid.Expansion.Comparison
public import BoltzmannBlowup.Fluid.Expansion.Statement

/-!
# Continuation and the comparison profile

The fluctuation comparison of `sec:regular`, `eq:approx` applies to each
bounded material solution on each shorter time interval. It gives both
the a priori estimate required to continue the solution and the error
from the leading hydrodynamic fluctuation at each spatial point.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Fluid.Regular

open Energy (Approximation InitialError Comparison SquareBound)
open Expansion (lead)

/-- Leading-order parameters for a family of approximate fluctuations.
The coefficient of the thermal error can be chosen small independently
of the leading energy bound. -/
structure ApproximateData (ε S L V η : ℝ) (u : Field) (ψ : Vel → ℝ) (d : Gas) : Prop where
  /-- Nonnegative estimate for the correctors. -/
  nonneg : 0 ≤ V
  /-- Positive thermal error coefficient. -/
  thermal : 0 < η
  /-- Prepared family of exact initial data. -/
  prepared : Prepared ε d
  /-- Comparison profile and both approximation errors at each parameter. -/
  profile : ∀ a ∈ parameters ε, ∃ A : Gas,
    Approximation ε S L V (V*ε^2 + η*a^2) A ∧
    InitialError (V*ε^2) (d a) (A 0) ∧
    ∀ t ∈ Icc 0 S, ∀ x,
      Integrable (fun v => (A t x v - sqrtM v * lead (u t x) (a * ψ x) v)^2) ∧
      (∫ v, (A t x v - sqrtM v * lead (u t x) (a * ψ x) v)^2) ≤ V*ε^2

/-- Squared error bound relative to the corrected profile. -/
def comparisonError (C V η ε a : ℝ) : ℝ :=
  C * (V*ε^2 + ε^2 * (V+V^2) + (V*ε^2 + η*a^2))

/-- Squared error after removal of the correctors. -/
def leadingError (C V η ε a : ℝ) : ℝ :=
  2 * (comparisonError C V η ε a + V*ε^2)

/-- The comparison estimate can be used simultaneously over the
parameter interval. -/
def Admissible (C V η ε : ℝ) : Prop :=
  ∀ a ∈ parameters ε, comparisonError C V η ε a ≤ 1/2

variable {ε S L V η C T B : ℝ} {u : Field} {ψ : Vel → ℝ} {d : Gas}

/-- Comparison with the leading fluctuation, with uniform velocity
energy control on every closed interval of existence. -/
theorem ApproximateData.compare (h : ApproximateData ε S L V η u ψ d)
    (hε : 0 < ε) (hc : Comparison S L C) (had : Admissible C V η ε)
    (hT : T ∈ Icc 0 S) (hB : 0 ≤ B) (q : Sample ε T B d)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vel) :
    SquareBound volume (fluctuation ε q.H t x) C ∧
    SquareBound volume (fun v => fluctuation ε q.H t x v -
      sqrtM v * lead (u t x) (q.a * ψ x) v) (leadingError C V η ε q.a) := by
  have hV := h.nonneg
  have hη := h.thermal
  have hf := h.prepared.fluctuation_regular hε hB hT.1 q
  obtain ⟨_,hg⟩ := hf.controlled
  obtain ⟨A,hA,hi,ha⟩ := h.profile q.a q.parameter
  have hA' := hA.mono hT.2
  rw [← fluctuation_initial hε (q.mild.initial hT.1)] at hi
  have he := hc hε hT.1 hT.2 hV (by positivity) (by positivity) hf hA' hi
    (had q.a q.parameter) t ht x
  have h₀ : ([] : List (Fin 3)).length ≤ 6 := by simp
  have h₁ := hg.square_slice h₀ ht x
  have h₂ := hA'.1.square_slice h₀ ht x
  refine ⟨h₁.widen he.2,?_⟩
  have h₃ : SquareBound volume (fun v => fluctuation ε q.H t x v - A t x v)
      (comparisonError C V η ε q.a) :=
    ⟨(h₁.sub h₂).meas,(h₁.sub h₂).int,he.1⟩
  have h₄ : SquareBound volume
      (fun v => A t x v - sqrtM v * lead (u t x) (q.a * ψ x) v) (V*ε^2) := by
    have hlead : Continuous (fun v => sqrtM v * lead (u t x) (q.a * ψ x) v) := by
      have := continuous_sqrtM
      unfold lead Expansion.C
      fun_prop
    have ha' := ha t ⟨ht.1,ht.2.trans hT.2⟩ x
    exact ⟨h₂.meas.sub hlead.measurable,ha'.1,ha'.2⟩
  simpa only [leadingError,sub_add_sub_cancel] using h₃.add h₄

/-- Comparison gives the uniform control used to remove the truncation. -/
theorem ApproximateData.uniform (h : ApproximateData ε S L V η u ψ d)
    (hε : 0 < ε) (hc : Comparison S L C) (had : Admissible C V η ε) :
    UniformControl ε S C d := by
  intro T hT B hB q t ht x
  have hg := (h.compare hε hc had hT hB q ht x).1
  exact ⟨hg.int,hg.le⟩

/-- The regular gas exists on the full time interval whenever the
profile is in the admissible error range. -/
theorem ApproximateData.evolution (h : ApproximateData ε S L V η u ψ d)
    (hε : 0 < ε) (hC : 0 < C) (hc : Comparison S L C) (had : Admissible C V η ε) :
    ∃ B H, Evolution ε S B d H :=
  h.prepared.evolution hε hC.le (h.uniform hε hc had)

end BoltzmannBlowup.Fluid.Regular
