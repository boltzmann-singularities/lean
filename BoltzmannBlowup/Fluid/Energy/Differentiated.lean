module

public import BoltzmannBlowup.Fluid.Energy.Equation

/-!
# The differentiated error equation

For the comparison in `sec:regular`, `differentiated_error` gives a
transport equation for each spatial derivative. The microscopic residual
has a bound `microSize` in which the sizes of the residual coefficients
enter only through terms multiplied by ε². This distinction keeps the
growth rate independent of the choice of these coefficients.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Fluid.Energy

open BoltzmannBlowup.Fluid.Regular

/-- Bound for the microscopic source. The variable X is the current
squared spatial norm of the error. -/
def microSize (ε U V X : ℝ) : ℝ :=
  2 * (2 * (productConstant * X * X + 2 ^ 2 * (productConstant * (count * U) * X)) +
    ε ^ 2 * (2 * (V + productConstant * (count * V) * (count * V))))

/-- Regularity of the error and equations for all the derivatives in
the norm. Each equation includes the bounds on its two types of sources. -/
structure ErrorSolution (ε S U V W : ℝ) (e : Gas) : Prop where
  /-- Some uniform L² estimate holds on the given interval of existence. -/
  regular : ∃ E : ℝ, Controlled S e E
  /-- Evolution and quantitative bounds for each spatial derivative. -/
  derivative : ∀ l : List (Fin 3), l.length ≤ 6 →
    ∃ p r : Series, Strip S (forcing ε (jet l e) p r) ∧
      Evolves ε S (jet l e) (forcing ε (jet l e) p r) ∧
      ∀ t ∈ Icc 0 S, Microscopic (p t) (microSize ε U V (energy (e t))) ∧
        SquareBound phaseVolume (r t) W

variable {ε S E U V W : ℝ} {g A e f₁ f₂ f₃ r : Gas} {l : List (Fin 3)}

/-- Differentiated form of the microscopic terms alone. -/
theorem microscopic_chain (ε : ℝ) (he : Controlled S e E) (ha : Controlled S A U)
    (h₁ : Controlled S f₁ V) (h₂ : Controlled S f₂ V) (h₃ : Controlled S f₃ V)
    (hl : l.length ≤ 6) :
    ∃ p : Series, Chain S l
      (microscopicPart ε (jet [] e) (jet [] A) (jet [] f₁) (jet [] f₂) (jet [] f₃)) p ∧
      ∀ t ∈ Icc 0 S, Microscopic (p t) (microSize ε U V (energy (e t))) := by
  obtain ⟨q, hq, hq'⟩ := collision_chain he he hl
  obtain ⟨u, hu, hu'⟩ := collision_chain ha he hl
  obtain ⟨v, hv, hv'⟩ := uniform_collision_chain h₂ h₃ hl
  have hlin := (h₁.chain hl).linearise
  refine ⟨_, (hq.add (hu.scale 2)).sub ((hlin.add hv).scale ε), ?_⟩
  intro t ht
  have h : Microscopic (u t) (productConstant * (count * U) * energy (e t)) :=
    (hu' t ht).widen (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ha.energy_le ht) productConstant_pos.le) (energy_nonneg _))
  exact ((hq' t ht).add (h.scale 2)).sub
    ((((h₁.square hl ht).microscopic).add (hv' t ht)).scale ε)

/-- The coefficients of the linearised equation do not involve position. -/
theorem Chain.forcing {a a' p p' b b' : Series} (ha : Chain S l a a')
    (hp : Chain S l p p') (hb : Chain S l b b') (ε : ℝ) :
    Chain S l (Energy.forcing ε a p b) (Energy.forcing ε a' p' b') :=
  ((ha.linearise.scale _).add (hp.scale _)).sub hb

/-- Every approximate fluctuation supplies a differentiated error system
for any exact fluctuation on the same strip. -/
theorem differentiated_error (he : 0 < ε) (hg : Fluctuation ε S g)
    (hA : Approximation ε S U V W A) : ErrorSolution ε S U V W (g - A) := by
  obtain ⟨E, f₁, f₂, f₃, r, hd, h₁, h₂, h₃, hr, hflow⟩ := difference_equation he hg hA
  refine ⟨⟨E, hd⟩, ?_⟩
  intro l hl
  obtain ⟨p, hp, hp'⟩ := microscopic_chain ε hd hA.1 h₁ h₂ h₃ hl
  have h := (hd.chain hl).forcing hp (hr.chain hl) ε
  exact ⟨p, jet l r, h.tgt, hflow.jet hd hl h, fun t ht => ⟨hp' t ht, hr.square hl ht⟩⟩

end BoltzmannBlowup.Fluid.Energy
