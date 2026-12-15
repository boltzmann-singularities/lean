module

public import BoltzmannBlowup.Fluid.LerayEntropy.RefMeasure
public import BoltzmannBlowup.Fluid.Renormalized.Source
public import BoltzmannBlowup.Fluid.Energy.Collision

/-!
# The signed collision operator in reflection form

The angular identity of Remark 4 in `sec:conclude` applies both to
the signed Maxwell collision operator and to entropy production.
The signed formula holds for almost every incoming velocity for
each measurable density of finite mass.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open Metric Submodule
open scoped ENNReal Real RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Reflection

variable {f g : Vel → ℝ} {v : Vel}

/-- Ordinary, unweighted partner and angular measure in reflection coordinates. -/
abbrev product : Measure CollisionSpace := volume.prod area

private theorem gain_meas (v : Vel) (hf : Measurable f) (hg : Measurable g) :
    Measurable (QplusTerm f g v) := by
  unfold QplusTerm postV postW
  fun_prop

private theorem gain_eq (f g : Vel → ℝ) (v : Vel) (p : CollisionSpace) :
    QplusTerm f g v (transform v p) = f (first v p.1 p.2) * g (second v p.1 p.2) := by
  exact congrArg (fun q : Vel × Vel => f q.1 * g q.2) (pair v p.1 p.2)

/-- The gain term has the reflection integral representation. -/
theorem gain (v : Vel) (hf : Measurable f) (hg : Measurable g) :
    Qplus f g v = ∫ p,
      b (v-p.1) p.2 * (f (first v p.1 p.2) * g (second v p.1 p.2)) ∂product := by
  rw [Qplus,transform_integral v (gain_meas v hf hg)]
  simp_rw [gain_eq]

/-- The signed density in the collision integral of GSR. -/
def signed (f : Vel → ℝ) (v : Vel) (p : CollisionSpace) :=
  b (v-p.1) p.2 * (f (first v p.1 p.2) * f (second v p.1 p.2) - f v * f p.1)

/-- Signed collision integral at each velocity with a finite gain term. -/
theorem formula (hm : Measurable f) (hi : Integrable f)
    (hq : Integrable (QplusTerm f f v) collisionMeasure) :
    Integrable (signed f v) product ∧ Q f f v = ∫ p, signed f v p ∂product := by
  have ht : Measurable (fun p => QplusTerm f f v p - f v * f p.1) :=
    (gain_meas v hm hm).sub (measurable_const.mul (hm.comp measurable_fst))
  have he := (transform_integrable v ht).mp (hq.sub ((hi.comp_fst scattering).const_mul (f v)))
  have hd := (Renormalized.collision_signed hi hq).trans (transform_integral v ht)
  simp_rw [gain_eq] at he hd
  exact ⟨he,hd⟩

/-- The formula holds at almost every velocity for each finite-mass density. -/
theorem formula_ae (hm : Measurable f) (hi : Integrable f) :
    ∀ᵐ v, Integrable (signed f v) product ∧ Q f f v = ∫ p, signed f v p ∂product := by
  have hq : ∀ᵐ v, Integrable (QplusTerm f f v) collisionMeasure :=
    (Energy.after_preserving.integrable_comp_of_integrable (hi.mul_prod hi)).prod_right_ae
  exact hq.mono fun _ hv => formula hm hi hv

/-- Angular production with the reflection density and the usual one-quarter factor. -/
def production (f : Vel → ℝ) (v : Vel) (p : CollisionSpace) :=
  let a := f (first v p.1 p.2) * f (second v p.1 p.2)
  let c := f v * f p.1
  b (v-p.1) p.2 * ((a-c) * Real.log (a/c) / 4)

/-- Integrating production in the reflected partner variables gives the
same local production as in the renormalized entropy inequality. -/
theorem production_formula (hm : Measurable f) (v : Vel) :
    Renormalized.partialProduction f v = ∫ p, production f v p ∂product := by
  have ha := gain_meas v hm hm
  have hc : Measurable (fun p : CollisionSpace => f v * f p.1) :=
    measurable_const.mul (hm.comp measurable_fst)
  have ht : Measurable (fun p => Moments.production f (v,p)) :=
    ((ha.sub hc).mul (ha.div hc).log).div_const _
  rw [Renormalized.partialProduction,transform_integral v ht]
  simp only [Moments.production,gain_eq]
  rfl
end BoltzmannBlowup.Fluid.Reflection
