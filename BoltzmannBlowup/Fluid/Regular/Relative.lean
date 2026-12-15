module

public import BoltzmannBlowup.Fluid.Regular.KernelDifference
public import BoltzmannBlowup.Regularity.Geometry

/-!
# Relative velocities for the material equation

In `sec:regular` we differentiate the conjugated equation using the
relative displacement of the partner velocity as the integration
variable. This makes the arguments of both input functions translations,
independent of the phase point. The square root Maxwellian remains a
smooth integrable multiplier.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open BoltzmannBlowup.Regular (Split incoming outgoing shift)

namespace BoltzmannBlowup.Fluid.Regular

/-- The contribution of an incoming or outgoing velocity pair, including
the square root Maxwellian of the partner velocity. -/
def relativePair (P : Split) (ε t : ℝ) (F : Phase → ℝ) (p : CollisionSpace) (z : Phase) : ℝ :=
  equilibrium (z + (0,p.1)) * (F (shift (t/ε) z (P.left p)) * F (shift (t/ε) z (P.right p)))

/-- Gain minus loss in the relative velocity variable. -/
def relativeTerm (ε t : ℝ) (F : Phase → ℝ) (p : CollisionSpace) (z : Phase) : ℝ :=
  relativePair outgoing ε t F p z - relativePair incoming ε t F p z

/-- Translation covariance of the first post-collisional velocity. -/
theorem translate_postV (v b σ : Vel) : v + postV 0 b σ = postV v (v + b) σ := by
  unfold postV
  rw [sub_add_eq_sub_sub,sub_self]
  module

/-- Translation covariance of the second post-collisional velocity. -/
theorem translate_postW (v b σ : Vel) : v + postW 0 b σ = postW v (v + b) σ := by
  unfold postW
  rw [sub_add_eq_sub_sub,sub_self]
  module

/-- Relative shifts are ordinary phase translations in free coordinates. -/
theorem fibre_translate (ε t : ℝ) (F : Phase → ℝ) (z : Phase) (u : Vel) :
    F (shift (t/ε) z u) = fibre ε t F z (z.2+u) := by
  change F (z.1 + (-(t/ε)) • u,z.2+u) = _
  simp only [fibre,freeX,neg_div]
  congr 2
  module

/-- Pointwise identification of the translated integrand. -/
theorem relativeTerm_eq (ε t : ℝ) (F : Phase → ℝ) (p : CollisionSpace) (z : Phase) :
    relativeTerm ε t F p z =
      gammaTerm (fibre ε t F z) (fibre ε t F z) z.2 (z.2+p.1,p.2) := by
  simp only [relativeTerm,relativePair,equilibrium,Prod.snd_add,outgoing,incoming,
    fibre_translate,translate_postV,translate_postW,add_zero,gammaTerm_self,QplusTerm,mul_sub]

/-- Identity obtained by translating the velocity variable in the
collision integral. -/
theorem translate_collision (v : Vel) (f : CollisionSpace → ℝ) :
    (∫ p : CollisionSpace, f (v+p.1,p.2) ∂collisionMeasure) = ∫ p, f p ∂collisionMeasure := by
  have hp := (measurePreserving_add_left volume v).prod (MeasurePreserving.id scattering)
  have he : MeasurableEmbedding (Prod.map (fun b => v+b) (id : Metric.sphere (0 : Vel) 1 → _)) :=
    (MeasurableEquiv.addLeft v).measurableEmbedding.prodMap MeasurableEmbedding.id
  exact hp.integral_comp he _

/-- The right hand side is an integral of the translated integrand. -/
theorem source_relative (ε t : ℝ) (F : Phase → ℝ) (z : Phase) :
    source ε t F z =
      ε⁻¹ ^ 2 * (∫ p, relativeTerm ε t F p z ∂collisionMeasure) := by
  simp only [source,Γ,relativeTerm_eq,translate_collision]

/-- Absolute convergence of the translated integral. -/
theorem integrable_relativeTerm {F : Phase → ℝ} {L : ℝ} (hc : Continuous F)
    (hb : ∀ z, |F z| ≤ L) (ε t : ℝ) (z : Phase) :
    Integrable (fun p => relativeTerm ε t F p z) collisionMeasure := by
  simp only [relativeTerm_eq]
  have hF := continuous_fibre hc ε t z
  exact ((measurePreserving_add_left volume z.2).prod (MeasurePreserving.id scattering)
    ).integrable_comp_of_integrable (integrable_gammaTerm hF hF (fun _ => hb _) (fun _ => hb _) _)

/-- The velocity tail is integrable at every output velocity. -/
theorem integrable_translated_tail (v : Vel) :
    Integrable (fun p : CollisionSpace => tail (v+p.1)) collisionMeasure :=
  (integrable_tail.comp_add_left v).comp_fst scattering

/-- Its integral is independent of the output. -/
theorem integral_translated_tail (v : Vel) :
    (∫ p : CollisionSpace, tail (v+p.1) ∂collisionMeasure) = ∫ u, tail u := by
  change (∫ p : CollisionSpace, tail (v+p.1) ∂(volume : Measure Vel).prod scattering) = _
  rw [integral_fun_fst (fun u => tail (v+u)),integral_add_left_eq_self]
  rw [probReal_univ,one_smul]

end BoltzmannBlowup.Fluid.Regular
