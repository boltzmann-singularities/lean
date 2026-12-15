module

public import BoltzmannBlowup.Collision.Measure
public import BoltzmannBlowup.Regularity.PartialPhase
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiation under the collision integral

For the regular family in §2 (`sec:regular`), `Representation` expresses
a collision integral as a field in a prescribed family, with a common
integrable majorant on bounded phase sets. The derivative along a time
or phase path passes through the integral by local domination.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology

namespace BoltzmannBlowup.Regular

/-- A family of integrands on the collision space, parametrised by time
and phase point. -/
abbrev Integrand := ℝ → Phase → CollisionSpace → ℝ

/-- Domination on bounded sets and representability of the integral in a
given family of fields. All equalities are required on the slab only. -/
structure Representation (T : ℝ) (E : Field → Prop) (U : Integrand) : Prop where
  /-- Absolute convergence at every parameter. -/
  integrable : ∀ t ∈ Icc 0 T, ∀ z, Integrable (U t z) collisionMeasure
  /-- A common majorant for all parameters in a bounded region. -/
  dominated : ∀ R, ∃ W : CollisionSpace → ℝ, Integrable W collisionMeasure ∧
    ∀ t ∈ Icc 0 T, ∀ z, radius z ≤ R → ∀ p, |U t z p| ≤ W p
  /-- On the slab, the integral agrees with a field of the family. -/
  value : ∃ H, E H ∧ ∀ t ∈ Icc 0 T, ∀ z, (∫ p, U t z p ∂collisionMeasure) = H t z

variable {T : ℝ} {E : Field → Prop} {U V : Integrand}

/-- Representation is additive. -/
theorem Representation.add (hU : Representation T E U) (hV : Representation T E V)
    (hE : LinearFamily T E) :
    Representation T E (fun t z p => U t z p + V t z p) := by
  refine ⟨fun _ ht z => (hU.integrable _ ht z).add (hV.integrable _ ht z), ?_, ?_⟩
  · intro R
    obtain ⟨A,hA,ha⟩ := hU.dominated R
    obtain ⟨B,hB,hb⟩ := hV.dominated R
    exact ⟨_,hA.add hB,fun t ht z hz p => (abs_add_le _ _).trans
      (add_le_add (ha t ht z hz p) (hb t ht z hz p))⟩
  · obtain ⟨F,hF,hf⟩ := hU.value
    obtain ⟨G,hG,hg⟩ := hV.value
    refine ⟨_,hE.add _ _ hF hG,fun t ht z => ?_⟩
    rw [integral_add (hU.integrable _ ht z) (hV.integrable _ ht z),hf t ht z,hg t ht z]

/-- Differentiate along a path whose time stays on the slab. The
representation of the derivative provides the local domination. -/
theorem Representation.differentiate (hU : Representation T E U) (hV : Representation T E V)
    (r : ℝ → ℝ) (w : ℝ → Phase) {x : ℝ} (hr : ∀ᶠ s in 𝓝 x, r s ∈ Icc 0 T)
    (hw : ContinuousAt w x)
    (hd : ∀ᶠ s in 𝓝 x, ∀ p, HasDerivAt (fun u => U (r u) (w u) p) (V (r s) (w s) p) s) :
    HasDerivAt (fun u => ∫ p, U (r u) (w u) p ∂collisionMeasure)
      (∫ p, V (r x) (w x) p ∂collisionMeasure) x := by
  obtain ⟨W,hW,hb⟩ := hV.dominated (radius (w x) + 1)
  have hR : ∀ᶠ s in 𝓝 x, radius (w s) < radius (w x) + 1 :=
    (continuous_radius.continuousAt.comp hw).tendsto.eventually (gt_mem_nhds (lt_add_one _))
  let D := {s | r s ∈ Icc 0 T ∧ radius (w s) < radius (w x) + 1 ∧
    ∀ p, HasDerivAt (fun u => U (r u) (w u) p) (V (r s) (w s) p) s}
  have hD : D ∈ 𝓝 x := hr.and (hR.and hd)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u => U (r u) (w u)) (F' := fun u => V (r u) (w u)) hD
    (hr.mono fun s hs => (hU.integrable _ hs (w s)).aestronglyMeasurable)
    (hU.integrable _ hr.self_of_nhds (w x))
    (hV.integrable _ hr.self_of_nhds (w x)).aestronglyMeasurable ?_ hW ?_).2
  · exact Eventually.of_forall fun p s hs => by
      rw [Real.norm_eq_abs]
      exact hb _ hs.1 _ hs.2.1.le p
  · exact Eventually.of_forall fun p s hs => hs.2.2 p

end BoltzmannBlowup.Regular
