module

public import BoltzmannBlowup.Regularity.TameCollision
public import BoltzmannBlowup.Regularity.PartialPhase
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Lifting differentiation under the collision integral

In the recursive differentiation in §2.5 after `eq:product` (2.7), the
velocity-dependent factors arising from time differentiation can be
expanded into finite sums. `Representation` keeps track of both a majorant
and an expression for the integral in the chosen family of fields.
`Representation.differentiate` treats time and phase paths together.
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

/-- Representation of a single weighted collision. -/
theorem Representation.atom {F G : Field} {a : CollisionSpace → ℝ}
    (hT : T < 1) (S : Split) (ha : Poly a) (hF : Tame T F) (hG : Tame T G)
    (h : E (bilinear S a F G)) :
    Representation T E (fun t z p => a p * pair S F G t z p) :=
  ⟨fun _ ht => hF.integrable hG hT S ha ht, hF.dominated hG hT S ha, _, h, fun _ _ _ => rfl⟩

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

/-- A finite sum of represented densities is again represented. -/
theorem Representation.sum {ι : Type*} (hE : LinearFamily T E) (s : Finset ι)
    (A : ι → Integrand) (h : ∀ i, Representation T E (A i)) :
    Representation T E (fun t z p => ∑ i ∈ s, A i t z p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ _ _ => integrable_zero _ _ _,fun _ => ⟨_,integrable_zero _ _ _,
      fun _ _ _ _ _ => by simp⟩,_,hE.zero, fun _ _ _ => by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih hE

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
