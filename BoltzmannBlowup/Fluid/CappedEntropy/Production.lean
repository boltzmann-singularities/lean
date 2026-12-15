module

public import BoltzmannBlowup.Fluid.CappedEntropy.Rate

/-!
# Local entropy production with density cap

Remark 4, `sec:conclude`. Collision symmetry is used at fixed position,
where the density cap multiplies both the signed entropy rate and the
nonnegative production. The time and space integrations use the finite
integral of the signed source established for `eq:BE`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Capped

namespace Solution

variable {ε n U t : ℝ} {f : Vel → Vel → ℝ} {F : Gas}

/-- Strict positivity of both products and monotonicity of the logarithm
give the sign of the capped production integrand. -/
theorem production_nonneg (h : Solution ε n f F) (ht : 0 ≤ t)
    (z : Vel × Vel × CollisionSpace) : 0 ≤ production n F t z :=
  mul_nonneg (h.factor_bounds ht _).1.le (Moments.production_nonneg (h.positive t ht z.1) z.2)

/-- Continuity of the production density on the full collision slab. -/
theorem production_continuous (h : Solution ε n f F) (U : ℝ) :
    ContinuousOn (Function.uncurry (production n F)) (Icc 0 U ×ˢ univ) := by
  let S := Icc 0 U ×ˢ (univ : Set (Vel × Vel × CollisionSpace))
  let a (z : ℝ × Vel × Vel × CollisionSpace) := QplusTerm (F z.1 z.2.1)
    (F z.1 z.2.1) z.2.2.1 z.2.2.2
  let b (z : ℝ × Vel × Vel × CollisionSpace) :=
    F z.1 z.2.1 z.2.2.1 * F z.1 z.2.1 z.2.2.2.1
  have hc (v : ℝ × Vel × Vel × CollisionSpace → Vel) (hv : Continuous v) :
      ContinuousOn (fun z => F z.1 z.2.1 (v z)) S := by
    exact ContinuousOn.comp (f := fun z : ℝ × Vel × Vel × CollisionSpace =>
      (z.1,z.2.1,v z)) (g := fun p : ℝ × Phase => F p.1 p.2.1 p.2.2) h.joint
      (by fun_prop) (fun _ hp => ⟨hp.1.1,trivial⟩)
  have ha : ContinuousOn a S :=
    (hc (fun z => postV z.2.2.1 z.2.2.2.1 z.2.2.2.2.val)
      (by unfold postV; fun_prop)).mul
      (hc (fun z => postW z.2.2.1 z.2.2.2.1 z.2.2.2.2.val)
        (by unfold postW; fun_prop))
  have hb : ContinuousOn b S :=
    (hc (fun z => z.2.2.1) (by fun_prop)).mul (hc (fun z => z.2.2.2.1) (by fun_prop))
  have hab (z : ℝ × Vel × Vel × CollisionSpace) (hz : z ∈ S) : 0 < a z ∧ 0 < b z := by
    have hp := h.positive z.1 hz.1.1 z.2.1
    exact ⟨mul_pos (hp _) (hp _),mul_pos (hp _) (hp _)⟩
  have hl := (ha.div hb (fun z hz => (hab z hz).2.ne')).log
    fun z hz => (div_pos (hab z hz).1 (hab z hz).2).ne'
  have hk := (h.factor_joint U).comp (s := S) (f := fun z => (z.1,z.2.1,z.2.2.1))
    (by fun_prop) (fun _ hz => ⟨hz.1,trivial⟩)
  exact hk.mul (((ha.sub hb).mul hl).div_const 4)

/-- At every position and time, the integrated production equals minus
the tested signed collision term with the same local cap. -/
theorem local_production (h : Solution ε n f F) (ht : 0 ≤ t) (x : Vel) :
    Integrable (fun p => production n F t (x,p)) (volume.prod collisionMeasure) ∧
    (∫ p, production n F t (x,p) ∂volume.prod collisionMeasure) =
      -(∫ v, entropyRate n F t (x,v)) := by
  obtain ⟨_,hs⟩ := h.slab ht
  obtain ⟨_,hK,hk⟩ := h.log_bound ht
  obtain ⟨hi,he⟩ := Moments.local_identity (hs.slice t ⟨ht,le_rfl⟩ x).second_moment
    (h.positive t ht x) hK (hk t ⟨ht,le_rfl⟩ x)
  refine ⟨hi.const_mul (factor n (rho F t x)),?_⟩
  simp only [production,entropyRate,Moments.phaseRate,integral_const_mul]
  rw [he,mul_neg]

/-- The cap stays inside the position integral in the global production
identity. Production is finite as an integral over all four variables. -/
theorem production_formula (h : Solution ε n f F) (hf : Spatial f) (ht : 0 ≤ t) :
    Integrable (production n F t) (volume.prod (volume.prod collisionMeasure)) ∧
    dissipation n F t = -(∫ z, entropyRate n F t z ∂volume.prod volume) := by
  have hi := h.rate_integrable hf ht
  have hc : Continuous (production n F t) :=
    (h.production_continuous t).comp_continuous (f := fun z => (t,z)) (by fun_prop)
      (fun _ => ⟨⟨ht,le_rfl⟩,trivial⟩)
  have hp := (Moments.integrate_bounds hc.aestronglyMeasurable (h.production_nonneg ht)
    hi.integral_prod_left.neg (ae_of_all _ fun x =>
      ⟨(h.local_production ht x).1,(h.local_production ht x).2.le⟩)).1
  refine ⟨hp,?_⟩
  rw [dissipation,integral_prod _ hp,integral_prod _ hi,← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun x => (h.local_production ht x).2)

/-- Finite total production at each nonnegative time. -/
theorem production_integrable (h : Solution ε n f F) (hf : Spatial f) (ht : 0 ≤ t) :
    Integrable (production n F t) (volume.prod (volume.prod collisionMeasure)) :=
  (h.production_formula hf ht).1

/-- The time integral of the dissipation exists absolutely. -/
theorem dissipation_integrable (h : Solution ε n f F) (hf : Spatial f) (hU : 0 ≤ U) :
    IntegrableOn (dissipation n F) (Icc 0 U) := by
  refine (h.rate_spacetime hf hU).integral_prod_left.neg.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (h.production_formula hf hs.1).2.symm

/-- Absolute integrability over time, position, both velocities and angle. -/
theorem production_spacetime (h : Solution ε n f F) (hf : Spatial f) (hU : 0 ≤ U) :
    Integrable (Function.uncurry (production n F))
      ((volume.restrict (Icc 0 U)).prod (volume.prod (volume.prod collisionMeasure))) := by
  have hm : AEStronglyMeasurable (Function.uncurry (production n F))
      ((volume.restrict (Icc 0 U)).prod (volume.prod (volume.prod collisionMeasure))) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (h.production_continuous U).aestronglyMeasurable
      (measurableSet_Icc.prod MeasurableSet.univ)
  refine (integrable_prod_iff hm).mpr ⟨?_,(h.dissipation_integrable hf hU).congr ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact h.production_integrable hf ht.1
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [Function.uncurry,Real.norm_eq_abs,abs_of_nonneg (h.production_nonneg ht.1 _),
      dissipation]

end Solution
end BoltzmannBlowup.Fluid.Capped
