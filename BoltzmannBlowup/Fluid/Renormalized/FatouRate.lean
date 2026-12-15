module

public import BoltzmannBlowup.Fluid.Renormalized.FatouProducts

/-!
# Fatou estimate on the full spacetime production

Remark 4, `sec:conclude`. Integrating in time and collision space
simultaneously yields a finite production integral. In
`Approximation.lower_production` the lower limit is finite almost
everywhere, so the single-zero collision pairs form a null set.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Fluid.Global

open Renormalized

variable {ε U : ℝ} {f : Vel → Vel → ℝ} {a : ℕ → ℝ} {F : ℕ → Gas} {G : Gas}

private theorem ae_prod_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {h k : X × Y → ℝ≥0∞}
    (hh : Measurable h) (hk : AEMeasurable k (μ.prod ν))
    (he : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, h (x,y) ≤ k (x,y)) : h ≤ᵐ[μ.prod ν] k := by
  suffices h ≤ᵐ[μ.prod ν] hk.mk k from this.trans hk.ae_eq_mk.symm.le
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hh hk.measurable_mk)).mpr ?_
  filter_upwards [he,Measure.ae_ae_of_ae_prod hk.ae_eq_mk] with x hx hx'
  filter_upwards [hx,hx'] with y hy hy'
  exact hy.trans_eq hy'

/-- Integrability for each approximation in all the collision variables. -/
theorem Approximation.capped_integrable (ha : Approximation ε f a F) (hU : 0 ≤ U)
    (i : ℕ) : Integrable (cappedRate a F i) (collisionSlab U) :=
  (ha.solution i).production_spacetime (ha.spatial i) hU

/-- The cap leaves production pointwise nonnegative. -/
theorem Approximation.capped_nonneg (ha : Approximation ε f a F) (U : ℝ) (i : ℕ) :
    0 ≤ᵐ[collisionSlab U] cappedRate a F i := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Icc)] with z hz
  exact (ha.solution i).production_nonneg hz.1 _

/-- Reorder the integrals in a capped dissipation term. -/
theorem Approximation.capped_dissipation (ha : Approximation ε f a F) (hU : 0 ≤ U)
    (i : ℕ) :
    (∫ z, cappedRate a F i z ∂collisionSlab U) =
    ∫ t in Icc 0 U, Capped.dissipation (a i) (F i) t :=
  integral_prod _ (ha.capped_integrable hU i)

/-- A common upper bound for the spacetime production integrals. -/
theorem Approximation.capped_bound (ha : Approximation ε f a F) (hU : 0 ≤ U)
    (i : ℕ) : (∫ z, cappedRate a F i z ∂collisionSlab U) ≤ ε^2 * entropy f :=
  (ha.capped_dissipation hU i).trans_le (ha.production_bound i hU)

/-- Lower semicontinuity of integrated production and absence of infinite
production on a set of positive spacetime collision measure. -/
theorem Approximation.lower_production (ha : Approximation ε f a F) (hl : Limit f F G)
    (hc : CollisionLimit F G) (hU : 0 ≤ U) :
    Integrable (limitRate G) (collisionSlab U) ∧
    Lower (∫ t in Icc 0 U, Moments.dissipation (G t))
      (fun i => ∫ t in Icc 0 U, Capped.dissipation (a i) (F i) t) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 U), ∀ᵐ z ∂collisionSpaceVolume, FinitePair (G t z.1) z.2 := by
  have hp := ha.pairs hl hc hU
  have hm : AEMeasurable (lowerValue (cappedRate a F)) (collisionSlab U) :=
    AEMeasurable.liminf fun i =>
      (ha.capped_integrable hU i).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hs : ∀ᵐ z ∂collisionSlab U, ENNReal.ofReal (limitRate G z) ≤
      lowerValue (cappedRate a F) z :=
    ae_prod_le hl.rate_meas.ennreal_ofReal hm (hp.mono fun _ ht => ht.mono fun _ hz => hz.1)
  obtain ⟨hi,he,hf⟩ := fatou (ha.capped_integrable hU) (ha.capped_nonneg U)
    (ha.capped_bound hU) hl.rate_meas (hl.rate_nonneg U) hs
  refine ⟨hi,?_,?_⟩
  · have hr : (∫ z, limitRate G z ∂collisionSlab U) =
        ∫ t in Icc 0 U, Moments.dissipation (G t) := integral_prod _ hi
    simp_rw [hr, ha.capped_dissipation hU] at he
    exact he
  · filter_upwards [hp, Measure.ae_ae_of_ae_prod hf] with t ht ht'
    filter_upwards [ht,ht'] with z hz hz'
    exact hz.2 hz'

end BoltzmannBlowup.Fluid.Global
