module

public import BoltzmannBlowup.Fluid.Global.Approximation
public import BoltzmannBlowup.Fluid.CappedEntropy.Main
public import BoltzmannBlowup.Fluid.Renormalized.Moment
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Almost everywhere convergence in space-time

In the proof of Remark 4 (`sec:conclude`), time slices and collision
data have different exceptional sets. Measurable extensions in time
allow the use of Fubini for both as well as a direct proof of
convergence of the capped source.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Global.Passage

variable {ε U : ℝ} {f : Vel → Vel → ℝ} {a : ℕ → ℝ} {F : ℕ → Gas} {G : Gas}
  {Γ γ : ℝ → ℝ}

/-- The unrestricted phase space is covered by countably many spatial
balls times the whole velocity space. Thus the mass is finite almost
everywhere in position, and collision exchange yields the gain integral. -/
theorem collision_of_entropy {H : ℝ} (h : Renormalized.FiniteEntropy f H) :
    ∀ᵐ x, Integrable (f x) ∧
      ∀ᵐ v, Integrable (QplusTerm (f x) (f x) v) collisionMeasure := by
  have hi (N : ℕ) : ∀ᵐ x, x ∈ Metric.closedBall (0:Vel) N → Integrable (f x) :=
    (ae_restrict_iff' measurableSet_closedBall).mp (h.mass_int N).prod_right_ae
  filter_upwards [ae_all_iff.mpr hi] with x hx
  obtain ⟨N,hN⟩ := exists_nat_ge ‖x‖
  have hm := hx N (by simpa only [Metric.mem_closedBall,dist_zero_right] using hN)
  have hq : Integrable (fun p => QplusTerm (f x) (f x) p.1 p.2)
      (volume.prod collisionMeasure) :=
    Energy.after_preserving.integrable_comp_of_integrable (hm.mul_prod hm)
  exact ⟨hm,hq.prod_right_ae⟩

/-- The approximants can be evaluated as measurable gases on any slab. -/
theorem extended (ha : Approximation ε f a F) (hU : 0 ≤ U) (i : ℕ) :
    Moments.Joint (Moments.extend U (F i)) :=
  Moments.joint_extend hU ((ha.solution i).joint.mono (fun _ ht => ht.1))

/-- Times in the product measure belong to the given interval. -/
theorem slab_time (U : ℝ) : ∀ᵐ z ∂Renormalized.slab 0 U, z.1 ∈ Icc 0 U :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)

/-- Convergence at every fixed time implies convergence almost everywhere
with respect to the space-time measure. -/
theorem gas_ae (ha : Approximation ε f a F) (hl : Limit f F G) (hU : 0 ≤ U) :
    ∀ᵐ p ∂Renormalized.slab 0 U,
      Tendsto (fun i => F i p.1 p.2.1 p.2.2) atTop (𝓝 (G p.1 p.2.1 p.2.2)) := by
  let X := fun i (p : ℝ × Phase) => Moments.extend U (F i) p.1 p.2.1 p.2.2
  have hm (i) : Measurable (X i) := extended ha hU i
  have hx : ∀ᵐ p ∂Renormalized.slab 0 U,
      Tendsto (fun i => X i p) atTop (𝓝 (G p.1 p.2.1 p.2.2)) := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_tendsto_fun hm hl.measurable)).mpr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa only [X,Moments.extend_eq _ ht] using hl.slice t ht.1
  filter_upwards [hx,slab_time U] with p hp ht
  simpa only [X,Moments.extend_eq _ ht] using hp

private theorem rho_meas {G : Gas} (h : Moments.Joint G) :
    Measurable (fun p : ℝ × Phase => rho G p.1 p.2.1) := by
  have hm : Measurable (fun z : (ℝ × Phase) × Vel => G z.1.1 z.1.2.1 z.2) :=
    h.eval measurable_fst.fst measurable_fst.snd.fst measurable_snd
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- The reciprocal density cap tends to one almost everywhere. -/
theorem cap_ae (ha : Approximation ε f a F) (hl : Limit f F G) (hc : CollisionLimit F G)
    (hU : 0 ≤ U) :
    ∀ᵐ p ∂Renormalized.slab 0 U,
      Tendsto (fun i => Capped.factor (a i) (rho (F i) p.1 p.2.1)) atTop (𝓝 1) := by
  let X := fun i (p : ℝ × Phase) => rho (Moments.extend U (F i)) p.1 p.2.1
  have hm (i) : Measurable (X i) := rho_meas (extended ha hU i)
  have hx : ∀ᵐ p ∂Renormalized.slab 0 U,
      Tendsto (fun i => X i p) atTop (𝓝 (rho G p.1 p.2.1)) := by
    refine (Measure.ae_prod_iff_ae_ae
      (measurableSet_tendsto_fun hm (rho_meas (G := G) hl.measurable))).mpr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,hc.density U hU] with t ht hr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr] with z hz
    simpa only [X,rho,Moments.extend_eq _ ht] using hz
  filter_upwards [hx,slab_time U] with p hp ht
  have hr : Tendsto (fun i => rho (F i) p.1 p.2.1) atTop (𝓝 (rho G p.1 p.2.1)) := by
    simpa only [X,rho,Moments.extend_eq _ ht] using hp
  simpa only [Capped.factor,add_zero,inv_one] using
    ((hr.div_atTop ha.threshold).const_add 1).inv₀ (by norm_num)

/-- Almost everywhere convergence of the complete signed collision integral. -/
theorem collision_ae (ha : Approximation ε f a F) (hl : Limit f F G) (hc : CollisionLimit F G)
    (hU : 0 ≤ U) :
    ∀ᵐ p ∂Renormalized.slab 0 U,
      Tendsto (fun i => Q (F i p.1 p.2.1) (F i p.1 p.2.1) p.2.2)
        atTop (𝓝 (Q (G p.1 p.2.1) (G p.1 p.2.1) p.2.2)) := by
  let X := fun i (p : ℝ × Phase) => Moments.collision
    (Moments.extend U (F i) p.1) (Moments.extend U (F i) p.1) p.2.1 p.2.2
  let Y := fun p : ℝ × Phase => Moments.collision (G p.1) (G p.1) p.2.1 p.2.2
  have hm (i) : Measurable (X i) := (extended ha hU i).collide (extended ha hU i)
  have hg : Moments.Joint G := hl.measurable
  have hy : Measurable Y := hg.collide hg
  have hx : ∀ᵐ p ∂Renormalized.slab 0 U,
      Tendsto (fun i => X i p) atTop (𝓝 (Y p)) := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_tendsto_fun hm hy)).mpr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,hc.collision U hU] with t ht hr
    have he : Measurable (fun p : Phase => (t,p)) := by fun_prop
    refine (Measure.ae_prod_iff_ae_ae
      (measurableSet_tendsto_fun (fun i => (hm i).comp he) (hy.comp he))).mpr ?_
    simpa only [Function.comp_apply,X,Y,Moments.collision,Moments.extend_eq _ ht] using hr
  filter_upwards [hx,slab_time U] with p hp ht
  simpa only [X,Y,Moments.collision,Moments.extend_eq _ ht] using hp

/-- Continuous normalisations on the positive ray preserve pointwise convergence. -/
theorem ratio_tendsto (ha : Approximation ε f a F) (hl : Limit f F G)
    {t : ℝ} (ht : 0 ≤ t) {z : Phase}
    (h : Tendsto (fun i => F i t z.1 z.2) atTop (𝓝 (G t z.1 z.2)))
    (hγ : ContinuousOn γ (Ici 0)) :
    Tendsto (fun i => γ (F i t z.1 z.2 / M z.2)) atTop (𝓝 (γ (G t z.1 z.2 / M z.2))) :=
  (hγ _ (div_nonneg (hl.nonnegative t ht _ _) (M_pos _).le)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨h.div_const _,Eventually.of_forall fun i =>
      (div_pos ((ha.solution i).positive _ ht _ _) (M_pos _)).le⟩)

/-- Convergence of the capped, normalised signed source almost everywhere. -/
theorem source_ae (ha : Approximation ε f a F) (hl : Limit f F G) (hc : CollisionLimit F G)
    (hU : 0 ≤ U) (hn : Renormalized.Normalizer Γ γ) :
    ∀ᵐ p ∂Renormalized.slab 0 U,
      Tendsto (fun i => Capped.normalizedSource (a i) γ (F i) p.1 p.2) atTop
        (𝓝 (Renormalized.source γ G p.1 p.2)) := by
  filter_upwards [slab_time U,gas_ae ha hl hU,cap_ae ha hl hc hU,collision_ae ha hl hc hU]
    with p ht hg hk hq
  have hr := ratio_tendsto ha hl ht.1 (z := p.2) hg hn.continuous
  simpa only [one_mul,Capped.normalizedSource,Renormalized.source] using hk.mul (hr.mul hq)

end BoltzmannBlowup.Fluid.Global.Passage
