module

public import BoltzmannBlowup.Fluid.Renormalized.FatouPair
public import BoltzmannBlowup.Fluid.Renormalized.FatouSlice

/-!
# Lower semicontinuity on the collision variables

Remark 4, `sec:conclude`. Exchange of incoming and outgoing pairs
allows the time-slice convergence to be tested on both. Combining it
with convergence of the capped frequency gives `Approximation.pairs`,
which retains the finite-production condition in the limit.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Fluid.Global

open Renormalized

open Energy

variable {ε U t : ℝ} {f : Vel → Vel → ℝ} {a : ℕ → ℝ} {F : ℕ → Gas} {G : Gas}

/-- Position, velocity, partner velocity and angle. -/
abbrev CollisionPoint := Vel × Vel × CollisionSpace

/-- The full collision measure with position included. -/
abbrev collisionSpaceVolume : Measure CollisionPoint := volume.prod collisionVolume

/-- Time and space integration of collision production. -/
abbrev collisionSlab (U : ℝ) := (volume.restrict (Icc 0 U)).prod collisionSpaceVolume

/-- Production at one point of the limit solution. -/
def limitRate (G : Gas) (z : ℝ × CollisionPoint) :=
  Moments.production (G z.1 z.2.1) z.2.2

/-- Production at one point of an approximating solution. -/
def cappedRate (a : ℕ → ℝ) (F : ℕ → Gas) (i : ℕ) :=
  Function.uncurry (Capped.production (a i) (F i))

/-- The incoming or outgoing collision product at a given position. -/
def pairValue (p : Vel × CollisionSpace → Vel × Vel) (f : Vel → Vel → ℝ)
    (z : CollisionPoint) := Moments.product (f z.1) (p z.2)

/-- Almost everywhere convergence of the product of velocity slices. -/
theorem Limit.tensor (hl : Limit f F G) (ht : 0 ≤ t) :
    ∀ᵐ z ∂volume.prod (volume.prod volume),
      Tendsto (fun i => Moments.product (F i t z.1) z.2)
        atTop (𝓝 (Moments.product (G t z.1) z.2)) := by
  have h₁ : ∀ᵐ z : Vel × Vel × Vel ∂volume.prod (volume.prod volume),
      Tendsto (fun i => F i t z.1 z.2.1) atTop (𝓝 (G t z.1 z.2.1)) :=
    (measurePreserving_prodAssoc volume volume volume).symm.quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst.ae (hl.slice t ht))
  have hs := (MeasurePreserving.id (volume : Measure Vel)).prod
    (Measure.measurePreserving_swap (μ := volume) (ν := volume) (α := Vel) (β := Vel))
  filter_upwards [h₁,hs.quasiMeasurePreserving.ae h₁] with z hz hw
  exact hz.mul hw

/-- Almost everywhere convergence for either collision pairing. -/
theorem Limit.pairValue (hl : Limit f F G) (ht : 0 ≤ t)
    {p : Vel × CollisionSpace → Vel × Vel}
    (hp : MeasurePreserving p collisionVolume (volume.prod volume)) :
    ∀ᵐ z ∂collisionSpaceVolume, Tendsto (fun i => Global.pairValue p (F i t) z)
      atTop (𝓝 (Global.pairValue p (G t) z)) :=
  ((MeasurePreserving.id volume).prod hp).quasiMeasurePreserving.ae (hl.tensor ht)

/-- Positivity of the approximating pair at all points, including angles
with vanishing relative velocity. -/
theorem Approximation.pair_pos (ha : Approximation ε f a F) (ht : 0 ≤ t)
    (p : Vel × CollisionSpace → Vel × Vel) (z : CollisionPoint) (i : ℕ) :
    0 < pairValue p (F i t) z :=
  Moments.product_pos ((ha.solution i).positive t ht z.1) _

/-- Convergence of the density cap to one wherever density converges. -/
theorem Approximation.cap_limit (ha : Approximation ε f a F) (hc : CollisionLimit F G)
    (hU : 0 ≤ U) : ∀ᵐ t ∂volume.restrict (Icc 0 U), ∀ᵐ x,
      Tendsto (fun i => Capped.factor (a i) (rho (F i) t x)) atTop (𝓝 1) := by
  filter_upwards [hc.density U hU] with t ht
  filter_upwards [ht] with x hx
  have hh := (hx.div_atTop ha.threshold).const_add 1
  rw [add_zero] at hh
  simpa only [inv_one,Capped.factor] using hh.inv₀ one_ne_zero

/-- Pointwise lower semicontinuity together with the finite-pair test,
before using Fubini to compare spacetime integrals. -/
theorem Approximation.pairs (ha : Approximation ε f a F) (hl : Limit f F G)
    (hc : CollisionLimit F G) (hU : 0 ≤ U) :
    ∀ᵐ t ∂volume.restrict (Icc 0 U), ∀ᵐ z ∂collisionSpaceVolume,
      ENNReal.ofReal (limitRate G (t,z)) ≤ lowerValue (cappedRate a F) (t,z) ∧
      (lowerValue (cappedRate a F) (t,z) < ∞ → FinitePair (G t z.1) z.2) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,ha.cap_limit hc hU] with t ht hk
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hk,hl.pairValue ht.1 after_preserving,
    hl.pairValue ht.1 before_preserving] with z hz hp hq
  exact ⟨cost_lower hp hq hz,cost_pair hp hq hz
    (ha.pair_pos ht.1 afterPair z) (ha.pair_pos ht.1 beforePair z)⟩

/-- Joint measurability in time, space, velocity and angle of the
production formula, including its real extension to vacuum. -/
theorem Limit.rate_meas (hl : Limit f F G) : Measurable (limitRate G) := by
  have hp (p : Vel × CollisionSpace → Vel × Vel) (h : Measurable p) :
      Measurable (fun z : ℝ × CollisionPoint => Global.pairValue p (G z.1) z.2) := by
    have he : Measurable (fun z : ℝ × CollisionPoint => p z.2.2) :=
      h.comp measurable_snd.snd
    exact (hl.measurable.comp (measurable_fst.prodMk
      (measurable_snd.fst.prodMk he.fst))).mul
      (hl.measurable.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk he.snd)))
  have h₁ := hp _ after_preserving.measurable
  have h₂ := hp _ before_preserving.measurable
  exact ((h₁.sub h₂).mul (h₁.div h₂).log).div_const _

/-- Nonnegativity of the production formula in the limit. -/
theorem Limit.rate_nonneg (hl : Limit f F G) (U : ℝ) :
    0 ≤ᵐ[collisionSlab U] limitRate G := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Icc)] with z hz
  have hp := hl.nonnegative z.1 hz.1 z.2.1
  exact signed_log_nonneg (mul_nonneg (hp _) (hp _)) (mul_nonneg (hp _) (hp _))

end BoltzmannBlowup.Fluid.Global
