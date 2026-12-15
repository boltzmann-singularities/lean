module

public import BoltzmannBlowup.Fluid.LerayEntropy.PairSource
public import BoltzmannBlowup.Fluid.Renormalized.Source

/-!
# Integration of the one-collision error

In the stress identity of Remark 4, `sec:conclude`, absolute values
may be taken before integrating in the partner and direction. Fubini
then turns the quadratic error into entropy and production densities.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy.Leading

open Energy Expansion Averaging

variable {ε t : ℝ} {F : Gas} {x : Vel} {h : Vel → ℝ} {r : Pair → ℝ}

/-- Velocity and collision integrals appearing in the leading equation. -/
def budget (ε : ℝ) (h : Vel → ℝ) (r : Pair → ℝ) :=
  ε * ((4*ε+6) * (∫ p, r p ^ 2 ∂collisionVolume) + 6 * ∫ v, h v ^ 2)

/-- Exact integral of the source majorant. -/
theorem cost_integral (hh : MemLp h 2 volume) (hr : MemLp r 2 collisionVolume) (ε : ℝ) :
    Integrable (errorCost ε h r) collisionVolume ∧
      (∫ p, errorCost ε h r p ∂collisionVolume) = budget ε h r := by
  have ha : Integrable (fun p : Pair => M p.1 * h p.2.1 ^ 2) collisionVolume :=
    integrable_M.mul_prod (hh.integrable_sq.comp_fst scattering)
  have hb : Integrable (fun p : Pair => h p.1 ^ 2 * M p.2.1) collisionVolume :=
    hh.integrable_sq.mul_prod (integrable_M.comp_fst scattering)
  have hc := hr.integrable_sq.const_mul (4*ε+6)
  refine ⟨((hc.add (ha.const_mul 2)).add (hb.const_mul 4)).const_mul _,?_⟩
  have hd : Integrable (fun p : Pair => (4*ε+6) * r p ^ 2 + 2 * (M p.1 * h p.2.1 ^ 2))
      collisionVolume := hc.add (ha.const_mul 2)
  unfold errorCost budget
  rw [integral_const_mul,integral_add hd (hb.const_mul 4),
    integral_add hc (ha.const_mul 2),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_prod _ ha,integral_prod _ hb]
  simp_rw [integral_const_mul,Renormalized.partner_mass hh.integrable_sq,
    Renormalized.partner_mass integrable_M,Fluid.mass,integral_M,mul_one]
  rw [integral_mul_const,integral_M]
  ring

/-- The properties available at almost every space-time point. -/
structure Fiber (ε : ℝ) (F : Gas) (t : ℝ) (x : Vel) : Prop where
  /-- Positive scaling parameter. -/
  pos : 0 < ε
  /-- Measurable velocity density. -/
  meas : Measurable (F t x)
  /-- Nonnegativity in velocity. -/
  nonneg : ∀ᵐ v, 0 ≤ F t x v
  /-- Integrability of the density. -/
  finite : Integrable (F t x)
  /-- Finiteness of the collision gain. -/
  gain : ∀ᵐ v, Integrable (QplusTerm (F t x) (F t x) v) collisionMeasure
  /-- Finite entropy energy at this point. -/
  phase : MemLp (fluct ε F t x) 2 volume
  /-- Finite collision production at this point. -/
  collision : MemLp (rate ε F t x) 2 collisionVolume

/-- The product of Maxwellian square roots lies in collision L². -/
theorem background_mem :
    MemLp (fun p : Pair => sqrtM p.1 * sqrtM p.2.1) 2 collisionVolume :=
  by
    change MemLp ((fun z : Vel × Vel => sqrtM z.1 * sqrtM z.2) ∘ beforePair) 2 collisionVolume
    exact (Spectral.tensor_memLp memLp_sqrtM memLp_sqrtM).comp_measurePreserving before_preserving

/-- The linear term is absolutely integrable in collision space. -/
theorem linear_int (hr : MemLp r 2 collisionVolume) :
    Integrable (pairLinear r) collisionVolume :=
  (hr.const_mul 2).integrable_mul background_mem

namespace Fiber

/-- Measurability of the outgoing density product. -/
theorem post_meas (h : Fiber ε F t x) :
    Measurable (fun p : Pair => QplusTerm (F t x) (F t x) p.1 p.2) :=
  (h.meas.comp after_preserving.measurable.fst).mul
    (h.meas.comp after_preserving.measurable.snd)

/-- Measurability of the linearizing source. -/
theorem pair_meas (h : Fiber ε F t x) :
    Measurable (pairSource ε F t x) := by
  have hf : Measurable (fun p : Pair => F t x p.1) := h.meas.comp measurable_fst
  have hg : Measurable (fun p : Pair => F t x p.2.1) := h.meas.comp measurable_snd.fst
  have hm : Measurable (fun p : Pair => M p.1) := continuous_M.measurable.comp measurable_fst
  exact (measurable_const.div ((measurable_const.add (hf.div hm)).pow_const 2)).mul
    ((h.post_meas.sub (hf.mul hg)).div_const _)

/-- The pointwise expansion holds almost everywhere in the collision variables. -/
theorem error_ae (h : Fiber ε F t x) :
    ∀ᵐ p ∂collisionVolume, |pairSource ε F t x p - pairLinear (rate ε F t x) p| ≤
      errorCost ε (fluct ε F t x) (rate ε F t x) p := by
  have hn : ∀ᵐ z ∂(volume : Measure Vel).prod (volume : Measure Vel),
      0 ≤ F t x z.1 ∧ 0 ≤ F t x z.2 :=
    (Measure.quasiMeasurePreserving_fst.ae h.nonneg).and
      (Measure.quasiMeasurePreserving_snd.ae h.nonneg)
  filter_upwards [before_preserving.quasiMeasurePreserving.ae hn,
    after_preserving.quasiMeasurePreserving.ae hn] with p hp hq
  exact pair_error (F := F) (t := t) (x := x) (p := p) h.pos hp.1 hp.2 (mul_nonneg hq.1 hq.2)

/-- The unintegrated normalized source is absolutely integrable. -/
theorem pair_int (h : Fiber ε F t x) :
    Integrable (pairSource ε F t x) collisionVolume := by
  have hi := (cost_integral h.phase h.collision ε).1
  have hj := linear_int h.collision
  have he : Integrable ((pairSource ε F t x) - pairLinear (rate ε F t x)) collisionVolume := by
    refine hi.mono' (h.pair_meas.aestronglyMeasurable.sub hj.aestronglyMeasurable) ?_
    exact h.error_ae.mono fun p hp => by rw [Real.norm_eq_abs]; exact hp
  simpa only [sub_add_cancel] using he.add hj

/-- Integrate first over the partner velocity and direction. -/
theorem pair_source (h : Fiber ε F t x) :
    ∀ᵐ v, (∫ p, pairSource ε F t x (v,p) ∂collisionMeasure) =
      (ε^2)⁻¹ * Renormalized.source gamma F t (x,v) := by
  filter_upwards [h.gain] with v hv
  simp only [pairSource, Renormalized.source,integral_const_mul,integral_div]
  rw [Renormalized.collision_signed h.finite hv]
  ring

end Fiber

end BoltzmannBlowup.Fluid.LerayEntropy.Leading
