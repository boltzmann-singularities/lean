module

public import BoltzmannBlowup.Fluid.LerayMicro.Dissipative

/-!
# Cancellation and integration on a single physical fibre

At almost every space-time point, the two large terms in the
GSR source of Remark 4 (`sec:conclude`) vanish after integration
on collision space. The remaining estimate has an arbitrary small
coefficient in front of production.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro.Source

open Averaging LerayAveraging LerayEntropy LerayEntropy.Dynamic Energy

variable {W : Vel → ℝ} {ε K a : ℝ} {F : Gas} {z : ST}

/-- Cancellation of the term of order ε⁻¹ by conservation of the test moment. -/
theorem equilibrium_zero (hw : Spectral.CollisionMode W)
    (h : Leading.Fiber ε F z.1 z.2) :
    Integrable (equilibrium W ε F z) collisionVolume ∧
    (∫ p, equilibrium W ε F z p ∂collisionVolume) = 0 := by
  refine ⟨(h.collision.integrable_mul hw.base_memLp).const_mul _,?_⟩
  rw [show equilibrium W ε F z = fun p =>
      (2/ε) * (rate ε F z.1 z.2 p * (W p.1 * sqrtM p.1 * sqrtM p.2.1)) from rfl,
    integral_const_mul,Spectral.rate_base hw h.meas h.collision,mul_zero]

/-- Cancellation of the remaining projected linear term. -/
theorem projected_zero (hw : Spectral.CollisionMode W)
    (h : Leading.Fiber ε F z.1 z.2) :
    Integrable (projected W ε F z) collisionVolume ∧
    (∫ p, projected W ε F z p ∂collisionVolume) = 0 := by
  let H := fluct ε F z.1 z.2
  refine ⟨(h.collision.integrable_mul (hw.P_memLp H)).const_mul _,?_⟩
  rw [show projected W ε F z = fun p => 2 * (rate ε F z.1 z.2 p *
      (W p.1 * (Spectral.P H p.1 * sqrtM p.2.1 + sqrtM p.1 * Spectral.P H p.2.1))) from rfl,
    integral_const_mul,Spectral.rate_P hw h.meas h.collision,mul_zero]

/-- Integrating out the partner and angular variables recovers the
collision operator appearing in the weak equation. -/
theorem pair_integral (h : Leading.Fiber ε F z.1 z.2)
    (hi : Integrable (pair W ε F z) collisionVolume) :
    (∫ p, pair W ε F z p ∂collisionVolume) = Dynamic.defect ε F W z := by
  rw [integral_prod _ hi,Dynamic.defect,← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [h.gain] with v hv
  simp only [pair,Renormalized.source,Renormalized.collision_signed h.finite hv,
    integral_div,integral_mul_const,integral_const_mul]

/-- The exact post-cancellation identity, retaining integrability of
the original pair integrand. -/
theorem pair_eq (hw : W = energy ∨ ∃ j, W = coord j)
    (h : Leading.Fiber ε F z.1 z.2)
    (he : SquareBound collisionVolume (error W ε F z) K) :
    Integrable (pair W ε F z) collisionVolume ∧ Dynamic.defect ε F W z =
      (∫ p, dissipative W ε F z p ∂collisionVolume) +
      2 * ∫ p, rate ε F z.1 z.2 p * error W ε F z p ∂collisionVolume := by
  have hd := (dissipative_bound h hw).1
  obtain ⟨hi,hi'⟩ := equilibrium_zero (mode hw) h
  obtain ⟨hj,hj'⟩ := projected_zero (mode hw) h
  have hk := (h.collision.integrable_mul he.memLp).const_mul 2
  have hl := ((hd.add hi).add hj).add hk
  have hp : Integrable (pair W ε F z) collisionVolume := hl.congr
    ((expand h W).mono fun _ he => he.symm)
  refine ⟨hp,?_⟩
  rw [← pair_integral h hp,integral_congr_ae (expand h W)]
  change (∫ p, (((dissipative W ε F z + equilibrium W ε F z) + projected W ε F z) p) +
    2 * (rate ε F z.1 z.2 * error W ε F z) p ∂collisionVolume) = _
  rw [integral_add ((hd.add hi).add hj) hk,integral_add' (hd.add hi) hj,integral_add' hd hi,
    hi',hj',add_zero,add_zero,integral_const_mul]
  rfl

/-- The integrated defect at one space-time point. The arbitrary
parameter can be chosen independently of that point and of ε. -/
theorem fibre_bound (hw : W = energy ∨ ∃ j, W = coord j)
    (h : Leading.Fiber ε F z.1 z.2)
    (hd : ∀ s ≥ 0, observable s ^ 2 ≤ K * min 1 ((Real.sqrt s - 1)^2))
    (hi : Integrable (fun v => remainder W ε F z v ^ 2)) (ha : 0 < a) :
    Integrable (pair W ε F z) collisionVolume ∧
    |Dynamic.defect ε F W z| ≤ (coefficient ε + a) * production ε F z +
      a⁻¹ * budget K W ε F z := by
  have he := error_bound (mode hw).growth h hd hi
  obtain ⟨hp,hp'⟩ := pair_eq hw h he
  refine ⟨hp,?_⟩
  rw [hp',add_mul,add_assoc]
  exact (abs_add_le _ _).trans
    (add_le_add (dissipative_bound h hw).2 (error_integral ha h he))

end BoltzmannBlowup.Fluid.LerayMicro.Source
