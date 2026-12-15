module

public import BoltzmannBlowup.Fluid.LerayEntropy.Modes
public import BoltzmannBlowup.Fluid.Energy.Absorption
public import BoltzmannBlowup.Fluid.Moments.Exchange

/-!
# Pairing the linearised operator with the collision difference

We use reversibility to identify the bilinear form of the collision
operator. This establishes the normalization of the Dirichlet form in
the Leray bound in Remark 4, `sec:conclude`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Energy Expansion BoltzmannBlowup.Fluid.Regular

/-- The collision difference does not depend on null sets in the velocity representative. -/
theorem jump_ae {t u : Vel → ℝ} (h : t =ᵐ[volume] u) :
    Spectral.jump t =ᵐ[collisionVolume] Spectral.jump u := by
  have ha : Spectral.sum t =ᵐ[volume.prod volume] Spectral.sum u := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
      Measure.quasiMeasurePreserving_snd.ae h] with z h₁ h₂
    simp only [Spectral.sum,h₁,h₂]
  filter_upwards [before_preserving.quasiMeasurePreserving.ae ha,
    after_preserving.quasiMeasurePreserving.ae ha] with p hp hp'
  simp only [Spectral.jump,hp,hp']

/-- Relation between the jumps of the bilinear and linearised operators. -/
theorem jump_linear (f : Vel → ℝ) (p : Pair) :
    Spectral.jump f p = 2 * jump sqrtM f p := by
  simp only [Spectral.jump,Spectral.sum,jump,symTensor]
  ring

private theorem measurable_pairing {t f g : Vel → ℝ} {T A B : ℝ}
    (ht : SquareBound volume t T) (hf : SquareBound volume f A) (hg : SquareBound volume g B) :
    (∫ p, Spectral.jump t p * jump f g p ∂collisionVolume) =
      -4 * ∫ v, t v * Γ f g v := by
  let a := symTensor sqrtM t
  let b := symTensor f g
  let K (z : (Vel × Vel) × (Vel × Vel)) := a z.1 * (b z.2 - b z.1)
  have ha := unit_sqrtM.symm_tensor ht
  have hb := hf.symm_tensor hg
  have hk : Measurable K := (ha.meas.comp measurable_fst).mul
    ((hb.meas.comp measurable_snd).sub (hb.meas.comp measurable_fst))
  have hi : Integrable (fun p => K (beforePair p, afterPair p)) collisionVolume :=
    (ha.comp before_preserving).mul (hf.difference hg)
  obtain ⟨hj, he⟩ := Moments.pair_exchange hk hi
  rw [gamma_pairing ht hf hg]
  calc
    _ = ∫ p, -2 * (K (afterPair p, beforePair p) +
          K (beforePair p, afterPair p)) ∂collisionVolume := by
      refine integral_congr_ae <| ae_of_all _ fun p => ?_
      simp only [jump_linear,K,a,b,jump]
      ring
    _ = -4 * ∫ p, K (beforePair p, afterPair p) ∂collisionVolume := by
      rw [integral_const_mul,integral_add hj hi,he]
      ring

/-- Reversible form of the trilinear pairing for any test in velocity L². -/
theorem jump_pairing {t f g : Vel → ℝ} {A B : ℝ}
    (ht : MemLp t 2 volume) (hf : SquareBound volume f A) (hg : SquareBound volume g B) :
    (∫ p, Spectral.jump t p * jump f g p ∂collisionVolume) =
      -4 * ∫ v, t v * Γ f g v := by
  let hm := ht.aestronglyMeasurable
  have hu := SquareBound.of_int hm.measurable_mk ((memLp_congr_ae hm.ae_eq_mk).mp ht).integrable_sq
  refine Eq.trans (integral_congr_ae ((jump_ae hm.ae_eq_mk).mul (EventuallyEq.rfl))) ?_
  refine Eq.trans (measurable_pairing hu hf hg) (congrArg (fun b : ℝ => -4 * b) ?_)
  exact integral_congr_ae (hm.ae_eq_mk.symm.mul (EventuallyEq.rfl (f := Γ f g)))

/-- Quadratic form evaluated against an explicit linear action. The factor four accounts
for both incoming velocities and for exchanging the incoming and outgoing pairs. -/
theorem linear_pair {t f g : Vel → ℝ} (ha : LinearAction f g) (ht : MemLp t 2 volume) :
    (∫ p, Spectral.jump t p * Spectral.jump (weighted f) p ∂collisionVolume) =
      4 * ∫ v, t v * weighted g v := by
  have hf : Measurable (weighted f) :=
    continuous_sqrtM.measurable.mul ha.growth.1.continuous.measurable
  have hu := SquareBound.of_int hf (memLp_sqrtM_mul ha.growth).integrable_sq
  simp_rw [jump_linear (weighted f), mul_left_comm (Spectral.jump t _) (2:ℝ),
    ← ha.apply,lin,mul_left_comm (t _) (-2:ℝ)]
  rw [integral_const_mul,jump_pairing ht unit_sqrtM hu,integral_const_mul (-2:ℝ)]
  ring

end BoltzmannBlowup.Fluid.LerayEntropy
