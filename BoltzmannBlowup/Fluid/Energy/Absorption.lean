module

public import BoltzmannBlowup.Fluid.Energy.Collision

/-!
# Absorption of a microscopic collision source

This is the velocity estimate for §2, `sec:regular`. The usual argument
uses a spectral gap. Here `velocity_absorption` absorbs the trilinear term
directly into the linearised energy form. For H the symmetric tensor of
the test function and the Maxwellian square root, and F the source tensor,
we complete the square between incoming H and outgoing H + cF. The two
integrals of the square of H + cF agree by collision exchange.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BoltzmannBlowup.Fluid.Energy

open BoltzmannBlowup.Fluid.Regular

/-- Integrating a measurable real function after a measure-preserving map. -/
theorem preserved_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {p : α → β} (hp : MeasurePreserving p μ ν)
    {f : β → ℝ} (hf : Measurable f) :
    (∫ x, f (p x) ∂μ) = ∫ y, f y ∂ν := by
  rw [← integral_map_of_stronglyMeasurable hp.measurable hf.stronglyMeasurable, hp.map_eq]

/-- Test the collision operator against a velocity function, then symmetrise
the two incoming velocities. -/
theorem gamma_pairing {e f g : Vel → ℝ} {E A B : ℝ}
    (he : SquareBound volume e E) (hf : SquareBound volume f A) (hg : SquareBound volume g B) :
    (∫ v, e v * Γ f g v) =
      ∫ p, symTensor sqrtM e (beforePair p) * jump f g p ∂collisionVolume := by
  let K := fun p : Vel × CollisionSpace => e p.1 * sqrtM p.2.1 * jump f g p
  have hi : Integrable K collisionVolume :=
    (he.tensor unit_partner).mul (hf.difference hg)
  have hm : Measurable K :=
    (he.tensor unit_partner).meas.mul (hf.difference hg).meas
  have hs : Integrable (fun p => K (swapPair p)) collisionVolume :=
    (swap_preserving.integrable_comp hi.aestronglyMeasurable).mpr hi
  calc
    _ = ∫ p, K p ∂collisionVolume := by
      rw [integral_prod _ hi]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      change e v * (∫ p, sqrtM p.1 * jump f g (v, p) ∂collisionMeasure) = _
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun p => (mul_assoc _ _ _).symm)
    _ = ∫ p, (K p + K (swapPair p)) / 2 ∂collisionVolume := by
      rw [integral_div, integral_add hi hs, preserved_integral swap_preserving hm]
      ring
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [K, jump_swap]
      simp only [symTensor, beforePair, swapPair]
      ring

private theorem algebra (H H' F F' c : ℝ) :
    2 * (H * (H' - H) + c * (H * (F' - F))) ≤
      ((H' + c * F') ^ 2 - (H + c * F) ^ 2) + c ^ 2 * F ^ 2 := by
  nlinarith only [sq_nonneg (H' + c * F' - H)]

private theorem tensor_absorption {H F : Vel × Vel → ℝ} {A B : ℝ}
    (hH : SquareBound (volume.prod volume) H A) (hF : SquareBound (volume.prod volume) F B)
    (c : ℝ) :
    2 * ((∫ p, H (beforePair p) * (H (afterPair p) - H (beforePair p)) ∂collisionVolume) +
      c * ∫ p, H (beforePair p) * (F (afterPair p) - F (beforePair p)) ∂collisionVolume) ≤
    c ^ 2 * B := by
  let U := fun p => H p + c * F p
  have hU : SquareBound (volume.prod volume) U (2 * (A + c ^ 2 * B)) := hH.add (hF.scale c)
  have hh := hH.comp before_preserving
  have hf := hF.comp before_preserving
  have hi := hh.mul ((hH.comp after_preserving).sub hh)
  have hj := hh.mul ((hF.comp after_preserving).sub hf)
  have ht := (hU.comp after_preserving).int
  have hu := (hU.comp before_preserving).int
  have hv := hf.int.const_mul (c ^ 2)
  rw [← integral_const_mul c, ← integral_add hi (hj.const_mul c), ← integral_const_mul]
  refine (integral_mono ((hi.add (hj.const_mul c)).const_mul 2)
    ((ht.sub hu).add hv)
    (fun p => algebra (H (beforePair p)) (H (afterPair p)) (F (beforePair p))
      (F (afterPair p)) c)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (ht.sub hu) hv]
  simp only [Pi.sub_apply]
  rw [integral_sub ht hu,
    preserved_integral after_preserving (hU.meas.pow_const 2),
    preserved_integral before_preserving (hU.meas.pow_const 2),
    sub_self, zero_add, integral_const_mul]
  exact mul_le_mul_of_nonneg_left hf.le (sq_nonneg _)

/-- Collision-form estimate for arbitrary real source coefficient.
The linearised contribution is nonpositive when the coefficient vanishes. -/
theorem velocity_absorption {e f g : Vel → ℝ} {E A B : ℝ} (he : SquareBound volume e E)
    (hf : SquareBound volume f A) (hg : SquareBound volume g B) (c : ℝ) :
    2 * ((∫ v, e v * Γ sqrtM e v) + c * ∫ v, e v * Γ f g v) ≤ c ^ 2 * (A * B) := by
  rw [gamma_pairing he unit_sqrtM he, gamma_pairing he hf hg]
  exact tensor_absorption (unit_sqrtM.symm_tensor he) (hf.symm_tensor hg) c

end BoltzmannBlowup.Fluid.Energy
