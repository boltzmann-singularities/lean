module

public import BoltzmannBlowup.Fluid.LerayEntropy.Jump

/-!
# Reversing the limiting collision test

In Remark 4, `sec:conclude`, testing the collision rate against
a linearized velocity jump gives minus four times the incoming
pairing. Only square integrability and measurability are used.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Energy

private def rootPair (f : Vel → ℝ) (p : Vel × Vel) :=
  Real.sqrt (f p.1 * f p.2)

private theorem rate_eq (ε : ℝ) (F : Gas) (t : ℝ) (x : Vel) (p : Pair) :
    rate ε F t x p =
      (rootPair (F t x) (afterPair p) - rootPair (F t x) (beforePair p))/ε^2 := rfl

/-- The square-root collision rate is symmetric in the incoming velocities. -/
theorem rate_swap (ε : ℝ) (F : Gas) (t : ℝ) (x : Vel) (p : Pair) :
    rate ε F t x (swapPair p) = rate ε F t x p := by
  rw [rate_eq,rate_eq,after_swap]
  simp only [rootPair,swapPair,beforePair,mul_comm (F t x p.2.1)]

variable {F : Gas} {t ε : ℝ} {x : Vel} {w : Vel → ℝ}

private theorem swap_integral (hm : Measurable (F t x)) (hw : Measurable w) :
    (∫ p, rate ε F t x p * (sqrtM p.1 * w p.2.1) ∂collisionVolume) =
      ∫ p, rate ε F t x p * w p.1 * sqrtM p.2.1 ∂collisionVolume := by
  have ha : Measurable (rootPair (F t x)) :=
    ((hm.comp measurable_fst).mul (hm.comp measurable_snd)).sqrt
  let g (p : Pair) := rate ε F t x p * w p.1 * sqrtM p.2.1
  have hg : Measurable g := by
    simp only [g,rate_eq]
    exact ((((ha.comp after_preserving.measurable).sub (ha.comp before_preserving.measurable)).div_const _).mul (hw.comp measurable_fst)).mul
        (continuous_sqrtM.measurable.comp measurable_snd.fst)
  calc
    _ = ∫ p, g (swapPair p) ∂collisionVolume := by
      refine integral_congr_ae <| ae_of_all _ fun p => ?_
      simp only [g,rate_swap]
      simp only [swapPair]
      ring
    _ = ∫ p, g p ∂collisionVolume := by
      rw [← integral_map_of_stronglyMeasurable swap_preserving.measurable
        hg.stronglyMeasurable,swap_preserving.map_eq]

private theorem before_integral (hm : Measurable (F t x))
    (hr : MemLp (rate ε F t x) 2 collisionVolume) (hw : Measurable w)
    (hi : MemLp w 2 volume) :
    (∫ p, rate ε F t x p * Spectral.sum w (beforePair p) ∂collisionVolume) =
      2 * ∫ p, rate ε F t x p * w p.1 * sqrtM p.2.1 ∂collisionVolume := by
  have hv : MemLp (fun p : Pair => w p.1 * sqrtM p.2.1) 2 collisionVolume := by
    change MemLp ((fun z : Vel × Vel => w z.1 * sqrtM z.2) ∘ beforePair) 2 collisionVolume
    exact (Spectral.tensor_memLp hi Expansion.memLp_sqrtM).comp_measurePreserving before_preserving
  have hu : MemLp (fun p : Pair => sqrtM p.1 * w p.2.1) 2 collisionVolume := by
    change MemLp ((fun z : Vel × Vel => sqrtM z.1 * w z.2) ∘ beforePair) 2 collisionVolume
    exact (Spectral.tensor_memLp Expansion.memLp_sqrtM hi).comp_measurePreserving before_preserving
  have ih : Integrable (fun p => rate ε F t x p * (w p.1 * sqrtM p.2.1)) collisionVolume :=
    hr.integrable_mul hv
  have ij : Integrable (fun p => rate ε F t x p * (sqrtM p.1 * w p.2.1)) collisionVolume :=
    hr.integrable_mul hu
  simp only [Spectral.sum,beforePair,mul_add]
  rw [integral_add ih ij,swap_integral hm hw]
  simp only [← mul_assoc,two_mul]

/-- The linearized jump tested against the collision rate. -/
theorem reverse_pair (hm : Measurable (F t x))
    (hr : MemLp (rate ε F t x) 2 collisionVolume) (hw : Measurable w)
    (hi : MemLp w 2 volume) :
    (∫ p, rate ε F t x p * Spectral.jump w p ∂collisionVolume) =
      -4 * ∫ p, rate ε F t x p * w p.1 * sqrtM p.2.1 ∂collisionVolume := by
  let g (z : (Vel × Vel) × Vel × Vel) :=
    (rootPair (F t x) z.2 - rootPair (F t x) z.1)/ε^2 * Spectral.sum w z.1
  have ha : Measurable (rootPair (F t x)) :=
    ((hm.comp measurable_fst).mul (hm.comp measurable_snd)).sqrt
  have hu := continuous_sqrtM.measurable
  have hs : Measurable (Spectral.sum w) :=
    ((hw.comp measurable_fst).mul (hu.comp measurable_snd)).add
      ((hu.comp measurable_fst).mul (hw.comp measurable_snd))
  have hg : Measurable g :=
    (((ha.comp measurable_snd).sub (ha.comp measurable_fst)).div_const _).mul
      (hs.comp measurable_fst)
  have ih : Integrable (fun p => g (beforePair p,afterPair p)) collisionVolume :=
    hr.integrable_mul ((Spectral.sum_memLp hi).comp_measurePreserving before_preserving)
  obtain ⟨ij,hij⟩ := Moments.pair_exchange hg ih
  calc
    _ = ∫ p, -(g (afterPair p,beforePair p) + g (beforePair p,afterPair p))
        ∂collisionVolume := by
      refine integral_congr_ae <| ae_of_all _ fun p => ?_
      simp only [rate_eq,g,Spectral.jump]
      ring
    _ = -2 * ∫ p, rate ε F t x p * Spectral.sum w (beforePair p) ∂collisionVolume := by
      rw [integral_neg,integral_add ij ih,hij]
      change -(_ + _) = -2 * ∫ p, g (beforePair p,afterPair p) ∂collisionVolume
      ring
    _ = _ := by rw [before_integral hm hr hw hi]; ring

end BoltzmannBlowup.Fluid.LerayEntropy
