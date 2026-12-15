module

public import BoltzmannBlowup.Fluid.LerayMicro.Inputs
public import BoltzmannBlowup.Fluid.Spectral.Basic

/-!
# Estimating the linearized collision jump

In the Leray limit of Remark 4 (`sec:conclude`), expanding the two
square roots recovers the linearized jump exactly, up to the quadratic
collision term. The latter is controlled at each space-time point by
the square of the local energy density.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayMicro

open Averaging LerayAveraging LerayEntropy Energy

variable {ε : ℝ} {F : Gas} {t : ℝ} {x : Vel}

/-- Expansion of one square root of a two-particle density. -/
theorem pair_expansion (hε : 0 < ε) (q : Vel × Vel) (hq : 0 ≤ F t x q.1) :
    Real.sqrt (F t x q.1 * F t x q.2) = sqrtM q.1 * sqrtM q.2 +
      ε * Spectral.sum (fluct ε F t x) q +
      ε^2 * symTensor (fluct ε F t x) (fluct ε F t x) q := by
  rw [Real.sqrt_mul hq]
  unfold Spectral.sum symTensor fluct
  field_simp
  ring

/-- Exact identity for the linearized jump at almost every collision. -/
theorem jump_eq (hε : 0 < ε) (hn : ∀ᵐ v, 0 ≤ F t x v) :
    ∀ᵐ p ∂collisionVolume,
      Spectral.jump (fluct ε F t x) p =
        ε * (rate ε F t x p - Energy.jump (fluct ε F t x) (fluct ε F t x) p) := by
  have hh : ∀ᵐ q ∂(volume : Measure Vel).prod (volume : Measure Vel), 0 ≤ F t x q.1 :=
    Measure.quasiMeasurePreserving_fst.ae hn
  filter_upwards [after_preserving.quasiMeasurePreserving.ae hh,
    before_preserving.quasiMeasurePreserving.ae hh] with p ha hb
  have he : sqrtM (afterPair p).1 * sqrtM (afterPair p).2 =
      sqrtM (beforePair p).1 * sqrtM (beforePair p).2 := Regular.sqrtM_pair _ _
  have hr : rate ε F t x p =
      (Real.sqrt (F t x (afterPair p).1 * F t x (afterPair p).2) -
      Real.sqrt (F t x (beforePair p).1 * F t x (beforePair p).2)) / ε^2 := rfl
  rw [hr,pair_expansion hε _ ha,pair_expansion hε _ hb,he,Spectral.jump,Energy.jump]
  field_simp
  ring

/-- The full collision mass at a space-time point. -/
def production (ε : ℝ) (F : Gas) (z : ST) :=
  ∫ p, collisionMass ε F (z,p) ∂collisionVolume

/-- Nonnegativity of the production. -/
theorem production_nonneg (ε : ℝ) (F : Gas) (z : ST) :
    0 ≤ production ε F z := integral_nonneg fun _ => sq_nonneg _

/-- The estimate on one fibre. No bound on the local energy density
is required at this stage. -/
theorem jump_estimate (hε : 0 < ε) (hn : ∀ᵐ v, 0 ≤ F t x v)
    (hh : SquareBound volume (fluct ε F t x) (density (fluct ε F) (t,x)))
    (hr : Integrable (fun p => collisionMass ε F ((t,x),p)) collisionVolume) :
    (∫ p, Spectral.jump (fluct ε F t x) p ^ 2 ∂collisionVolume) ≤
      ε^2 * (2 * (production ε F (t,x) + 4 * (density (fluct ε F) (t,x) ^ 2))) := by
  have hj := (Spectral.jump_memLp hh.memLp).integrable_sq
  have hd := hh.difference hh
  have hi := ((hr.add hd.int).const_mul 2).const_mul (ε^2)
  refine (integral_mono_ae hj hi ?_).trans ?_
  · filter_upwards [jump_eq hε hn] with p hp
    rw [hp,mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simp only [Pi.add_apply,collisionMass]
    nlinarith only [sq_nonneg (rate ε F t x p + Energy.jump (fluct ε F t x) (fluct ε F t x) p)]
  · rw [integral_const_mul,integral_const_mul,integral_add' hr hd.int]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ?_) zero_le_two) (sq_nonneg _)
    simpa only [sq] using hd.le

/-- The time-space production is integrable with the same global bound. -/
theorem Data.production_int {U C : ℝ} (h : Data ε U C F) :
    Integrable (production ε F) (slab U) ∧ (∫ z, production ε F z ∂slab U) ≤ C :=
  ⟨h.collision.1.integral_prod_left,(integral_prod _ h.collision.1).symm.trans_le h.collision.2⟩

end BoltzmannBlowup.Fluid.LerayMicro
