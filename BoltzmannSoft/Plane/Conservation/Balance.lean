module

public import BoltzmannSoft.Plane.Conservation.Invariant

/-!
# The weighted collision identity of §§2.2–2.3

For the operators in (1.1), `eq:be`, symmetrising and exchanging
the incoming and outgoing directions equates weighted gain and loss.
The outer integrals are extended nonnegative integrals. In particular
there is no need to assume the moment estimate being proved.
This extends the argument to the dimension-two remark.

Main declaration `collision_balance`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric
open scoped ENNReal

namespace BoltzmannSoft.Plane

/-- Gain and loss have the same moment for every nonnegative collision
invariant. Integrability of the inner collision integrals identifies
the Bochner integrals in the operators with their nonnegative versions. -/
theorem collision_balance (k : Kernel) (f : Gas) (t : ℝ) (x : Vel) (W : Vel → ℝ)
    (hf : Measurable (f t x)) (hn : ∀ v, 0 ≤ f t x v)
    (hW : Measurable W) (hw : ∀ v, 0 ≤ W v)
    (hInv : ∀ v w σ : Vel, ‖σ‖ = 1 →
      W (postV v w σ) + W (postW v w σ) = W v + W w)
    (hg : ∀ v, Integrable (gainTerm k (f t x) (f t x) v) collisionMeasure)
    (hl : ∀ v, Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * f t x w)) :
    (∫⁻ v, ENNReal.ofReal (W v * gain k f f t x v)) =
      ∫⁻ v, ENNReal.ofReal (W v * (f t x v * loss k f t x v)) := by
  let P := fun p : Vel × Vel =>
    ENNReal.ofReal (‖p.1 - p.2‖ ^ k.γ * (f t x p.1 * f t x p.2))
  have hp : Measurable P :=
    ((show Measurable (fun p : Vel × Vel => ‖p.1 - p.2‖ ^ k.γ) by fun_prop).mul
      ((hf.comp measurable_fst).mul (hf.comp measurable_snd))).ennreal_ofReal
  have hs (v w : Vel) : P (w,v) = P (v,w) := by
    simp only [P, norm_sub_rev w v, mul_comm (f t x w) (f t x v)]
  have hp' (v w : Vel) (σ : sphere (0 : Vel) 1) :
      ENNReal.ofReal (angularWeight k (v - w) σ) *
        P (postV v w σ.val, postW v w σ.val) =
        ENNReal.ofReal (gainTerm k (f t x) (f t x) v (w,σ)) := by
    have hu : ‖σ.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using σ.property
    simp only [P, collision_relative, norm_smul, hu, mul_one,
      Real.norm_of_nonneg (norm_nonneg _), gainTerm, collisionWeight]
    rw [← ENNReal.ofReal_mul (angularWeight_nonneg _ _ _)]
    congr 1
    ring
  have hleft (v : Vel) :
      ENNReal.ofReal (W v * gain k f f t x v) =
        ENNReal.ofReal (W v) *
          ∫⁻ w, ∫⁻ σ, ENNReal.ofReal (angularWeight k (v - w) σ) *
            P (postV v w σ.val, postW v w σ.val) ∂scattering := by
    have hnn : 0 ≤ᵐ[collisionMeasure] gainTerm k (f t x) (f t x) v :=
      ae_of_all _ (fun _ => mul_nonneg (collisionWeight_nonneg _ _ _)
        (mul_nonneg (hn _) (hn _)))
    rw [ENNReal.ofReal_mul (hw v), gain, ofReal_integral_eq_lintegral_ofReal (hg v) hnn]
    simp only [hp']
    exact congrArg (ENNReal.ofReal (W v) * ·)
      (lintegral_prod _ (hg v).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
  have hright (v : Vel) :
      ENNReal.ofReal (W v * (f t x v * loss k f t x v)) =
        ENNReal.ofReal (W v) * ∫⁻ w, P (v,w) := by
    have hnn : 0 ≤ᵐ[volume] (fun w : Vel => ‖v - w‖ ^ k.γ * f t x w) :=
      ae_of_all _ (fun w => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hn w))
    rw [ENNReal.ofReal_mul (hw v), ENNReal.ofReal_mul (hn v), loss,
      ofReal_integral_eq_lintegral_ofReal (hl v) hnn,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    refine lintegral_congr fun w => ?_
    simp only [P, mul_left_comm (‖v - w‖ ^ k.γ) (f t x v), ENNReal.ofReal_mul (hn v)]
  exact (lintegral_congr hleft).trans
    ((collision_invariant_lintegral k hW hw hInv hp hs).trans (lintegral_congr hright).symm)

end BoltzmannSoft.Plane
