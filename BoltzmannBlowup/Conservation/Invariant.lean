module

public import BoltzmannBlowup.Conservation.Exchange

/-!
# Symmetrising the collision integral in §2.3

The collision invariant `W` is tested against the first velocity by
symmetrising a nonnegative pair density. For (1.1), `eq:boltzmann`, this
density is the relative-speed factor times the product of the two gas
values. The exchange theorem applies without assuming integrability.

Main declaration `collision_invariant_lintegral`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric
open scoped ENNReal

namespace BoltzmannBlowup

private theorem symmetrised_pair_integral {W : Vel → ℝ}
    (hW : Measurable W) (hw : ∀ v, 0 ≤ W v)
    {P : Vel × Vel → ℝ≥0∞} (hP : Measurable P) (hs : ∀ v w : Vel, P (w,v) = P (v,w)) :
    (∫⁻ p : Vel × Vel, ENNReal.ofReal (W p.1 + W p.2) * P p ∂volume.prod volume) =
      2 * ∫⁻ v, ENNReal.ofReal (W v) * ∫⁻ w, P (v,w) := by
  let B := fun p : Vel × Vel => ENNReal.ofReal (W p.1) * P p
  have hm : Measurable B := (hW.comp measurable_fst).ennreal_ofReal.mul hP
  have he (p : Vel × Vel) : ENNReal.ofReal (W p.1 + W p.2) * P p = B p + B p.swap := by
    rcases p with ⟨v,w⟩
    simp only [B, Prod.swap_prod_mk, hs v w, ENNReal.ofReal_add (hw v) (hw w), add_mul]
  simp only [he]
  rw [lintegral_add_left hm, lintegral_prod_swap B, ← two_mul,
    lintegral_prod B hm.aemeasurable]
  congr 1
  refine lintegral_congr fun v => ?_
  exact lintegral_const_mul' (ENNReal.ofReal (W v)) (fun w => P (v,w)) ENNReal.ofReal_ne_top

/-- Average a test of the outgoing pair over the scattering direction. -/
private def averagedPair (P : Vel × Vel → ℝ≥0∞) (p : Vel × Vel) : ℝ≥0∞ :=
  ∫⁻ σ, P (postV p.1 p.2 σ.val, postW p.1 p.2 σ.val) ∂scattering

private theorem averagedPair_measurable {P : Vel × Vel → ℝ≥0∞} (hP : Measurable P) :
    Measurable (averagedPair P) := by
  have hm : Measurable (fun p : (Vel × Vel) × sphere (0 : Vel) 1 =>
      P (postV p.1.1 p.1.2 p.2.val, postW p.1.1 p.1.2 p.2.val)) := by
    refine hP.comp ?_
    unfold postV postW
    fun_prop
  exact hm.lintegral_prod_right'

private theorem averagedPair_symm (P : Vel × Vel → ℝ≥0∞) (v w : Vel) :
    averagedPair P (w,v) = averagedPair P (v,w) := by
  simp only [averagedPair, postV, postW, add_comm w v, norm_sub_rev w v]

/-- Collision invariants preserve a single-particle weighted integral of
any symmetric nonnegative pair density under angular averaging. -/
theorem collision_invariant_lintegral {W : Vel → ℝ}
    (hW : Measurable W) (hw : ∀ v, 0 ≤ W v)
    (hInv : ∀ v w σ : Vel, ‖σ‖ = 1 →
      W (postV v w σ) + W (postW v w σ) = W v + W w)
    {P : Vel × Vel → ℝ≥0∞} (hP : Measurable P) (hs : ∀ v w : Vel, P (w,v) = P (v,w)) :
    (∫⁻ v, ENNReal.ofReal (W v) * ∫⁻ w, ∫⁻ σ,
        P (postV v w σ.val, postW v w σ.val) ∂scattering) =
    ∫⁻ v, ENNReal.ofReal (W v) * ∫⁻ w, P (v,w) := by
  let F := fun p : Vel × Vel => ENNReal.ofReal (W p.1 + W p.2) * P p
  have hF : Measurable F :=
    ((hW.comp measurable_fst).add (hW.comp measurable_snd)).ennreal_ofReal.mul hP
  have he (p : Vel × Vel) :
      ENNReal.ofReal (W p.1 + W p.2) * averagedPair P p = averagedPair F p := by
    unfold averagedPair
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun σ => ?_
    have hu : ‖σ.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using σ.property
    simp only [F, hInv p.1 p.2 σ.val hu]
  change (∫⁻ v, ENNReal.ofReal (W v) * ∫⁻ w, averagedPair P (v,w)) = _
  apply (ENNReal.mul_right_inj (two_ne_zero : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top).mp
  rw [← symmetrised_pair_integral hW hw (averagedPair_measurable hP) (averagedPair_symm P),
    ← symmetrised_pair_integral hW hw hP hs]
  exact (lintegral_congr he).trans (lintegral_collision_exchange hF)

end BoltzmannBlowup
