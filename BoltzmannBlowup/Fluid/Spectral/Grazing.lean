module

public import BoltzmannBlowup.Fluid.Spectral.Form
public import BoltzmannBlowup.Collision.RadialSphere

/-!
# Smallness of collisions with small relative deflection

For the spectral estimate in Remark 4 after `sec:conclude`, the
deflection from the incoming velocity to the outgoing partner is
small only on a spherical cap. Its probability is at most the square
of the relative tolerance, uniformly in the incoming velocities.
The main declaration is `grazing_integral`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Spectral

open Energy (afterPair beforePair before_preserving collisionVolume preserved_integral)

/-- The space of scattering directions. -/
private abbrev Direction := ↥(Metric.sphere (0 : Vel) 1)

variable {τ : ℝ}

/-- Collisions with a nonzero relative speed and a small displacement
of the outgoing partner from the first incoming particle. -/
def grazing (τ : ℝ) : Set (Vel × CollisionSpace) :=
  {p | 0 < ‖p.1 - p.2.1‖ ∧ ‖p.1 - (afterPair p).2‖ ≤ τ * ‖p.1 - p.2.1‖}

/-- Measurability of the small-deflection set. -/
theorem grazing_meas (τ : ℝ) : MeasurableSet (grazing τ) := by
  change MeasurableSet ({p : Vel × CollisionSpace | 0 < ‖p.1 - p.2.1‖} ∩
    {p | ‖p.1 - (afterPair p).2‖ ≤ τ * ‖p.1 - p.2.1‖})
  unfold afterPair postW
  exact (measurableSet_lt measurable_const (by fun_prop)).inter
    (measurableSet_le (by fun_prop) (by fun_prop))

private theorem cap_angle {v w : Vel} {σ : Direction} (hp : (v,w,σ) ∈ grazing τ)
    {e : Vel} (he : e = ‖v - w‖⁻¹ • (v - w)) (hn : ‖e‖ = 1) :
    ⟪e,σ.val⟫ ≤ 2 * τ ^ 2 - 1 := by
  have hd : 0 < ‖v - w‖ := hp.1
  have hx : ‖v - postW v w σ.val‖ ≤ τ * ‖v - w‖ := hp.2
  have hσ : ‖σ.val‖ = 1 := by simp
  have hv : ‖v - w‖ • (e + σ.val) = (2:ℝ) • (v - postW v w σ.val) := by
    rw [smul_add,he,smul_inv_smul₀ hd.ne']
    unfold postW
    module
  have hb : ‖e + σ.val‖ ≤ 2 * τ := by
    apply le_of_mul_le_mul_left _ hd
    rw [← Real.norm_of_nonneg hd.le,← norm_smul,hv,norm_smul,
      Real.norm_of_nonneg hd.le,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  have hh := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [norm_add_sq_real,hn,hσ] at hh
  linarith

private theorem cap_measure (τ : ℝ) (v w : Vel) :
    scattering {σ : Direction | (v,w,σ) ∈ grazing τ} ≤ ENNReal.ofReal (τ ^ 2) := by
  let S : Set Direction := {σ | (v,w,σ) ∈ grazing τ}
  have hs : MeasurableSet S := (grazing_meas τ).preimage
    (show Measurable (fun σ : Direction => (v,w,σ)) by fun_prop)
  by_cases hd : 0 < ‖v - w‖
  · let e := ‖v - w‖⁻¹ • (v - w)
    have hn : ‖e‖ = 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖v - w‖⁻¹),inv_mul_cancel₀ hd.ne']
    let b := 2 * τ ^ 2 - 1
    let F := (Iic b).indicator (fun _ => (1:ℝ≥0∞))
    have hm : Measurable F := measurable_const.indicator measurableSet_Iic
    rw [← lintegral_indicator_one hs]
    refine le_trans ?_ ((lintegral_scattering_inner hn hm).trans_le ?_)
    · refine lintegral_mono fun σ => ?_
      by_cases hσ : σ ∈ S
      · have hb : ⟪e,σ.val⟫ ∈ Iic b := cap_angle hσ rfl hn
        simp [F,indicator_of_mem hb,indicator_of_mem hσ]
      · simp [hσ]
    · unfold F
      rw [setLIntegral_indicator measurableSet_Iic,setLIntegral_one]
      have hsub : Iic b ∩ Ioo (-1) 1 ⊆ Icc (-1) b := fun _ h => ⟨h.2.1.le,h.1⟩
      refine (mul_le_mul_right (measure_mono hsub) _).trans_eq ?_
      rw [Real.volume_Icc,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1 / 2)]
      unfold b
      congr 1
      ring
  · have he : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h => hd h.1
    change scattering S ≤ _
    rw [he,measure_empty]
    exact zero_le

/-- Integrating a nonnegative function of the incoming pair over the
small-deflection set gains a factor of the square of the tolerance. -/
theorem grazing_integral (τ : ℝ) {H : Vel × Vel → ℝ} (hm : Measurable H)
    (hi : Integrable H (volume.prod volume)) (hn : ∀ q, 0 ≤ H q) :
    (∫ p, (grazing τ).indicator (fun p => H (beforePair p)) p ∂collisionVolume) ≤
      τ ^ 2 * ∫ q, H q ∂volume.prod volume := by
  let G := (grazing τ).indicator (fun p => H (beforePair p))
  have mg : Measurable G := (hm.comp before_preserving.measurable).indicator (grazing_meas τ)
  have ig : Integrable G collisionVolume :=
    (before_preserving.integrable_comp_of_integrable hi).indicator (grazing_meas τ)
  have hp := measurePreserving_prodAssoc (volume : Measure Vel) (volume : Measure Vel) scattering
  have ih := hp.integrable_comp_of_integrable ig
  refine (preserved_integral hp mg).symm.trans_le ?_
  rw [integral_prod (fun x => G (MeasurableEquiv.prodAssoc x)) ih,← integral_const_mul]
  refine integral_mono ih.integral_prod_left (hi.const_mul _) fun q => ?_
  let S : Set Direction := {σ | (q.1,q.2,σ) ∈ grazing τ}
  have hs : MeasurableSet S := (grazing_meas τ).preimage
    (show Measurable (fun σ : Direction => (q.1,q.2,σ)) by fun_prop)
  change (∫ σ, S.indicator (fun _ => H q) σ ∂scattering) ≤ τ ^ 2 * H q
  rw [integral_indicator hs,setIntegral_const,smul_eq_mul,Measure.real]
  refine mul_le_mul_of_nonneg_right ?_ (hn q)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (cap_measure τ q.1 q.2)).trans_eq
    (ENNReal.toReal_ofReal (sq_nonneg τ))

end BoltzmannBlowup.Fluid.Spectral
