module

public import BoltzmannBlowup.Fluid.Pulse.CoreVariation

/-!
# All orders of the combined packet

The shell bound in `eq:data` is proved before converting back to
physical variables. The common gate multiplies a constant positive
plateau plus a much smaller signed lift. The resulting bounds have one
amplitude for both the ordinary and simultaneous derivatives.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {S : Packets} {n : ℕ} {d : ℝ}

private theorem core_variation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hn : Ready S n) (hd : d ≤ 1/128) (p : Phase)
    (L : E →L[ℝ] Variation) (hL : ‖L‖ ≤ 1) (m : ℕ)
    {C A : ℝ} (hC : 0 < C)
    (hg : ∀ j ≤ m, ‖iteratedFDeriv ℝ j (fun q => gate n (shift n p q)) 0‖ ≤ A)
    (hs : ∀ j ≤ m, ‖iteratedFDeriv ℝ j (fun q => signed S n (shift n p (L q))) 0‖ ≤
      C * sc n (γ-κ)) :
    ‖iteratedFDeriv ℝ m (fun q => core S d n (shift n p (L q))) 0‖ ≤
      (2:ℝ)^m * A * (1+C) * sc n (-d) := by
  have hb : ContDiff ℝ ∞ (fun q => gate n (shift n p q)) :=
    (gate_smooth n).comp (shift_smooth n p)
  have hs' : ContDiff ℝ ∞ (fun q => signed S n (shift n p (L q))) :=
    hn.signed_smooth.comp ((shift_smooth n p).comp L.contDiff)
  have h₁ (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j (fun q => gate n (shift n p (L q))) 0‖ ≤ A :=
    (jet_restrict hb L hL j).trans (hg j hj)
  have h₂ (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j (fun q => sc n (-d) + signed S n (shift n p (L q))) 0‖ ≤
        (1+C) * sc n (-d) := by
    refine (jet_add_const hs' (sc_nonneg _ _) 0 j).trans ?_
    rw [add_mul, one_mul]
    exact add_le_add_right ((hs j hj).trans
      (mul_le_mul_of_nonneg_left (amplitude_le hd n) hC.le)) _
  rw [mul_assoc ((2:ℝ)^m * A)]
  exact jet_mul (hb.comp L.contDiff) (contDiff_const.add hs') h₁ h₂

/-- Uniform estimates for an arbitrary fixed order of translation and joint
derivatives. Each may subsequently be pulled back to the physical data. -/
theorem Packets.core_jet (S : Packets) (hd : d ≤ 1/128) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, Ready S n → ∀ p,
      ‖iteratedFDeriv ℝ m (fun q => core S d n (shift n p (translations q))) 0‖ ≤
        C * sc n (-d) ∧
      ‖iteratedFDeriv ℝ m (fun q => core S d n (shift n p (joint q))) 0‖ ≤
        C * sc n (-d) := by
  obtain ⟨C,hC,hc⟩ := S.uniform m
  obtain ⟨A,hA,hg⟩ := gate_jet m
  refine ⟨2^m * A * (1+C), by positivity, fun n hn p => ?_⟩
  exact ⟨core_variation hn hd p translations translations_le m hC (hg n p)
      (fun j hj => hn.translation_bound hC.le (hc n j hj) p),
    core_variation hn hd p joint joint_le m hC (hg n p)
      (fun j hj => hn.joint_bound hC.le (hc n j hj) p)⟩

/-- Smoothness of a translation variation. -/
theorem Ready.translation_smooth (hn : Ready S n) (d : ℝ) (p : Phase) :
    ContDiff ℝ ∞ (fun q => core S d n (shift n p (translations q))) :=
  (hn.core_smooth d).comp ((shift_smooth n p).comp translations.contDiff)

/-- Smoothness of a joint variation. -/
theorem Ready.joint_smooth (hn : Ready S n) (d : ℝ) (p : Phase) :
    ContDiff ℝ ∞ (fun q => core S d n (shift n p (joint q))) :=
  (hn.core_smooth d).comp ((shift_smooth n p).comp joint.contDiff)

/-- In particular the first spatial derivative of the gate is uniformly bounded. -/
theorem gate_spatial_bound : ∃ C : ℝ, 0 < C ∧ ∀ n y z,
    ‖fderiv ℝ (fun x => gate n (x,z)) y‖ ≤ C := by
  obtain ⟨C,hC,hg⟩ := gate_jet 1
  refine ⟨C,hC,fun n y z => ?_⟩
  let L := translations.comp (ContinuousLinearMap.inl ℝ Vel Vel)
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => ?_
    change ‖((0:Vel →L[ℝ] Vel),q,(0:Vel))‖ ≤ _
    simp only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg q),
      max_eq_right (norm_nonneg q), one_mul, le_refl]
  have hb : ContDiff ℝ ∞ (fun q => gate n (shift n (y,z) q)) :=
    (gate_smooth n).comp (shift_smooth n (y,z))
  have hh := (jet_restrict hb L hL 1).trans (hg n (y,z) 1 le_rfl)
  have he : (fun q => gate n (shift n (y,z) (L q))) =
      fun q => (fun x => gate n (x,z)) (y+q) := by
    funext q
    change gate n (shift n (y,z) ((0:Vel →L[ℝ] Vel),q,(0:Vel))) = _
    simp only [shift, zero_apply, add_zero, smul_zero]
  rw [he, iteratedFDeriv_comp_add_left (f := fun x => gate n (x,z)), add_zero, norm_iteratedFDeriv_one] at hh
  exact hh

end BoltzmannBlowup.Fluid.Pulse
