module

public import BoltzmannBlowup.Fluid.JointLift.Average

/-!
# Anisotropic decay of the joint spectral lift

The estimate `eq:liftdecay` follows from one Schwartz bound on the
joint amplitude. The transverse distance, scaled spatial norm and axial
integration weight are controlled by powers of the norm after shear.
Integration in time supplies one additional inverse power of K.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap Metric
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.JointLift

open Lift

private theorem pull_weights {P D V W X Y C : ℝ} {j L : ℕ}
    (hD : 0 ≤ D) (hV : 0 ≤ V) (hW : 0 < W) (hX : 0 < X) (hY : 0 < Y)
    (hd : D ≤ P^2) (hw : W ≤ P) (hx : X ≤ P) (hy : Y ≤ P^2)
    (hv : P^(2*j+3*L+2) * V ≤ C) :
    V * D^j ≤ C * (X^L)⁻¹ * (Y^L)⁻¹ * (W^2)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),← div_eq_mul_inv,
    le_div_iff₀ (by positivity),← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ ≤ V * (P^2)^j * P^2 * (P^2)^L * P^L := by gcongr
    _ = P^(2*j+3*L+2) * V := by
      rw [show 2*j+3*L+2 = 2*j+2+2*L+L by omega,pow_add P _ L,
        pow_add P _ (2*L),pow_add P (2*j),pow_mul P 2 j,pow_mul P 2 L]
      ring
    _ ≤ C := hv

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (H : Amplitude)

private theorem term_estimate (j L : ℕ) :
    ∃ C > (0:ℝ), ∀ K ≥ (1:ℝ), ∀ y z, 0 < ‖z‖ → ∀ t, ∀ T : E →L[ℝ] Phase,
      ‖(shear K t).comp T‖ ≤ (1 + ‖shear K t (y,z)‖) * (1 + ‖t‖) →
      ‖iteratedFDeriv ℝ j (fun u => term H K t ((y,z) + T u)) 0‖ ≤
        C * (bracket (transverse z y)^L)⁻¹ * (bracket (K⁻¹ • y)^L)⁻¹ *
          lineWeight (longitudinal z y) ‖z‖ t := by
  obtain ⟨C,hC,hH⟩ := rapid H (2*j+3*L+2) j
  refine ⟨C,hC,fun K hK y z hz t T hT => ?_⟩
  let p := (t,shear K t (y,z))
  have hs : 1 + ‖p.2‖ ≤ 1 + ‖p‖ := add_le_add le_rfl (norm_snd_le p)
  have he : (1 + ‖p.2‖) * (1 + ‖t‖) ≤ (1+‖p‖)^2 := by
    rw [sq]
    exact mul_le_mul hs (add_le_add le_rfl (norm_fst_le p)) (by positivity) (by positivity)
  have hd := term_deriv H K t (y,z) T 0 j
  rw [map_zero,add_zero] at hd
  refine hd.trans (pull_weights (P := 1 + ‖p‖)
    (norm_nonneg _) (norm_nonneg _) (by positivity) (bracket_pos _) (bracket_pos _)
    (hT.trans he) ?_ ((transverse_weight_le hz y K t).trans hs)
    ((scaled_weight_le hK y z t).trans he) (hH p))
  exact (add_le_add le_rfl ((longitudinal_le hz y t).trans (norm_fst_le p.2))).trans hs

private theorem shell_of_deriv {K : ℝ} (hK : 0 < K) (hH : Shell H)
    (y z : Vel) (T : E →L[ℝ] Phase) (j : ℕ)
    (h : iteratedFDeriv ℝ j (fun u => average H K ((y,z) + T u)) 0 ≠ 0) : K ≤ ‖z‖ := by
  let f := fun u => average H K ((y,z) + T u)
  have hs : tsupport f ⊆ {u | K ≤ ‖((y,z) + T u).2‖} := by
    refine closure_minimal (fun u hu => (average_support H hH hK _ hu).1)
      (isClosed_le continuous_const (by fun_prop))
  have hz : (0 : E) ∈ tsupport f := support_iteratedFDeriv_subset j (Function.mem_support.mpr h)
  simpa using hs hz

/-- Uniform estimate for perturbations obeying the shear bound. -/
theorem average_estimate (hH : Shell H) (j L : ℕ) :
    ∃ C > (0:ℝ), ∀ K ≥ (1:ℝ), ∀ y z, ∀ T : E →L[ℝ] Phase,
      (∀ t, ‖(shear K t).comp T‖ ≤ (1 + ‖shear K t (y,z)‖) * (1 + ‖t‖)) →
      ‖iteratedFDeriv ℝ j (fun u => average H K ((y,z) + T u)) 0‖ ≤
        C * K^(-4:ℝ) * bracket (transverse z y)^(-(L:ℝ)) * bracket (K⁻¹ • y)^(-(L:ℝ)) := by
  obtain ⟨C,hC,he⟩ := term_estimate (E := E) H j L
  have hc := lineConst_nonneg
  refine ⟨C * (lineConst + 1), by positivity, fun K hK y z T hT => ?_⟩
  have hp := zero_lt_one.trans_le hK
  have hX := bracket_pos (transverse z y)
  have hY := bracket_pos (K⁻¹ • y)
  by_cases h : iteratedFDeriv ℝ j (fun u => average H K ((y,z) + T u)) 0 = 0
  · rw [h,norm_zero]
    positivity
  have hz := shell_of_deriv H hp hH y z T j h
  have hz' := hp.trans_le hz
  rw [average_deriv H hK,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (K⁻¹)^3)]
  have hint := (lineWeight_integrable (longitudinal z y) hz').const_mul
    (C * (bracket (transverse z y)^L)⁻¹ * (bracket (K⁻¹ • y)^L)⁻¹)
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hint
    (ae_of_all _ fun t => he K hK y z hz' t T (hT t))) (by positivity)).trans ?_
  rw [integral_const_mul,lineWeight_integral _ hz',Real.rpow_neg hp.le,Real.rpow_neg hX.le,
    Real.rpow_neg hY.le,Real.rpow_natCast,Real.rpow_natCast,show K ^ (4:ℝ) = K ^ (4:ℕ) by norm_cast]
  have hi : ‖z‖⁻¹ ≤ K⁻¹ := (inv_le_inv₀ hz' hp).mpr hz
  calc
    _ ≤ (K⁻¹)^3 * (C * (bracket (transverse z y)^L)⁻¹ *
        (bracket (K⁻¹ • y)^L)⁻¹ * (K⁻¹ * (lineConst + 1))) := by gcongr; linarith
    _ = _ := by rw [← inv_pow]; ring

/-- All ordinary phase derivatives obey the anisotropic estimate. -/
theorem average_bound (hH : Shell H) (j L : ℕ) :
    ∃ C > (0:ℝ), ∀ K ≥ (1:ℝ), ∀ y z, ‖iteratedFDeriv ℝ j (average H K) (y,z)‖ ≤
      C * K^(-4:ℝ) * bracket (transverse z y)^(-(L:ℝ)) * bracket (K⁻¹ • y)^(-(L:ℝ)) := by
  obtain ⟨C,hC,he⟩ := average_estimate (E := Phase) H hH j L
  refine ⟨C,hC,fun K hK y z => ?_⟩
  have h := he K hK y z (ContinuousLinearMap.id ℝ Phase) (by
    intro t
    rw [ContinuousLinearMap.comp_id]
    exact (norm_shear hK t).trans (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_right (norm_nonneg _))))
  simpa only [ContinuousLinearMap.id_apply,iteratedFDeriv_comp_add_left,add_zero] using h

/-- Differentiation under simultaneous linear changes and velocity shifts
preserves the uniform shell estimate. -/
theorem average_joint_bound (hH : Shell H) (j L : ℕ) :
    ∃ C > (0:ℝ), ∀ K ≥ (1:ℝ), ∀ y z,
      ‖iteratedFDeriv ℝ j (fun u : (Vel →L[ℝ] Vel) × Vel =>
        average H K (y + u.1 y, z + u.1 z + u.2)) 0‖ ≤
      C * K^(-4:ℝ) * bracket (transverse z y)^(-(L:ℝ)) * bracket (K⁻¹ • y)^(-(L:ℝ)) := by
  obtain ⟨C,hC,he⟩ := average_estimate (E := (Vel →L[ℝ] Vel) × Vel) H hH j L
  refine ⟨C,hC,fun K hK y z => ?_⟩
  simp only [add_assoc z]
  exact he K hK y z (joint y z) (joint_norm hK y z)

end BoltzmannBlowup.Fluid.JointLift
