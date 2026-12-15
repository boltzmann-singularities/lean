module

public import BoltzmannBlowup.Fluid.Lift.Geometry

/-!
# Anisotropic decay of the lift

The estimates `average_bound` and `average_joint_bound` prove
`eq:liftdecay` in §3, `sec:inverse`. The physical time integral gains
one inverse speed. The estimates hold after arbitrary simultaneous
linear changes of the variables and velocity shifts differentiated at
the identity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.Lift

private theorem extract_weights {S R D U V W X Y C C' : ℝ} {j L : ℕ}
    (hS : 0 < S) (hR : 0 < R) (hD : 0 ≤ D) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hW : 0 < W) (hX : 0 < X) (hY : 0 < Y)
    (hd : D ≤ R*S) (hw : W ≤ R) (hx : X ≤ R) (hy : Y ≤ R*S)
    (hu : S^(j+L) * U ≤ C) (hv : R^(j+2*L+2) * V ≤ C') :
    U * (V * D^j) ≤ C * C' * (X^L)⁻¹ * (Y^L)⁻¹ * (W^2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ ≤ U * (V * (R*S)^j) * R^2 * (R*S)^L * R^L := by gcongr
    _ = S^(j+L) * U * (R^(j+2*L+2) * V) := by
      rw [pow_add S, pow_add R (j+2*L), pow_add R j, Nat.mul_comm 2, pow_mul, mul_pow, mul_pow]
      ring
    _ ≤ C * C' := mul_le_mul hu hv (by positivity) ((by positivity : 0 ≤ S^(j+L) * U).trans hu)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (φ : 𝓢(ℝ,ℝ)) (H : 𝓢(Phase,ℝ))

private theorem term_estimate (j L : ℕ) :
    ∃ C > (0:ℝ), ∀ K ≥ (1:ℝ), ∀ y z, 0 < ‖z‖ → ∀ t, ∀ T : E →L[ℝ] Phase,
      ‖(shear K t).comp T‖ ≤ (1 + ‖shear K t (y,z)‖) * (1 + ‖t‖) →
      ‖iteratedFDeriv ℝ j (fun u => term φ H K t ((y,z) + T u)) 0‖ ≤
        C * (bracket (transverse z y)^L)⁻¹ * (bracket (K⁻¹ • y)^L)⁻¹ *
          lineWeight (longitudinal z y) ‖z‖ t := by
  obtain ⟨C, hC, hφ⟩ := rapid φ (j+L) 0
  obtain ⟨C', hC', hH⟩ := rapid H (j+2*L+2) j
  simp only [norm_iteratedFDeriv_zero] at hφ
  refine ⟨C*C', by positivity, fun K hK y z hz t T hT => ?_⟩
  have h := term_deriv φ H K t (y,z) T 0 j
  rw [map_zero, add_zero] at h
  refine h.trans (extract_weights (by positivity) (by positivity) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (by positivity) (bracket_pos _) (bracket_pos _)
    hT ?_ (transverse_weight_le hz y K t) (scaled_weight_le hK y z t)
    (hφ t) (hH _))
  exact add_le_add le_rfl ((longitudinal_le hz y t).trans (norm_fst_le (shear K t (y,z))))

private theorem shell_of_deriv {K : ℝ} (hK : 1 ≤ K) (hH : Shell H)
    (y z : Vel) (T : E →L[ℝ] Phase) (j : ℕ)
    (h : iteratedFDeriv ℝ j (fun u => average φ H K ((y,z) + T u)) 0 ≠ 0) : K ≤ ‖z‖ := by
  let f := fun u => average φ H K ((y,z) + T u)
  have hs : tsupport f ⊆ {u | K ≤ ‖((y,z) + T u).2‖} := by
    refine closure_minimal (fun u hu => (average_support φ H hH hK _ hu).1)
      (isClosed_le continuous_const (by fun_prop))
  have hz : (0 : E) ∈ tsupport f := support_iteratedFDeriv_subset j (Function.mem_support.mpr h)
  simpa using hs hz

/-- The common estimate for perturbations whose cost is absorbed by the Schwartz factors. -/
theorem average_estimate (hH : Shell H) (j L : ℕ) :
    ∃ C > (0:ℝ), ∀ K ≥ (1:ℝ), ∀ y z, ∀ T : E →L[ℝ] Phase,
      (∀ t, ‖(shear K t).comp T‖ ≤ (1 + ‖shear K t (y,z)‖) * (1 + ‖t‖)) →
      ‖iteratedFDeriv ℝ j (fun u => average φ H K ((y,z) + T u)) 0‖ ≤
        C * K^(-4:ℝ) * bracket (transverse z y)^(-(L:ℝ)) * bracket (K⁻¹ • y)^(-(L:ℝ)) := by
  obtain ⟨C, hC, he⟩ := term_estimate (E := E) φ H j L
  have hc := lineConst_nonneg
  refine ⟨C * (lineConst + 1), by positivity, fun K hK y z T hT => ?_⟩
  have hp := zero_lt_one.trans_le hK
  have hX := bracket_pos (transverse z y)
  have hY := bracket_pos (K⁻¹ • y)
  by_cases h : iteratedFDeriv ℝ j (fun u => average φ H K ((y,z) + T u)) 0 = 0
  · rw [h, norm_zero]; positivity
  have hz := shell_of_deriv φ H hK hH y z T j h
  have hz' := hp.trans_le hz
  rw [average_deriv φ H hK, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (K⁻¹)^3)]
  have hint := (lineWeight_integrable (longitudinal z y) hz').const_mul
    (C * (bracket (transverse z y)^L)⁻¹ * (bracket (K⁻¹ • y)^L)⁻¹)
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hint
    (ae_of_all _ fun t => he K hK y z hz' t T (hT t))) (by positivity)).trans ?_
  rw [integral_const_mul, lineWeight_integral _ hz', Real.rpow_neg hp.le, Real.rpow_neg hX.le,
    Real.rpow_neg hY.le, Real.rpow_natCast, Real.rpow_natCast, show K ^ (4:ℝ) = K ^ (4:ℕ) by norm_cast]
  have hi : ‖z‖⁻¹ ≤ K⁻¹ := (inv_le_inv₀ hz' hp).mpr hz
  calc
    _ ≤ (K⁻¹)^3 * (C * (bracket (transverse z y)^L)⁻¹ *
        (bracket (K⁻¹ • y)^L)⁻¹ * (K⁻¹ * (lineConst + 1))) := by gcongr; linarith
    _ = _ := by rw [← inv_pow]; ring

/-- Ordinary phase derivatives have uniform anisotropic bounds. -/
theorem average_bound (hH : Shell H) (j L : ℕ) :
    ∃ C > (0:ℝ), ∀ K ≥ (1:ℝ), ∀ y z, ‖iteratedFDeriv ℝ j (average φ H K) (y,z)‖ ≤
      C * K^(-4:ℝ) * bracket (transverse z y)^(-(L:ℝ)) * bracket (K⁻¹ • y)^(-(L:ℝ)) := by
  obtain ⟨C, hC, he⟩ := average_estimate (E := Phase) φ H hH j L
  refine ⟨C, hC, fun K hK y z => ?_⟩
  have h := he K hK y z (ContinuousLinearMap.id ℝ Phase) (by
    intro t
    rw [ContinuousLinearMap.comp_id]
    exact (norm_shear hK t).trans (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_right (norm_nonneg _))))
  simpa only [ContinuousLinearMap.id_apply, iteratedFDeriv_comp_add_left, add_zero] using h

/-- Joint linear perturbations and velocity shifts preserve the ordinary decay estimates. -/
theorem average_joint_bound (hH : Shell H) (j L : ℕ) :
    ∃ C > (0:ℝ), ∀ K ≥ (1:ℝ), ∀ y z,
      ‖iteratedFDeriv ℝ j (fun u : (Vel →L[ℝ] Vel) × Vel =>
        average φ H K (y + u.1 y, z + u.1 z + u.2)) 0‖ ≤
      C * K^(-4:ℝ) * bracket (transverse z y)^(-(L:ℝ)) * bracket (K⁻¹ • y)^(-(L:ℝ)) := by
  obtain ⟨C, hC, he⟩ := average_estimate (E := (Vel →L[ℝ] Vel) × Vel) φ H hH j L
  refine ⟨C, hC, fun K hK y z => ?_⟩
  simp only [add_assoc z]
  exact he K hK y z (joint y z) (joint_norm hK y z)

end BoltzmannBlowup.Fluid.Lift
