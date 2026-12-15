module

public import BoltzmannBlowup.Torus.Fourier.FreeScale

/-!
# The free coefficients in the moving frame (§4.1, `eq:initfour`)

The first steps towards the free decay (4.4): explicit coefficients and integration by parts.


* `fourierFree_xCoeff_free`: the spatial coefficients of the free transport of (1.2), `eq:data`,
  with unit amplitude are `amp(π²|k|², v) e^{2πiτ k·v}`.
* `fourierFree_psi_free`: hence the moving-frame coefficient
  `ψ_k(t,ζ) = φ_k(t, ζ + τK_k)` is the (unnormalised) velocity Fourier
  transform `∫ e^{-iζ·v} amp(π²|k|², v) dv`, independent of `t`.
* `fourierFree_fourier_decay`: six integrations by parts,
  `|ζ|⁶ |∫ e^{-iζ·v} F(v) dv| ≤ ∫ |D⁶F|`.
* `fourierFree_integral_scale`: `∫ (R + |v|)^{-m} dv = R^{3-m} ∫ (1 + |u|)^{-m} du`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Nat RealInnerProductSpace Real FourierTransform ContDiff

namespace BoltzmannBlowup.Torus

/-- The spatial Fourier coefficients of the free transport of (1.2) with
unit amplitude: `amp(π²|k|², v) e^{2πi k·τv}`. -/
theorem fourierFree_xCoeff_free (t : ℝ) (k : Lattice) (v : Vel) :
    xCoeff (free 1 t) k v = ((amp (π ^ 2 * ‖lat k‖ ^ 2) v : ℝ) : ℂ) *
      Complex.exp ((2 * π * ⟪lat k, τ t • v⟫ : ℝ) * Complex.I) := by
  set w : Vel := τ t • v with hw
  set f : Vel → ℂ := fun y => Complex.exp (-(2 * π * ⟪lat k, y⟫ : ℝ) * Complex.I) *
    ((B v * Real.exp (-(A v * ‖y + w‖ ^ 2)) : ℝ) : ℂ) with hfdef
  have hA := A_pos v
  have hfc : Continuous f := by
    simp only [hfdef]; fun_prop
  have hgi : Integrable fun y : Vel => B v * Real.exp (-(A v * ‖y + w‖ ^ 2)) := by
    have hI := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Vel) hA
    have h0 : Integrable fun z : Vel => Real.exp (-A v * ‖z‖ ^ 2) := by
      apply Integrable.of_integral_ne_zero
      rw [hI]; positivity
    have h := h0.comp_add_right w
    refine (h.const_mul (B v)).congr (ae_of_all _ fun y => ?_)
    simp [neg_mul]
  have hfi : Integrable f := by
    refine hgi.norm.mono' hfc.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [hfdef, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real]
  have e1 : ∀ x : Vel, Complex.exp (-(2 * π * ⟪lat k, x⟫ : ℝ) * Complex.I) *
      (free 1 t x v : ℂ) = ∑' j : Lattice, f (x - lat j) := by
    intro x
    unfold free datum
    rw [Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    simp only [hfdef, cexp_lat_sub]
    rw [show x - t • v + v - lat j = x - lat j + w by rw [hw, τ, sub_smul, one_smul]; abel]
    push_cast; ring
  unfold xCoeff
  simp_rw [e1]
  rw [integral_cell_unfold hfc.measurable hfi, ← integral_sub_right_eq_self f w]
  have e2 : ∀ z : Vel, f (z - w) = (Complex.exp ((2 * π * ⟪lat k, w⟫ : ℝ) * Complex.I) *
      ((B v : ℝ) : ℂ)) * (Complex.exp (-(2 * π * ⟪lat k, z⟫ : ℝ) * Complex.I) *
        (Real.exp (-(A v * ‖z‖ ^ 2)) : ℂ)) := by
    intro z
    simp only [hfdef, sub_add_cancel, inner_sub_right]
    have : -((2 * π * (⟪lat k, z⟫ - ⟪lat k, w⟫) : ℝ) : ℂ) * Complex.I =
        ((2 * π * ⟪lat k, w⟫ : ℝ) : ℂ) * Complex.I +
          -((2 * π * ⟪lat k, z⟫ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_add]
    push_cast
    ring
  simp_rw [e2]
  rw [integral_const_mul, integral_cexp_gauss hA]
  unfold amp
  push_cast
  ring

/-- The moving-frame coefficient of the free solution with unit amplitude is
the velocity Fourier transform of the amplitude, independently of `t`. -/
theorem fourierFree_psi_free (k : Lattice) (t : ℝ) (ζ : Vel) :
    psi (free 1) k t ζ = ∫ v, Complex.exp (-((⟪ζ, v⟫ : ℝ) : ℂ) * Complex.I) *
      ((amp (π ^ 2 * ‖lat k‖ ^ 2) v : ℝ) : ℂ) := by
  unfold psi phi
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [fourierFree_xCoeff_free]
  rw [mul_left_comm, ← Complex.exp_add, mul_comm]
  congr 2
  rw [Kf, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right]
  push_cast
  ring

/-- Six integrations by parts: `|ζ|⁶ |∫ e^{-iζ·v} F(v) dv| ≤ ∫ |D⁶F|`. -/
theorem fourierFree_fourier_decay {F : Vel → ℂ} (hF : ContDiff ℝ ∞ F)
    (hi : ∀ m : ℕ, m ≤ 6 → Integrable (iteratedFDeriv ℝ m F)) (ζ : Vel) :
    ‖ζ‖ ^ 6 * ‖∫ v, Complex.exp (-((⟪ζ, v⟫ : ℝ) : ℂ) * Complex.I) * F v‖ ≤
      ∫ v, ‖iteratedFDeriv ℝ 6 F v‖ := by
  set w : Vel := (2 * π)⁻¹ • ζ with hw
  have hπ : 0 < 2 * π := by positivity
  have hI : ∫ v, Complex.exp (-((⟪ζ, v⟫ : ℝ) : ℂ) * Complex.I) * F v = 𝓕 F w := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    beta_reduce
    rw [smul_eq_mul, hw, inner_smul_right, real_inner_comm]
    congr 3
    field_simp
    push_cast
    rfl
  have hζ : ‖ζ‖ = 2 * π * ‖w‖ := by
    rw [hw, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hπ).le]; field_simp
  have hJ : 0 ≤ ∫ v, ‖iteratedFDeriv ℝ 6 F v‖ := integral_nonneg fun _ => norm_nonneg _
  rw [hI, hζ]
  rcases eq_or_ne w 0 with h0 | h0
  · rw [h0, norm_zero, mul_zero, zero_pow (by norm_num), zero_mul]; exact hJ
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr h0
  have hfd := Real.fourier_iteratedFDeriv (N := 6) (hF.of_le (by exact_mod_cast le_top))
    (fun n hn => hi n (by exact_mod_cast hn)) (n := 6) le_rfl
  have h1 := Real.norm_fourier_le_integral_norm (iteratedFDeriv ℝ 6 F) w
  rw [hfd] at h1
  have h2 := (VectorFourier.fourierPowSMulRight (-innerSL ℝ) (𝓕 F) w 6).le_opNorm (fun _ => w)
  rw [VectorFourier.fourierPowSMulRight_apply] at h2
  simp only [neg_apply,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_smul, norm_pow, norm_neg,
    norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs] at h2
  rw [abs_of_pos Real.pi_pos] at h2
  have hin : |(innerSL ℝ w) w| = ‖w‖ ^ 2 := by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, abs_of_nonneg (by positivity)]
  rw [hin] at h2
  have h3 : ‖w‖ ^ 6 * ((2 * π * ‖w‖) ^ 6 * ‖𝓕 F w‖) ≤
      ‖w‖ ^ 6 * ∫ v, ‖iteratedFDeriv ℝ 6 F v‖ := by
    calc ‖w‖ ^ 6 * ((2 * π * ‖w‖) ^ 6 * ‖𝓕 F w‖)
        = (2 * π) ^ 6 * ((‖w‖ ^ 2) ^ 6 * ‖𝓕 F w‖) := by ring
      _ ≤ ‖VectorFourier.fourierPowSMulRight (-innerSL ℝ) (𝓕 F) w 6‖ * ‖w‖ ^ 6 := h2
      _ ≤ (∫ v, ‖iteratedFDeriv ℝ 6 F v‖) * ‖w‖ ^ 6 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_left h3 (by positivity)

/-- `∫ (R + |v|)^{-m} dv = R³ R^{-m} ∫ (1 + |u|)^{-m} du` for `m > 3`, with
integrability. -/
theorem fourierFree_integral_scale {R : ℝ} (hR : 0 < R) {m : ℕ} (hm : 3 < m) :
    Integrable (fun v : Vel => ((R + ‖v‖) ^ m)⁻¹) ∧
      ∫ v : Vel, ((R + ‖v‖) ^ m)⁻¹ = R ^ 3 * (R ^ m)⁻¹ * ∫ u : Vel, ((1 + ‖u‖) ^ m)⁻¹ := by
  have hJ : Integrable (fun u : Vel => ((1 + ‖u‖) ^ m)⁻¹) := by
    have := integrable_one_add_norm (E := Vel) (μ := volume) (r := m)
      (by simp; exact_mod_cast hm)
    refine this.congr (ae_of_all _ fun u => ?_)
    simp only
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have e : ∀ v : Vel, ((R + ‖v‖) ^ m)⁻¹ = (R ^ m)⁻¹ * ((1 + ‖R⁻¹ • v‖) ^ m)⁻¹ := by
    intro v
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le, ← mul_inv, ← mul_pow]
    congr 2
    field_simp
  have e' : ∀ u : Vel, ((R + ‖R • u‖) ^ m)⁻¹ = (R ^ m)⁻¹ * ((1 + ‖u‖) ^ m)⁻¹ := by
    intro u
    rw [norm_smul, Real.norm_of_nonneg hR.le, ← mul_inv, ← mul_pow]
    congr 2
    ring
  refine ⟨?_, ?_⟩
  · simp_rw [e]
    exact (hJ.comp_smul (inv_ne_zero hR.ne')).const_mul _
  · have h := Measure.integral_comp_smul (volume : Measure Vel)
      (fun v : Vel => ((R + ‖v‖) ^ m)⁻¹) R
    rw [show Module.finrank ℝ Vel = 3 by simp, abs_of_pos (by positivity), smul_eq_mul] at h
    simp_rw [e'] at h
    rw [integral_const_mul] at h
    have hR3 : 0 < R ^ 3 := by positivity
    calc ∫ v : Vel, ((R + ‖v‖) ^ m)⁻¹ = R ^ 3 * ((R ^ 3)⁻¹ * ∫ v : Vel, ((R + ‖v‖) ^ m)⁻¹) := by
          field_simp
      _ = _ := by rw [← h]; ring

end BoltzmannBlowup.Torus
