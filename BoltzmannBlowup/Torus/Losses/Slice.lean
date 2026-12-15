module

public import BoltzmannBlowup.Torus.Fourier.FreeCoeff
public import BoltzmannBlowup.Torus.Fourier.Free
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The slice bound

This file proves `eq:slice` (4.8): `Re J_j(1,v) ≥ c d_j` for `|v| ≤ 1` and
`|j|` large (`lossSlice_main`), where
`J_j(1,v) = ∫₀¹ e^{-iτ(s)K_j·v} φ^fr_j(s,0) ds`.

With `F_j = amp(π²|j|², ·)` (radial, positive) and
`G_j(r) = ∫ F_j(w) cos(r K_j·(w-v)) dw` we have `Re J_j(1,v) = ∫₀¹ G_j`
(`lossSlice_J_re`). In place of one-dimensional Fourier inversion we use a
Gaussian regularisation.

* `lossSlice_gauss_G`:
  `∫_ℝ G_j(r) e^{-εr²} dr = (π/ε)^{1/2} ∫ F_j(w) e^{-(K_j·(w-v))²/(4ε)} dw`,
  by Fubini and the Gaussian Fourier transform.
* `lossSlice_trunc`: by the decay `|G_j(r)| ≲ b_j ⟨R_j K_j r⟩^{-2}`
  (`free_decay`), the difference between `∫₀¹ G_j` and `∫₀^∞ G_j e^{-εr²}` is
  `O((1+ε) b_j / (R_j|K_j|)²)`.
* `lossSlice_plane_lower`: with `ε = |K_j|²/4` the weight
  `e^{-(K̂_j·(w-v))²}` localises to a slab of unit width around the plane
  `K_j·(w-v) = 0`. On the part `|w| ≍ R_j` of this slab, of volume `≍ R_j²`,
  we have `F_j ≳ R_j^{-3} b_j` (`lossSlice_amp_lower`).

Hence `Re J_j(1,v) ≥ c b_j/(R_j n_j) - C b_j / R_j² = (c - C n_j/R_j) d_j`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace Real

namespace BoltzmannBlowup.Torus

/-! ### Elementary tools -/

/-- The Gaussian cosine integral `∫ cos(xθ) e^{-εx²} dx = (π/ε)^{1/2} e^{-θ²/(4ε)}`. -/
private theorem lossSlice_gauss_cos {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    ∫ x : ℝ, Real.cos (x * θ) * Real.exp (-(ε * x ^ 2)) =
      (π / ε) ^ (1 / 2 : ℝ) * Real.exp (-(θ ^ 2 / (4 * ε))) := by
  have hb : 0 < (ε : ℂ).re := by simpa using hε
  have h := fourierIntegral_gaussian hb (θ : ℂ)
  have hint : Integrable (fun x : ℝ =>
      Complex.exp (Complex.I * θ * x) * Complex.exp (-(ε : ℂ) * x ^ 2)) := by
    refine (integrable_cexp_quadratic hb (Complex.I * θ) 0).congr (ae_of_all _ fun x => ?_)
    simp only [add_zero]; rw [← Complex.exp_add]; ring_nf
  have hre := congrArg Complex.re h
  have e1 := integral_re hint
  simp only [RCLike.re_to_complex] at e1
  rw [← e1] at hre
  have e2 : ((π : ℂ) / ε) ^ (1 / 2 : ℂ) * Complex.exp (-(θ : ℂ) ^ 2 / (4 * ε)) =
      (((π / ε) ^ (1 / 2 : ℝ) * Real.exp (-(θ ^ 2 / (4 * ε))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (by positivity), Complex.ofReal_exp]
    push_cast; ring_nf
  rw [e2, Complex.ofReal_re] at hre
  rw [← hre]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [show Complex.exp (-(ε : ℂ) * x ^ 2) = ((Real.exp (-(ε * x ^ 2)) : ℝ) : ℂ) by
      push_cast; ring_nf, Complex.re_mul_ofReal,
    show Complex.I * θ * x = ((x * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- The box `[-1,1] × [ρ,2ρ]²` has volume `2ρ²`. -/
private theorem lossSlice_box_volume {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume {y : Vel | y 0 ∈ Icc (-1 : ℝ) 1 ∧ y 1 ∈ Icc ρ (2 * ρ) ∧ y 2 ∈ Icc ρ (2 * ρ)} =
      ENNReal.ofReal (2 * ρ ^ 2) := by
  have hS : {y : Vel | y 0 ∈ Icc (-1 : ℝ) 1 ∧ y 1 ∈ Icc ρ (2 * ρ) ∧ y 2 ∈ Icc ρ (2 * ρ)} =
      WithLp.ofLp ⁻¹' (Icc (![-1, ρ, ρ] : Fin 3 → ℝ) ![1, 2 * ρ, 2 * ρ]) := by
    ext y
    simp only [mem_preimage, mem_Icc, Pi.le_def, Fin.forall_fin_succ]
    simp
    tauto
  rw [hS, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi, Fin.prod_univ_three]
  simp
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by nlinarith),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- A rotation taking the first coordinate axis to a given unit vector `u`. -/
private theorem lossSlice_rotation {u : Vel} (hu : ‖u‖ = 1) :
    ∃ Q : Vel ≃ₗᵢ[ℝ] Vel, ∀ y : Vel, ⟪u, Q y⟫ = y 0 := by
  set e : Vel := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  refine ⟨Submodule.reflection (Submodule.span ℝ {e - u})ᗮ, fun y => ?_⟩
  have h1 : Submodule.reflection (Submodule.span ℝ {e - u})ᗮ e = u := Submodule.reflection_sub (by rw [he, hu])
  have h2 := LinearIsometryEquiv.inner_map_map (Submodule.reflection (Submodule.span ℝ {e - u})ᗮ) e y
  rw [h1] at h2
  rw [h2]
  simp [e, EuclideanSpace.inner_single_left]

/-! ### The amplitude on the shell `|w| ≍ R_j` -/

/-- `B(V) = V^{-3} log(e+V)^{-9/10}`. -/
private theorem lossSlice_B_eq (v : Vel) : B v = (bracket v ^ (3 : ℝ) *
      Real.log (Real.exp 1 + bracket v) ^ (9 / 10 : ℝ))⁻¹ := by
  rw [B, profile, one_div]; norm_num [degree, Kernel.constant, κ]

/-- On the shell `2R_j² ≤ |w|² ≤ 1 + 8R_j²` the amplitude satisfies
`F_j(w) ≥ c₀ b_j R_j^{-3}`. -/
private theorem lossSlice_amp_lower {j : Lattice} (hR : 1 ≤ Rk j) {w : Vel}
    (h1 : 2 * Rk j ^ 2 ≤ ‖w‖ ^ 2) (h2 : ‖w‖ ^ 2 ≤ 1 + 8 * Rk j ^ 2) :
    Real.exp (-(2 * π ^ 2)) / 233280 * (bk j / Rk j ^ 3) ≤ amp (π ^ 2 * ‖lat j‖ ^ 2) w := by
  have hn1 := one_le_nk j
  have hL1 := one_lt_Lk j
  have hV0 := bracket_pos w
  have hV2 : bracket w ^ 2 = 1 + ‖w‖ ^ 2 := fourierFree_bracket_sq w
  have hnR : nk j ≤ 2 * Rk j := fourierFree_nk_le_two_Rk j
  have hRn : Rk j ≤ nk j ^ 2 := fourierFree_Rk_le_nk_sq j
  have hℓ1 : 1 ≤ Real.log (Real.exp 1 + bracket w) := fourierFree_one_le_logV w
  have hD := fourierFree_D_sq w
  have hn2 := fourierFree_nk_sq j
  have hj2 : nk j ^ 2 = 1 + ‖lat j‖ ^ 2 := fourierFree_bracket_sq (lat j)
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  set R := Rk j
  set n := nk j
  set L := Lk j with hLdef
  set V := bracket w
  set ℓ := Real.log (Real.exp 1 + V)
  have hR0 : 0 < R := by linarith
  have hVlo : R ≤ V := by nlinarith
  have hVhi : V ≤ 4 * R := by nlinarith
  -- `ℓ ≥ L/2`
  have hℓlo : L / 2 ≤ ℓ := by
    have a1 : Real.log (Real.exp 1 + n / 2) ≤ ℓ := Real.log_le_log (by positivity) (by linarith)
    have a2 : L ≤ Real.log ((Real.exp 1 + n / 2) ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_pow] at a2
    push_cast at a2
    linarith
  -- `ℓ ≤ 5L`
  have hℓhi : ℓ ≤ 5 * L := by
    have a1 : ℓ ≤ Real.log (4 * (Real.exp 1 + n) ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at a1
    have a2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    push_cast at a1
    have hLeq : Real.log (Real.exp 1 + n) = L := rfl
    linarith
  have hL0 : 0 < L := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  -- the bound for `B`
  have hB : (320 * R ^ 3 * L ^ (9 / 10 : ℝ))⁻¹ ≤ B w := by
    rw [lossSlice_B_eq]
    have hV3 : V ^ (3 : ℝ) = V ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have b1 : V ^ 3 ≤ 64 * R ^ 3 := by
      have := pow_le_pow_left₀ hV0.le hVhi 3
      nlinarith
    have b2 : ℓ ^ (9 / 10 : ℝ) ≤ 5 * L ^ (9 / 10 : ℝ) := by
      calc ℓ ^ (9 / 10 : ℝ) ≤ (5 * L) ^ (9 / 10 : ℝ) :=
            Real.rpow_le_rpow hℓ0.le hℓhi (by norm_num)
        _ = 5 ^ (9 / 10 : ℝ) * L ^ (9 / 10 : ℝ) := Real.mul_rpow (by norm_num) hL0.le
        _ ≤ 5 * L ^ (9 / 10 : ℝ) := by
            gcongr
            calc (5 : ℝ) ^ (9 / 10 : ℝ) ≤ 5 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 5 := Real.rpow_one 5
    rw [hV3]
    apply inv_anti₀ (by positivity)
    calc V ^ 3 * ℓ ^ (9 / 10 : ℝ) ≤ (64 * R ^ 3) * (5 * L ^ (9 / 10 : ℝ)) :=
          mul_le_mul b1 b2 (by positivity) (by positivity)
      _ = 320 * R ^ 3 * L ^ (9 / 10 : ℝ) := by ring
  -- bounds for `A`
  have hAeq : A w = 1 + V ^ (4 / 3 : ℝ) * ℓ ^ (1 / 12 : ℝ) := by rw [A, hD]
  have hAhi : A w ≤ 81 * n ^ 2 := by
    have c1 : V ^ (4 / 3 : ℝ) ≤ 16 * R ^ (4 / 3 : ℝ) := by
      calc V ^ (4 / 3 : ℝ) ≤ (4 * R) ^ (4 / 3 : ℝ) :=
            Real.rpow_le_rpow hV0.le hVhi (by norm_num)
        _ = 4 ^ (4 / 3 : ℝ) * R ^ (4 / 3 : ℝ) := Real.mul_rpow (by norm_num) hR0.le
        _ ≤ 16 * R ^ (4 / 3 : ℝ) := by
            gcongr
            calc (4 : ℝ) ^ (4 / 3 : ℝ) ≤ 4 ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 16 := by norm_num
    have c2 : ℓ ^ (1 / 12 : ℝ) ≤ 5 * L ^ (1 / 12 : ℝ) := by
      calc ℓ ^ (1 / 12 : ℝ) ≤ (5 * L) ^ (1 / 12 : ℝ) :=
            Real.rpow_le_rpow hℓ0.le hℓhi (by norm_num)
        _ = 5 ^ (1 / 12 : ℝ) * L ^ (1 / 12 : ℝ) := Real.mul_rpow (by norm_num) hL0.le
        _ ≤ 5 * L ^ (1 / 12 : ℝ) := by
            gcongr
            calc (5 : ℝ) ^ (1 / 12 : ℝ) ≤ 5 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 5 := Real.rpow_one 5
    have c3 : V ^ (4 / 3 : ℝ) * ℓ ^ (1 / 12 : ℝ) ≤ 80 * n ^ 2 := by
      rw [hn2]
      calc V ^ (4 / 3 : ℝ) * ℓ ^ (1 / 12 : ℝ)
          ≤ (16 * R ^ (4 / 3 : ℝ)) * (5 * L ^ (1 / 12 : ℝ)) :=
            mul_le_mul c1 c2 (by positivity) (by positivity)
        _ = 80 * (R ^ (4 / 3 : ℝ) * L ^ (1 / 12 : ℝ)) := by ring
    rw [hAeq]
    nlinarith
  have hAlo : n ^ 2 / 2 ≤ A w := by
    have c1 : R ^ (4 / 3 : ℝ) ≤ V ^ (4 / 3 : ℝ) := Real.rpow_le_rpow hR0.le hVlo (by norm_num)
    have c2 : L ^ (1 / 12 : ℝ) / 2 ≤ ℓ ^ (1 / 12 : ℝ) := by
      calc L ^ (1 / 12 : ℝ) / 2 ≤ L ^ (1 / 12 : ℝ) * (1 / 2) ^ (1 / 12 : ℝ) := by
            rw [div_eq_mul_inv]
            gcongr
            calc (2 : ℝ)⁻¹ = (1 / 2) ^ (1 : ℝ) := by norm_num
              _ ≤ (1 / 2) ^ (1 / 12 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        _ = (L / 2) ^ (1 / 12 : ℝ) := by
            rw [div_eq_mul_one_div L, Real.mul_rpow hL0.le (by norm_num)]
        _ ≤ ℓ ^ (1 / 12 : ℝ) := Real.rpow_le_rpow (by positivity) hℓlo (by norm_num)
    rw [hAeq, hn2]
    have : R ^ (4 / 3 : ℝ) * (L ^ (1 / 12 : ℝ) / 2) ≤ V ^ (4 / 3 : ℝ) * ℓ ^ (1 / 12 : ℝ) :=
      mul_le_mul c1 c2 (by positivity) (by positivity)
    nlinarith
  have hn0 : 0 < n := by linarith
  have hA0 : 0 < A w := A_pos w
  -- the factor `(π/A)^{3/2}`
  have hX : (729 * n ^ 3)⁻¹ ≤ (π / A w) ^ (3 / 2 : ℝ) := by
    set X := π / A w
    have hX0 : (81 * n ^ 2)⁻¹ ≤ X := by
      rw [inv_eq_one_div]
      calc 1 / (81 * n ^ 2) ≤ 1 / A w := one_div_le_one_div_of_le hA0 hAhi
        _ ≤ X := div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) hA0.le
    have hsq : (9 * n)⁻¹ ≤ Real.sqrt X := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      calc (9 * n)⁻¹ ^ 2 = (81 * n ^ 2)⁻¹ := by ring
        _ ≤ X := hX0
    have hXpos : 0 < X := lt_of_lt_of_le (by positivity) hX0
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hXpos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    calc (729 * n ^ 3)⁻¹ = (81 * n ^ 2)⁻¹ * (9 * n)⁻¹ := by ring
      _ ≤ X * Real.sqrt X := mul_le_mul hX0 hsq (by positivity) hXpos.le
  -- the exponential factor
  have hE : Real.exp (-(2 * π ^ 2)) ≤ Real.exp (-(π ^ 2 * ‖lat j‖ ^ 2 / A w)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff, div_le_iff₀ hA0]
    have : ‖lat j‖ ^ 2 ≤ n ^ 2 := by linarith
    have hπ : 0 ≤ π ^ 2 := by positivity
    nlinarith
  -- assemble
  have hprod : (320 * R ^ 3 * L ^ (9 / 10 : ℝ))⁻¹ * (729 * n ^ 3)⁻¹ * Real.exp (-(2 * π ^ 2)) ≤
      amp (π ^ 2 * ‖lat j‖ ^ 2) w := by
    unfold amp
    exact mul_le_mul (mul_le_mul hB hX (by positivity) (B_pos w).le) hE (by positivity)
      (by have := B_pos w; positivity)
  refine le_trans (le_of_eq ?_) hprod
  rw [bk, Real.rpow_neg hn0.le, Real.rpow_neg hL0.le,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have : 0 < L ^ (9 / 10 : ℝ) := by positivity
  field_simp
  ring


/-! ### The real part of `J` as a cosine integral -/

/-- The free amplitudes are positive. -/
private theorem lossSlice_amp_pos (lam : ℝ) (v : Vel) : 0 < amp lam v := by
  have := B_pos v; have := A_pos v; unfold amp; positivity

/-- The free amplitudes are integrable. -/
private theorem lossSlice_amp_integrable {lam : ℝ} (hlam : 0 ≤ lam) : Integrable (amp lam) := by
  refine (B_mul_A_rpow_integrable.const_mul (π ^ (3 / 2 : ℝ))).mono'
    (amp_contDiff lam).continuous.aestronglyMeasurable (ae_of_all _ fun v => ?_)
  have hA := A_pos v
  have hB := B_pos v
  rw [Real.norm_of_nonneg (lossSlice_amp_pos lam v).le]
  unfold amp
  rw [Real.div_rpow Real.pi_pos.le hA.le, Real.rpow_neg hA.le]
  have he : Real.exp (-(lam / A v)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by have := div_nonneg hlam hA.le; linarith)
  calc B v * (π ^ (3 / 2 : ℝ) / A v ^ (3 / 2 : ℝ)) * Real.exp (-(lam / A v))
      ≤ B v * (π ^ (3 / 2 : ℝ) / A v ^ (3 / 2 : ℝ)) * 1 := by gcongr
    _ = π ^ (3 / 2 : ℝ) * (B v * (A v ^ (3 / 2 : ℝ))⁻¹) := by ring

/-- `G_j(r) = ∫ F_j(w) cos(r K_j·(w-v)) dw`. -/
def lossSliceG (j : Lattice) (v : Vel) (r : ℝ) : ℝ :=
  ∫ w, amp (π ^ 2 * ‖lat j‖ ^ 2) w * Real.cos (r * ⟪Kf j, w - v⟫)

/-- The free coefficient along the ray `-rK_j`, independently of time. -/
private theorem lossSlice_psi_eq (j : Lattice) (t r : ℝ) :
    psi (free 1) j t (-(r • Kf j)) = ∫ w, Complex.exp (((r * ⟪Kf j, w⟫ : ℝ) : ℂ) * Complex.I) *
      ((amp (π ^ 2 * ‖lat j‖ ^ 2) w : ℝ) : ℂ) := by
  rw [fourierFree_psi_free]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [inner_neg_left, real_inner_smul_left]
  push_cast; ring_nf

/-- The integrand of `lossSlice_psi_eq` has norm `F_j(w)`. -/
private theorem lossSlice_norm_integrand (j : Lattice) (x : ℝ) (w : Vel) :
    ‖Complex.exp ((x : ℂ) * Complex.I) * ((amp (π ^ 2 * ‖lat j‖ ^ 2) w : ℝ) : ℂ)‖ =
      amp (π ^ 2 * ‖lat j‖ ^ 2) w := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (lossSlice_amp_pos _ _).le]

/-- The real part of `e^{-irK_j·v} φ^fr_j(t,-rK_j)` is `G_j(r)`. -/
private theorem lossSlice_re_eq (j : Lattice) (v : Vel) (t r : ℝ) :
    (Complex.exp (-((r * ⟪Kf j, v⟫ : ℝ) : ℂ) * Complex.I) * psi (free 1) j t (-(r • Kf j))).re =
      lossSliceG j v r := by
  have hc := (amp_contDiff (π ^ 2 * ‖lat j‖ ^ 2)).continuous
  have hint : Integrable fun w : Vel => Complex.exp (-((r * ⟪Kf j, v⟫ : ℝ) : ℂ) * Complex.I) *
      (Complex.exp (((r * ⟪Kf j, w⟫ : ℝ) : ℂ) * Complex.I) *
        ((amp (π ^ 2 * ‖lat j‖ ^ 2) w : ℝ) : ℂ)) := by
    refine (lossSlice_amp_integrable (lam := π ^ 2 * ‖lat j‖ ^ 2) (by positivity)).mono' ?_
      (ae_of_all _ fun w => ?_)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
        lossSlice_norm_integrand]
  rw [lossSlice_psi_eq, ← integral_const_mul]
  have := integral_re hint
  simp only [RCLike.re_to_complex] at this
  rw [← this, lossSliceG]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  rw [← mul_assoc, ← Complex.exp_add,
    show -((r * ⟪Kf j, v⟫ : ℝ) : ℂ) * Complex.I + ((r * ⟪Kf j, w⟫ : ℝ) : ℂ) * Complex.I =
      ((r * ⟪Kf j, w - v⟫ : ℝ) : ℂ) * Complex.I by rw [inner_sub_right]; push_cast; ring,
    Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, mul_comm]

/-- `r ↦ φ^fr_j(0,-rK_j)` is continuous. -/
private theorem lossSlice_psi_continuous (j : Lattice) :
    Continuous fun r : ℝ => psi (free 1) j 0 (-(r • Kf j)) := by
  simp_rw [lossSlice_psi_eq]
  have hc := (amp_contDiff (π ^ 2 * ‖lat j‖ ^ 2)).continuous
  refine continuous_of_dominated (bound := amp (π ^ 2 * ‖lat j‖ ^ 2)) (fun r => ?_)
    (fun r => ae_of_all _ fun w => ?_) (lossSlice_amp_integrable (lam := π ^ 2 * ‖lat j‖ ^ 2) (by positivity))
    (ae_of_all _ fun w => ?_)
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · exact (lossSlice_norm_integrand j _ w).le
  · fun_prop

/-- `G_j` is continuous. -/
private theorem lossSlice_G_continuous (j : Lattice) (v : Vel) : Continuous (lossSliceG j v) := by
  have : lossSliceG j v = fun r => (Complex.exp (-((r * ⟪Kf j, v⟫ : ℝ) : ℂ) * Complex.I) *
      psi (free 1) j 0 (-(r • Kf j))).re := funext fun r => (lossSlice_re_eq j v 0 r).symm
  rw [this]
  exact Complex.continuous_re.comp ((by fun_prop : Continuous fun r : ℝ =>
    Complex.exp (-((r * ⟪Kf j, v⟫ : ℝ) : ℂ) * Complex.I)).mul (lossSlice_psi_continuous j))

/-- `Re J_j(1,v) = ∫₀¹ G_j(r) dr`. -/
private theorem lossSlice_J_re (j : Lattice) (v : Vel) :
    (∫ s in Icc (0 : ℝ) 1, Complex.exp (-((τ s * ⟪Kf j, v⟫ : ℝ) : ℂ) * Complex.I) *
      coef (free 1) s j 0).re = ∫ r in Ioc (0 : ℝ) 1, lossSliceG j v r := by
  set H : ℝ → ℂ := fun r => Complex.exp (-((r * ⟪Kf j, v⟫ : ℝ) : ℂ) * Complex.I) *
    psi (free 1) j 0 (-(r • Kf j)) with hHdef
  have hH : Continuous H := (by fun_prop : Continuous fun r : ℝ =>
    Complex.exp (-((r * ⟪Kf j, v⟫ : ℝ) : ℂ) * Complex.I)).mul (lossSlice_psi_continuous j)
  have e1 : ∀ s, Complex.exp (-((τ s * ⟪Kf j, v⟫ : ℝ) : ℂ) * Complex.I) * coef (free 1) s j 0 =
      H (τ s) := by
    intro s
    simp only [hHdef]
    congr 1
    rw [coef, show phi (free 1 s) j 0 = psi (free 1) j s (-(τ s • Kf j)) by simp [psi],
      lossSlice_psi_eq, lossSlice_psi_eq]
  simp_rw [e1]
  have hint : Integrable (fun s => H (τ s)) (volume.restrict (Icc (0 : ℝ) 1)) :=
    (hH.comp (by unfold τ; fun_prop)).integrableOn_Icc
  have := integral_re hint
  simp only [RCLike.re_to_complex] at this
  rw [← this]
  simp only [hHdef, lossSlice_re_eq]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp only [τ]
  rw [intervalIntegral.integral_comp_sub_left (fun r => lossSliceG j v r) 1]
  norm_num

/-- The decay `|G_j(r)| ≤ C b_j (1 + (R_j r |K_j|)²)^{-1}`. -/
private theorem lossSlice_G_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : Lattice) (v : Vel) (r : ℝ),
    |lossSliceG j v r| ≤ C * bk j * (1 + (Rk j * r * ‖Kf j‖) ^ 2)⁻¹ := by
  obtain ⟨C, hC, hdec⟩ := free_decay
  refine ⟨C, hC, fun j v r => ?_⟩
  rw [← lossSlice_re_eq j v 0 r]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine (hdec j 0 ⟨le_rfl, by norm_num⟩ _).trans ?_
  rw [bracket_rpow_neg_six_eq_inv]
  have hb := bk_pos j
  have hn : ‖Rk j • -(r • Kf j)‖ ^ 2 = (Rk j * r * ‖Kf j‖) ^ 2 := by
    rw [norm_smul, norm_neg, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs, mul_pow, mul_pow]
    ring
  rw [hn]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply inv_anti₀ (by positivity)
  have h0 : 0 ≤ (Rk j * r * ‖Kf j‖) ^ 2 := sq_nonneg _
  nlinarith [sq_nonneg (1 + (Rk j * r * ‖Kf j‖) ^ 2)]

/-! ### Gaussian regularisation -/

/-- `∫_ℝ G_j(r) e^{-εr²} dr = (π/ε)^{1/2} ∫ F_j(w) e^{-(K_j·(w-v))²/(4ε)} dw`. -/
theorem lossSlice_gauss_G (j : Lattice) (v : Vel) {ε : ℝ} (hε : 0 < ε) :
    ∫ r : ℝ, lossSliceG j v r * Real.exp (-(ε * r ^ 2)) =
      (π / ε) ^ (1 / 2 : ℝ) * ∫ w, amp (π ^ 2 * ‖lat j‖ ^ 2) w *
        Real.exp (-(⟪Kf j, w - v⟫ ^ 2 / (4 * ε))) := by
  have hF := lossSlice_amp_integrable (lam := π ^ 2 * ‖lat j‖ ^ 2) (by positivity)
  have hFc := (amp_contDiff (π ^ 2 * ‖lat j‖ ^ 2)).continuous
  set f : ℝ → Vel → ℝ := fun r w => amp (π ^ 2 * ‖lat j‖ ^ 2) w *
    Real.cos (r * ⟪Kf j, w - v⟫) * Real.exp (-(ε * r ^ 2)) with hfdef
  have hf : Integrable (Function.uncurry f) (volume.prod volume) := by
    refine ((integrable_exp_neg_mul_sq hε).mul_prod hF).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact Continuous.aestronglyMeasurable (by simp only [hfdef]; fun_prop)
    · simp only [hfdef, Function.uncurry]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (lossSlice_amp_pos _ _),
        abs_of_pos (Real.exp_pos _), ← neg_mul]
      have h1 := Real.abs_cos_le_one (p.1 * ⟪Kf j, p.2 - v⟫)
      have h0 := lossSlice_amp_pos (π ^ 2 * ‖lat j‖ ^ 2) p.2
      have h2 := Real.exp_pos (-ε * p.1 ^ 2)
      calc amp (π ^ 2 * ‖lat j‖ ^ 2) p.2 * |Real.cos (p.1 * ⟪Kf j, p.2 - v⟫)| *
            Real.exp (-ε * p.1 ^ 2)
          ≤ amp (π ^ 2 * ‖lat j‖ ^ 2) p.2 * 1 * Real.exp (-ε * p.1 ^ 2) := by gcongr
        _ = Real.exp (-ε * p.1 ^ 2) * amp (π ^ 2 * ‖lat j‖ ^ 2) p.2 := by ring
  have e1 : ∀ r, lossSliceG j v r * Real.exp (-(ε * r ^ 2)) = ∫ w, f r w := by
    intro r; simp only [lossSliceG, hfdef]; rw [integral_mul_const]
  simp_rw [e1]
  rw [integral_integral_swap hf, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [hfdef]
  simp_rw [mul_assoc]
  rw [integral_const_mul, lossSlice_gauss_cos hε]
  ring

/-- `G_j` is even. -/
private theorem lossSlice_G_even (j : Lattice) (v : Vel) (r : ℝ) : lossSliceG j v (-r) = lossSliceG j v r := by
  simp only [lossSliceG, neg_mul, Real.cos_neg]

/-- `∫₀^∞ G_j e^{-εr²} = (1/2) ∫_ℝ G_j e^{-εr²}`. -/
private theorem lossSlice_half (j : Lattice) (v : Vel) (ε : ℝ) :
    ∫ r in Ioi (0 : ℝ), lossSliceG j v r * Real.exp (-(ε * r ^ 2)) =
      (1 / 2) * ∫ r : ℝ, lossSliceG j v r * Real.exp (-(ε * r ^ 2)) := by
  have h := integral_comp_abs (f := fun r => lossSliceG j v r * Real.exp (-(ε * r ^ 2)))
  have e : ∀ r : ℝ, lossSliceG j v |r| * Real.exp (-(ε * |r| ^ 2)) =
      lossSliceG j v r * Real.exp (-(ε * r ^ 2)) := by
    intro r
    rw [sq_abs]
    rcases abs_choice r with h | h <;> rw [h]
    rw [lossSlice_G_even]
  simp only [e] at h
  linarith

/-- Truncation: if `|G(r)| ≤ M (1 + (βr)²)^{-1}` with `β ≥ 1`, then
`∫₀¹ G ≥ ∫₀^∞ G e^{-εr²} - 2π(1+ε)M/β²`. -/
theorem lossSlice_trunc {G : ℝ → ℝ} (hG : Continuous G) {M β ε : ℝ} (hM : 0 ≤ M) (hβ : 1 ≤ β)
    (hε : 0 < ε) (hb : ∀ r, |G r| ≤ M * (1 + (β * r) ^ 2)⁻¹) :
    (∫ r in Ioi (0 : ℝ), G r * Real.exp (-(ε * r ^ 2))) - 2 * π * (1 + ε) * M / β ^ 2 ≤
      ∫ r in Ioc (0 : ℝ) 1, G r := by
  set c := 2 * (1 + ε) * M / β ^ 2 with hcdef
  have hβ0 : 0 < β := by linarith
  have hc : 0 ≤ c := by positivity
  have hbd : ∀ r, |G r| ≤ M * (1 + r ^ 2)⁻¹ := fun r => (hb r).trans (by
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) hM
    have : r ^ 2 ≤ (β * r) ^ 2 := by
      have h1 : 1 ≤ β ^ 2 := by nlinarith
      rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg r)]
    linarith)
  have hI : Integrable fun r : ℝ => M * (1 + r ^ 2)⁻¹ := integrable_inv_one_add_sq.const_mul M
  have hg : IntegrableOn (fun r => G r * Real.exp (-(ε * r ^ 2))) (Ioi 0) := by
    refine (hI.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun r => ?_)).integrableOn
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-(ε * r ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg r])
    calc |G r| * Real.exp (-(ε * r ^ 2)) ≤ |G r| * 1 := by gcongr
      _ ≤ M * (1 + r ^ 2)⁻¹ := by rw [mul_one]; exact hbd r
  set g := (Ioc (0 : ℝ) 1).indicator G with hgdef
  have hgi : IntegrableOn g (Ioi 0) := by
    refine (hI.mono' (hG.measurable.indicator measurableSet_Ioc).aestronglyMeasurable
      (ae_of_all _ fun r => ?_)).integrableOn
    simp only [Set.indicator]
    split_ifs
    · rw [Real.norm_eq_abs]; exact hbd r
    · simp only [norm_zero]; positivity
  have e1 : ∫ r in Ioc (0 : ℝ) 1, G r = ∫ r in Ioi (0 : ℝ), g r := by
    rw [hgdef, setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self]
  have hpt : ∀ r ∈ Ioi (0 : ℝ),
      ‖G r * Real.exp (-(ε * r ^ 2)) - g r‖ ≤ c * (1 + r ^ 2)⁻¹ := by
    intro r hr
    have hr0 : 0 < r := hr
    have hX : 0 ≤ (β * r) ^ 2 := sq_nonneg _
    have hβr : (β * r) ^ 2 = β ^ 2 * r ^ 2 := mul_pow _ _ _
    have hβ2 : 1 ≤ β ^ 2 := by nlinarith
    rw [Real.norm_eq_abs]
    by_cases hr1 : r ≤ 1
    · have hgr : g r = G r := Set.indicator_of_mem (show r ∈ Ioc (0 : ℝ) 1 from ⟨hr0, hr1⟩) G
      rw [hgr, show G r * Real.exp (-(ε * r ^ 2)) - G r =
        G r * (Real.exp (-(ε * r ^ 2)) - 1) by ring, abs_mul]
      have he1 : Real.exp (-(ε * r ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg r])
      have he2 := Real.add_one_le_exp (-(ε * r ^ 2))
      rw [abs_of_nonpos (show Real.exp (-(ε * r ^ 2)) - 1 ≤ 0 by linarith)]
      have hr2 : r ^ 2 ≤ 1 := by nlinarith
      calc |G r| * -(Real.exp (-(ε * r ^ 2)) - 1)
          ≤ M * (1 + (β * r) ^ 2)⁻¹ * (ε * r ^ 2) :=
            mul_le_mul (hb r) (by linarith) (by linarith) (by positivity)
        _ = M * ε * (r ^ 2 / (1 + (β * r) ^ 2)) := by ring
        _ ≤ M * ε * (1 / β ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM hε.le)
            rw [div_le_div_iff₀ (by positivity) (by positivity), hβr]
            nlinarith
        _ ≤ c * (1 + r ^ 2)⁻¹ := by
            rw [hcdef, div_eq_mul_inv, div_eq_mul_inv, one_mul]
            have hinv : 1 / 2 ≤ (1 + r ^ 2)⁻¹ := by
              rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)
            have hb2 : 0 ≤ (β ^ 2)⁻¹ := by positivity
            have h5 : 2 * (1 + ε) * M * (1 / 2) ≤ 2 * (1 + ε) * M * (1 + r ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_left hinv (by nlinarith)
            have : M * ε ≤ 2 * (1 + ε) * M * (1 + r ^ 2)⁻¹ := by linarith
            calc M * ε * (β ^ 2)⁻¹ ≤ 2 * (1 + ε) * M * (1 + r ^ 2)⁻¹ * (β ^ 2)⁻¹ :=
                  mul_le_mul_of_nonneg_right this hb2
              _ = 2 * (1 + ε) * M * (β ^ 2)⁻¹ * (1 + r ^ 2)⁻¹ := by ring
    · have hgr : g r = 0 := Set.indicator_of_notMem (show r ∉ Ioc (0 : ℝ) 1 from fun h => hr1 h.2) G
      push Not at hr1
      rw [hgr, sub_zero, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : Real.exp (-(ε * r ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg r])
      calc |G r| * Real.exp (-(ε * r ^ 2)) ≤ M * (1 + (β * r) ^ 2)⁻¹ * 1 :=
            mul_le_mul (hb r) h1 (by positivity) (by positivity)
        _ = M / (1 + β ^ 2 * r ^ 2) := by rw [hβr]; ring
        _ ≤ c * (1 + r ^ 2)⁻¹ := by
            rw [hcdef, div_mul_eq_mul_div, ← div_eq_mul_inv, div_div,
              div_le_div_iff₀ (by positivity) (by positivity)]
            have hr2 : 1 ≤ r ^ 2 := by nlinarith
            have hM' : M * (β ^ 2 * (1 + r ^ 2)) ≤ M * (2 * (β ^ 2 * r ^ 2)) :=
              mul_le_mul_of_nonneg_left (by nlinarith) hM
            have hM'' : M * (2 * (β ^ 2 * r ^ 2)) ≤ 2 * (1 + ε) * M * (1 + β ^ 2 * r ^ 2) := by
              nlinarith [mul_nonneg hM hε.le, mul_nonneg (mul_nonneg hM hε.le) (sq_nonneg (β * r))]
            linarith
  have h2 : ‖(∫ r in Ioi (0 : ℝ), G r * Real.exp (-(ε * r ^ 2))) - ∫ r in Ioi (0 : ℝ), g r‖ ≤
      ∫ r in Ioi (0 : ℝ), c * (1 + r ^ 2)⁻¹ := by
    rw [← integral_sub hg hgi]
    exact norm_integral_le_of_norm_le ((integrable_inv_one_add_sq.const_mul c).integrableOn)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hpt))
  have h3 : ∫ r in Ioi (0 : ℝ), c * (1 + r ^ 2)⁻¹ ≤ c * π := by
    rw [← integral_univ_inv_one_add_sq, ← integral_const_mul]
    exact setIntegral_le_integral (integrable_inv_one_add_sq.const_mul c)
      (Eventually.of_forall fun r => by simp only [Pi.zero_apply]; positivity)
  rw [e1]
  have h4 := (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ h2).trans h3)
  have : c * π = 2 * π * (1 + ε) * M / β ^ 2 := by rw [hcdef]; ring
  linarith

/-! ### The plane integral -/

/-- The slab integral `∫ F_j(w) e^{-(K̂_j·(w-v))²} dw ≥ 2 e^{-4} c₀ b_j / R_j` for
`|v| ≤ 1`: restrict to the rotated box `[-1,1] × [R_j, 2R_j]²`. -/
theorem lossSlice_plane_lower {j : Lattice} (hR : 1 ≤ Rk j) (hK : Kf j ≠ 0) {v : Vel}
    (hv : ‖v‖ ≤ 1) :
    2 * Real.exp (-4) * (Real.exp (-(2 * π ^ 2)) / 233280 * (bk j / Rk j ^ 3)) * Rk j ^ 2 ≤
      ∫ w, amp (π ^ 2 * ‖lat j‖ ^ 2) w * Real.exp (-(⟪Kf j, w - v⟫ ^ 2 / ‖Kf j‖ ^ 2)) := by
  set a := ‖Kf j‖ with hadef
  have ha : 0 < a := norm_pos_iff.2 hK
  set u : Vel := a⁻¹ • Kf j with hudef
  have hu : ‖u‖ = 1 := by
    rw [hudef, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ha, ← hadef,
      inv_mul_cancel₀ ha.ne']
  have hKu : Kf j = a • u := by rw [hudef, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  obtain ⟨Q, hQ⟩ := lossSlice_rotation hu
  set Box := {y : Vel | y 0 ∈ Icc (-1 : ℝ) 1 ∧ y 1 ∈ Icc (Rk j) (2 * Rk j) ∧
    y 2 ∈ Icc (Rk j) (2 * Rk j)} with hBoxdef
  have hc0 : Continuous fun y : Vel => y 0 := by fun_prop
  have hc1 : Continuous fun y : Vel => y 1 := by fun_prop
  have hc2 : Continuous fun y : Vel => y 2 := by fun_prop
  have hBox : MeasurableSet Box :=
    (measurableSet_Icc.preimage hc0.measurable).inter
      ((measurableSet_Icc.preimage hc1.measurable).inter
        (measurableSet_Icc.preimage hc2.measurable))
  set S := Q.symm ⁻¹' Box with hSdef
  have hS : MeasurableSet S := Q.symm.continuous.measurable hBox
  have hvol : volume S = ENNReal.ofReal (2 * Rk j ^ 2) := by
    rw [hSdef, Q.symm.measurePreserving.measure_preimage hBox.nullMeasurableSet,
      lossSlice_box_volume (by linarith)]
  set F := amp (π ^ 2 * ‖lat j‖ ^ 2) with hFdef
  set c₁ := Real.exp (-4) * (Real.exp (-(2 * π ^ 2)) / 233280 * (bk j / Rk j ^ 3)) with hc₁
  have hpt : ∀ w ∈ S, c₁ ≤ F w * Real.exp (-(⟪Kf j, w - v⟫ ^ 2 / a ^ 2)) := by
    intro w hw
    set y := Q.symm w with hy
    have hwy : w = Q y := by rw [hy, LinearIsometryEquiv.apply_symm_apply]
    obtain ⟨hy0, hy1, hy2⟩ := hw
    have hnorm : ‖w‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
      rw [hwy, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
    have hy0' : y 0 ^ 2 ≤ 1 := by
      have := hy0.1; have := hy0.2; nlinarith
    have hy1' : Rk j ^ 2 ≤ y 1 ^ 2 ∧ y 1 ^ 2 ≤ 4 * Rk j ^ 2 := by
      constructor <;> nlinarith [hy1.1, hy1.2]
    have hy2' : Rk j ^ 2 ≤ y 2 ^ 2 ∧ y 2 ^ 2 ≤ 4 * Rk j ^ 2 := by
      constructor <;> nlinarith [hy2.1, hy2.2]
    have hF := lossSlice_amp_lower hR (w := w) (by nlinarith [sq_nonneg (y 0)]) (by nlinarith)
    have hinner : ⟪Kf j, w - v⟫ ^ 2 / a ^ 2 = (y 0 - ⟪u, v⟫) ^ 2 := by
      rw [hKu, real_inner_smul_left, inner_sub_right, hwy, hQ]
      field_simp
    have huv : |⟪u, v⟫| ≤ 1 := by
      have := abs_real_inner_le_norm u v
      rw [hu, one_mul] at this
      linarith
    have hq : (y 0 - ⟪u, v⟫) ^ 2 ≤ 4 := by
      have h1 := abs_le.1 huv
      nlinarith [hy0.1, hy0.2]
    have hE : Real.exp (-4) ≤ Real.exp (-(⟪Kf j, w - v⟫ ^ 2 / a ^ 2)) := by
      rw [Real.exp_le_exp, hinner]; linarith
    rw [hc₁, mul_comm (Real.exp (-4))]
    exact mul_le_mul hF hE (Real.exp_pos _).le (lossSlice_amp_pos _ _).le
  have hint : Integrable fun w => F w * Real.exp (-(⟪Kf j, w - v⟫ ^ 2 / a ^ 2)) := by
    refine (lossSlice_amp_integrable (lam := π ^ 2 * ‖lat j‖ ^ 2) (by positivity)).mono'
      (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun w => ?_)
    · have := (amp_contDiff (π ^ 2 * ‖lat j‖ ^ 2)).continuous
      fun_prop
    · rw [Real.norm_of_nonneg (mul_nonneg (lossSlice_amp_pos _ _).le (Real.exp_pos _).le)]
      have h1 : Real.exp (-(⟪Kf j, w - v⟫ ^ 2 / a ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by have := div_nonneg (sq_nonneg ⟪Kf j, w - v⟫) (sq_nonneg a); linarith)
      calc F w * Real.exp (-(⟪Kf j, w - v⟫ ^ 2 / a ^ 2)) ≤ F w * 1 :=
            mul_le_mul_of_nonneg_left h1 (lossSlice_amp_pos _ _).le
        _ = F w := mul_one _
  have hvol' : volume.real S = 2 * Rk j ^ 2 := by
    rw [Measure.real, hvol, ENNReal.toReal_ofReal (by positivity)]
  calc 2 * Real.exp (-4) * (Real.exp (-(2 * π ^ 2)) / 233280 * (bk j / Rk j ^ 3)) * Rk j ^ 2
      = c₁ * volume.real S := by rw [hvol', hc₁]; ring
    _ ≤ ∫ w in S, F w * Real.exp (-(⟪Kf j, w - v⟫ ^ 2 / a ^ 2)) :=
        setIntegral_ge_of_const_le_real hS (by rw [hvol]; exact ENNReal.ofReal_ne_top) hpt
          hint.integrableOn
    _ ≤ ∫ w, F w * Real.exp (-(⟪Kf j, w - v⟫ ^ 2 / a ^ 2)) :=
        setIntegral_le_integral hint (Eventually.of_forall fun w => by
          simp only [Pi.zero_apply]
          exact mul_nonneg (lossSlice_amp_pos _ _).le (Real.exp_pos _).le)

/-! ### The slice bound -/

/-- `(n_j/R_j)^{16} ≤ 4/n_j`. -/
private theorem lossSlice_nR (j : Lattice) : (nk j / Rk j) ^ 16 ≤ 4 / nk j := by
  have hn1 := one_le_nk j
  have hn := nk_pos j
  have hL := Lk_pos j
  have hL4 := Lk_le j
  have hR16 : Rk j ^ 16 = nk j ^ 24 / Lk j := by
    unfold Rk
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (Lk j ^ _), ← Real.rpow_mul hn.le,
      ← Real.rpow_mul hL.le]
    norm_num
    rw [Real.rpow_neg_one, div_eq_mul_inv]
  rw [div_pow, hR16, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) hn]
  have h1 : nk j ^ 16 * Lk j * nk j ≤ nk j ^ 16 * (4 * nk j) * nk j := by gcongr
  have h2 : nk j ^ 18 ≤ nk j ^ 24 := pow_le_pow_right₀ hn1 (by norm_num)
  nlinarith

/-- The slice bound (4.8): `Re J_j(1,v) ≥ c d_j` for `|v| ≤ 1` and `|j|` large. -/
theorem lossSlice_main : ∃ c K₀ : ℝ, 0 < c ∧ ∀ j : Lattice, K₀ ≤ ‖lat j‖ → ∀ v : Vel, ‖v‖ ≤ 1 →
    c * dk j ≤ (∫ s in Icc (0 : ℝ) 1,
      Complex.exp (-((τ s * ⟪Kf j, v⟫ : ℝ) : ℂ) * Complex.I) * coef (free 1) s j 0).re := by
  obtain ⟨C, hC, hG⟩ := lossSlice_G_le
  set c₀ := Real.exp (-(2 * π ^ 2)) / 233280 with hc₀
  set c := Real.exp (-4) * c₀ / (2 * π) with hcdef
  have hc : 0 < c := by positivity
  set η := c / (π * (C + 1)) with hηdef
  have hη : 0 < η := by positivity
  refine ⟨c, max 2 (4 / η ^ 16), hc, fun j hj v hv => ?_⟩
  have hj2 : 2 ≤ ‖lat j‖ := (le_max_left _ _).trans hj
  have hjη : 4 / η ^ 16 ≤ ‖lat j‖ := (le_max_right _ _).trans hj
  have hnj : ‖lat j‖ ≤ nk j := by
    unfold nk bracket
    rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
    linarith
  have hn := nk_pos j
  have hR : 1 ≤ Rk j := by have := fourierFree_nk_le_two_Rk j; linarith
  have hR0 : 0 < Rk j := by linarith
  have hb := bk_pos j
  have hd := dk_pos j
  have hbd : bk j = Rk j * nk j * dk j := by unfold dk ck; field_simp
  set a := ‖Kf j‖ with hadef
  have ha : a = 2 * π * ‖lat j‖ := by
    rw [hadef, Kf, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha4 : 4 ≤ a ^ 2 := by
    have : 2 ≤ a := by rw [ha]; nlinarith [Real.pi_gt_three]
    nlinarith
  have han : a ≤ 2 * π * nk j := by rw [ha]; gcongr
  have hK : Kf j ≠ 0 := norm_pos_iff.1 ha0
  set ε := a ^ 2 / 4 with hεdef
  have hε : 0 < ε := by positivity
  set β := Rk j * a with hβdef
  have hβ : 1 ≤ β := by rw [hβdef]; nlinarith
  have hGb : ∀ r, |lossSliceG j v r| ≤ C * bk j * (1 + (β * r) ^ 2)⁻¹ := fun r => by
    have := hG j v r; rwa [show Rk j * r * a = β * r by rw [hβdef]; ring] at this
  have htr := lossSlice_trunc (lossSlice_G_continuous j v) (by positivity) hβ hε hGb
  rw [lossSlice_half, lossSlice_gauss_G j v hε, show 4 * ε = a ^ 2 by rw [hεdef]; ring] at htr
  have hpl := lossSlice_plane_lower hR hK hv
  rw [← hadef] at hpl
  set I := ∫ w, amp (π ^ 2 * ‖lat j‖ ^ 2) w * Real.exp (-(⟪Kf j, w - v⟫ ^ 2 / a ^ 2)) with hIdef
  rw [lossSlice_J_re]
  -- the main term
  have hsq : 2 / a ≤ (π / ε) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by positivity) (by positivity), hεdef, div_pow,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_gt_three, sq_nonneg a]
  have hI0 : 0 ≤ I := le_trans (by positivity) hpl
  have hMain : 2 * c * dk j ≤ 1 / 2 * ((π / ε) ^ (1 / 2 : ℝ) * I) := by
    have m1 : I / a ≤ 1 / 2 * ((π / ε) ^ (1 / 2 : ℝ) * I) := by
      have := mul_le_mul_of_nonneg_right hsq hI0
      rw [show I / a = 1 / 2 * (2 / a * I) by field_simp]
      linarith
    have m2 : 2 * Real.exp (-4) * (c₀ * (bk j / Rk j ^ 3)) * Rk j ^ 2 / a ≤ I / a :=
      div_le_div_of_nonneg_right hpl ha0.le
    have m3 : 2 * Real.exp (-4) * (c₀ * (bk j / Rk j ^ 3)) * Rk j ^ 2 / a =
        2 * Real.exp (-4) * c₀ * nk j * dk j / a := by
      rw [hbd]; field_simp
    have m4 : 2 * Real.exp (-4) * c₀ * nk j * dk j / (2 * π * nk j) ≤
        2 * Real.exp (-4) * c₀ * nk j * dk j / a :=
      div_le_div_of_nonneg_left (by positivity) ha0 han
    have m5 : 2 * c * dk j = 2 * Real.exp (-4) * c₀ * nk j * dk j / (2 * π * nk j) := by
      rw [hcdef]; field_simp
    linarith
  -- the error term
  have hnR : nk j / Rk j ≤ η := by
    have h1 : (nk j / Rk j) ^ 16 ≤ η ^ 16 := by
      refine (lossSlice_nR j).trans ?_
      rw [div_le_iff₀ hn]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < η ^ 16)).1 (hjη.trans hnj)
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) hη.le (by norm_num)).1 h1
  have hErr : 2 * π * (1 + ε) * (C * bk j) / β ^ 2 ≤ c * dk j := by
    have e1 : 2 * π * (1 + ε) * (C * bk j) / β ^ 2 =
        π * C * dk j * (nk j / Rk j) * (2 * (1 + ε) / a ^ 2) := by
      rw [hbd, hβdef]; field_simp
    have e2 : 2 * (1 + ε) / a ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity), hεdef]; linarith
    have e3 : π * C * η ≤ c := by
      rw [hηdef, mul_div_assoc', div_le_iff₀ (by positivity)]
      have : π * C * c ≤ π * (C + 1) * c := by gcongr; linarith
      linarith
    rw [e1]
    calc π * C * dk j * (nk j / Rk j) * (2 * (1 + ε) / a ^ 2)
        ≤ π * C * dk j * η * 1 := by gcongr
      _ = π * C * η * dk j := by ring
      _ ≤ c * dk j := by gcongr
  linarith

end BoltzmannBlowup.Torus
