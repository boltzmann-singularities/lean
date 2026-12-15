module

public import BoltzmannBlowup.Torus.Fourier.SignedClass
public import BoltzmannBlowup.Torus.Conservation.EntropyTransport
public import BoltzmannBlowup.Torus.Datum.Properties
public import BoltzmannBlowup.Torus.Construction.Iteration

/-!
# Free transport of phase coefficients and the collision term after time two

Tools for Bobylev's formula `eq:bob` (4.1) after time two (§5, `sec:global`).

* `localPhase_xCoeff_shift`, `localPhase_phi_shift`: for a measurable
  `ℤ³`-periodic phase function whose spatial slices are integrable on the
  cell, free transport over a time `c` multiplies the spatial coefficient by a
  character and shifts the velocity frequency by `c K_k`.
* `localPhase_rhs_bound`: the pointwise bound
  `|Q(g,g)(s,x,v)| ≤ C² (C_g P(v) + C_d W(s,x,v))` for a signed gas bounded by
  `C W` at a time `s ≥ 2`, from the bounds on the density and the gain of `W`
  after time two.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- Translation invariance of cell integrals of complex periodic functions. -/
private theorem localPhase_cell_integral_add {G : Vel → ℂ}
    (hper : ∀ x (k : Lattice), G (x + lat k) = G x)
    (a : Vel) (hi : Integrable G (volume.restrict cell))
    (hi' : Integrable (fun x => G (x + a)) (volume.restrict cell)) :
    ∫ x in cell, G (x + a) = ∫ x in cell, G x := by
  apply Complex.ext
  · have h1 := integral_re hi
    have h2 := integral_re hi'
    simp only [RCLike.re_to_complex] at h1 h2
    rw [← h1, ← h2]
    exact entropy_cell_integral_add (G := fun x => (G x).re) (fun x k => by simp only [hper]) a
  · have h1 := integral_im hi
    have h2 := integral_im hi'
    simp only [RCLike.im_to_complex] at h1 h2
    rw [← h1, ← h2]
    exact entropy_cell_integral_add (G := fun x => (G x).im) (fun x k => by simp only [hper]) a

/-- The Fourier character of a translate. -/
private theorem localPhase_cexp_add (k : Lattice) (x a : Vel) :
    Complex.exp (-(2 * Real.pi * ⟪lat k, x + a⟫ : ℝ) * Complex.I) =
      Complex.exp (-(2 * Real.pi * ⟪lat k, x⟫ : ℝ) * Complex.I) *
        Complex.exp (-(2 * Real.pi * ⟪lat k, a⟫ : ℝ) * Complex.I) := by
  rw [← Complex.exp_add, inner_add_right]
  congr 1
  push_cast; ring

/-- A translate of a periodic function integrable on the cell is integrable on the cell. -/
private theorem localPhase_integrableOn_shift {f : Vel → ℝ} (hm : Measurable f)
    (hper : ∀ x (j : Lattice), f (x + lat j) = f x) (hi : IntegrableOn f cell) (a : Vel) :
    IntegrableOn (fun x => f (x + a)) cell := by
  refine ⟨(hm.comp (measurable_add_const a)).aestronglyMeasurable, ?_⟩
  have h := entropy_cell_lintegral_add (G := fun x => ‖f x‖ₑ) (fun x j => by simp only [hper]) a
  unfold HasFiniteIntegral
  rw [h]
  exact hi.2

/-- Free transport over a time `c` multiplies the spatial coefficient of a periodic
phase function by the character `e^{-2πi k·cv}`. -/
private theorem localPhase_xCoeff_shift {f : Vel → Vel → ℝ} (hm : Measurable (fun p : Vel × Vel => f p.1 p.2))
    (hper : ∀ x v (j : Lattice), f (x + lat j) v = f x v)
    (hi : ∀ v, IntegrableOn (fun x => f x v) cell) (c : ℝ) (k : Lattice) (v : Vel) :
    xCoeff (fun x v => f (x - c • v) v) k v =
      Complex.exp (-(2 * Real.pi * ⟪lat k, c • v⟫ : ℝ) * Complex.I) * xCoeff f k v := by
  set a := c • v
  have hfm : Measurable (fun y : Vel => f y v) := hm.comp (measurable_id.prodMk measurable_const)
  set G : Vel → ℂ := fun y =>
    Complex.exp (-(2 * Real.pi * ⟪lat k, y + a⟫ : ℝ) * Complex.I) * (f y v : ℂ) with hG
  have hGper : ∀ x (j : Lattice), G (x + lat j) = G x := by
    intro x j
    simp only [hG, hper]
    congr 1
    have h := cexp_lat_sub k j (x + lat j + a)
    rw [show x + lat j + a - lat j = x + a by abel] at h
    rw [show x + lat j + a = x + a + lat j by abel] at h ⊢
    exact h.symm
  have hmeas : Measurable G :=
    (Complex.measurable_exp.comp (by fun_prop)).mul (Complex.measurable_ofReal.comp hfm)
  have hnorm : ∀ y, ‖G y‖ = |f y v| := fun y => by
    simp only [hG, norm_mul, norm_cexp_neg_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
  have hiG : Integrable G (volume.restrict cell) := by
    refine Integrable.mono' (hi v).abs hmeas.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [hnorm]
  have hi' : Integrable (fun y => G (y + -a)) (volume.restrict cell) := by
    refine Integrable.mono' (localPhase_integrableOn_shift hfm (fun x j => hper x v j) (hi v) (-a)).abs
      (hmeas.comp (measurable_add_const _)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [hnorm]
  have h := localPhase_cell_integral_add hGper (-a) hiG hi'
  unfold xCoeff
  have e1 : ∀ y, G (y + -a) = Complex.exp (-(2 * Real.pi * ⟪lat k, y⟫ : ℝ) * Complex.I) *
      (f (y - c • v) v : ℂ) := fun y => by
    simp only [hG, ← sub_eq_add_neg, sub_add_cancel, a]
  have e2 : ∀ y, G y = Complex.exp (-(2 * Real.pi * ⟪lat k, a⟫ : ℝ) * Complex.I) *
      (Complex.exp (-(2 * Real.pi * ⟪lat k, y⟫ : ℝ) * Complex.I) * (f y v : ℂ)) := fun y => by
    simp only [hG, localPhase_cexp_add]; ring
  simp only [e1, e2, integral_const_mul] at h
  exact h

/-- Free transport over a time `c` shifts the velocity frequency of `φ_k` by `c K_k`,
for a measurable periodic phase function with spatial slices integrable on the cell. -/
theorem localPhase_phi_shift {f : Vel → Vel → ℝ} (hm : Measurable (fun p : Vel × Vel => f p.1 p.2))
    (hper : ∀ x v (j : Lattice), f (x + lat j) v = f x v)
    (hi : ∀ v, IntegrableOn (fun x => f x v) cell) (c : ℝ) (k : Lattice) (η : Vel) :
    phi (fun x v => f (x - c • v) v) k η = phi f k (η + c • Kf k) := by
  unfold phi
  congr 1
  funext v
  rw [localPhase_xCoeff_shift hm hper hi, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [Kf, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm v (lat k)]
  push_cast; ring

/-- The pointwise bound `|Q(g,g)(s,x,v)| ≤ C² (C_g P(v) + C_d W(s,x,v))` for a gas
bounded by `C W` at a time `s ≥ 2`, given the late density and gain bounds of `W`. -/
theorem localPhase_rhs_bound {C Cd Cg s : ℝ} {g : Gas} (hs : 2 ≤ s) (hC : 0 ≤ C)
    (hCd : 0 ≤ Cd) (hCg : 0 ≤ Cg)
    (hden : ∀ t : ℝ, 2 ≤ t → ∀ x : Vel, ∫⁻ w, ENNReal.ofReal (W t x w) ≤ ENNReal.ofReal Cd)
    (hgain : ∀ t : ℝ, 2 ≤ t → ∀ x v : Vel,
      ∫⁻ p, ENNReal.ofReal (W t x (postV v p.1 p.2.val) * W t x (postW v p.1 p.2.val))
        ∂collisionMeasure ≤ ENNReal.ofReal (Cg * P v))
    (hbd : ∀ x v, |g s x v| ≤ C * W s x v) (x v : Vel) :
    |collisionRhs κ g s x v| ≤ C * C * (Cg * P v + Cd * W s x v) := by
  have hgain' : |gain κ g g s x v| ≤ C * C * (Cg * P v) := by
    unfold gain
    have hb : ∫⁻ p, ‖gainTerm κ (g s x) (g s x) v p‖ₑ ∂collisionMeasure ≤
        ENNReal.ofReal (C * C * (Cg * P v)) := by
      calc ∫⁻ p, ‖gainTerm κ (g s x) (g s x) v p‖ₑ ∂collisionMeasure
          ≤ ∫⁻ p, ENNReal.ofReal (C * C) * ENNReal.ofReal
              (W s x (postV v p.1 p.2.val) * W s x (postW v p.1 p.2.val)) ∂collisionMeasure := by
            refine lintegral_mono fun p => ?_
            rw [gainTerm_kappa, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (mul_nonneg hC hC)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [abs_mul]
            calc |g s x (postV v p.1 p.2.val)| * |g s x (postW v p.1 p.2.val)|
                ≤ (C * W s x (postV v p.1 p.2.val)) * (C * W s x (postW v p.1 p.2.val)) :=
                  mul_le_mul (hbd _ _) (hbd _ _) (abs_nonneg _)
                    (mul_nonneg hC (W_pos _ _ _).le)
              _ = _ := by ring
        _ ≤ ENNReal.ofReal (C * C * (Cg * P v)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ENNReal.ofReal_mul (mul_nonneg hC hC)]
            gcongr
            exact hgain s hs x v
    have h' := (eNorm_integral_le_lintegral_eNorm _).trans hb
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity [P_pos v])] at h'
  have hloss : |loss κ g s x v| ≤ C * Cd := by
    rw [loss_kappa]
    have hb : ∫⁻ w, ‖g s x w‖ₑ ≤ ENNReal.ofReal (C * Cd) := by
      calc ∫⁻ w, ‖g s x w‖ₑ ≤ ∫⁻ w, ENNReal.ofReal C * ENNReal.ofReal (W s x w) :=
            lintegral_mono fun w => by
              rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hC]
              exact ENNReal.ofReal_le_ofReal (hbd x w)
        _ ≤ ENNReal.ofReal (C * Cd) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hC]
            gcongr
            exact hden s hs x
    have h' := (eNorm_integral_le_lintegral_eNorm _).trans hb
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h'
  unfold collisionRhs
  calc |gain κ g g s x v - g s x v * loss κ g s x v|
      ≤ |gain κ g g s x v| + |g s x v| * |loss κ g s x v| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ C * C * (Cg * P v) + (C * W s x v) * (C * Cd) := by
        gcongr
        · exact (abs_nonneg _).trans (hbd x v)
        · exact hbd x v
    _ = C * C * (Cg * P v + Cd * W s x v) := by ring

end BoltzmannBlowup.Torus
