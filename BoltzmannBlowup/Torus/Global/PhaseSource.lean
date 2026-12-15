module

public import BoltzmannBlowup.Torus.Global.PhaseShift
public import BoltzmannBlowup.Torus.Regularity.Signed
public import BoltzmannBlowup.Torus.Global.LocalWeight
public import BoltzmannBlowup.Torus.Global.LocalGain

/-!
# The time-integrated collision operator after time two in the moving frame

A step towards Bobylev's formula `eq:bob` (4.1) after time two (§5,
`sec:global`). For a Borel periodic gas bounded by `C W` on `[t₀, T]` with
`t₀ ≥ 2`, the moving-frame coefficient of
`∫_{t₀}^t Q(g,g)(s, x-(t-s)v, v) ds` is the time integral of
`φ_k[Q(g,g)(s)](ζ + τ(s) K_k)` (`localPhase_source_phi`). The proof is Fubini
in `(s, x, v)` and the shift by free transport `localPhase_phi_shift`, with
the pointwise majorant `C² (C_g P(v) + C_d W(t,x,v))` of the integrand
(`localPhase_rhs_bound` and the transport of `W`). The file also proves the
square integrability of the velocity mass of the slices
(`localPhase_rho_sq_finite`), needed for Bobylev's formula.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- The bound `|g| ≤ C W` at one time forces `C ≥ 0`. -/
theorem localPhase_C_nonneg {C t₀ T : ℝ} {g : Gas}
    (hbd : ∀ s ∈ Icc t₀ T, ∀ x v, |g s x v| ≤ C * W s x v) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    0 ≤ C := by
  have h := (abs_nonneg _).trans (hbd t ht 0 0)
  have hW := W_pos t 0 0
  by_contra hC
  nlinarith [not_le.mp hC]

/-- The cell has finite volume. -/
theorem localPhase_volume_cell_lt_top : volume cell < ∞ :=
  (measure_mono fourier_cell_subset).trans_lt measure_closedBall_lt_top

/-- `P` is integrable (it is dominated by `W(2, 0, ·)`, whose integral is bounded). -/
private theorem localPhase_P_integrable : Integrable P := by
  obtain ⟨Cd, _, hden⟩ := localSol_density_late
  have hm : Measurable P := by unfold P bracket; fun_prop
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun v => (P_pos v).le)]
  refine lt_of_le_of_lt (lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_)
    ((hden 2 le_rfl 0).trans_lt ENNReal.ofReal_lt_top)
  unfold W; linarith [H_pos 2 0 v]

/-- Square integrability on the cell of the velocity mass of a slice bounded by `C W`
at a time `s ≥ 2`. -/
theorem localPhase_rho_sq_finite {C s : ℝ} {g : Gas} (hs : 2 ≤ s) (hC : 0 ≤ C)
    (hbd : ∀ x v, |g s x v| ≤ C * W s x v) :
    ∫⁻ x in cell, (∫⁻ v, ‖g s x v‖ₑ) ^ 2 < ∞ := by
  obtain ⟨Cd, hCd, hden⟩ := localSol_density_late
  have hρ : ∀ x, ∫⁻ v, ‖g s x v‖ₑ ≤ ENNReal.ofReal (C * Cd) := fun x => by
    calc ∫⁻ w, ‖g s x w‖ₑ ≤ ∫⁻ w, ENNReal.ofReal C * ENNReal.ofReal (W s x w) :=
          lintegral_mono fun w => by
            rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hC]
            exact ENNReal.ofReal_le_ofReal (hbd x w)
      _ ≤ ENNReal.ofReal (C * Cd) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hC]
          gcongr
          exact hden s hs x
  calc ∫⁻ x in cell, (∫⁻ v, ‖g s x v‖ₑ) ^ 2 ≤ ∫⁻ _ in cell, ENNReal.ofReal (C * Cd) ^ 2 :=
        lintegral_mono fun x => by gcongr; exact hρ x
    _ < ∞ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top (by finiteness) localPhase_volume_cell_lt_top

/-- The moving-frame coefficient of the time-integrated collision operator after time
two is the time integral of the coefficients of `Q(g,g)(s)` at `ζ + τ(s) K_k`. -/
theorem localPhase_source_phi {C t₀ T : ℝ} {g : Gas} (ht₀ : 2 ≤ t₀) (hb : BorelGas g)
    (hp : Periodic g) (hbd : ∀ s ∈ Icc t₀ T, ∀ x v, |g s x v| ≤ C * W s x v)
    (k : Lattice) {t : ℝ} (ht : t ∈ Icc t₀ T) (ζ : Vel) :
    psi (fun t x v => ∫ s in Icc t₀ t, collisionRhs κ g s (flight t s x v) v) k t ζ =
      ∫ s in Icc t₀ t, phi (fun x v => collisionRhs κ g s x v) k (ζ + τ s • Kf k) := by
  obtain ⟨Cd, hCd, hden⟩ := localSol_density_late
  obtain ⟨Cg, hCg, hgain⟩ := localSol_gain_late
  have hC : 0 ≤ C := localPhase_C_nonneg hbd ht
  set Q : ℝ → Vel → Vel → ℝ := fun s x v => collisionRhs κ g s x v with hQ
  have hQm : Measurable (fun z : ℝ × Vel × Vel => Q z.1 z.2.1 z.2.2) :=
    collisionRhs_measurable hb
  have hQb : ∀ s ∈ Icc t₀ T, ∀ x v, |Q s x v| ≤ C * C * (Cg * P v + Cd * W s x v) :=
    fun s hs x v => localPhase_rhs_bound (le_trans ht₀ hs.1) hC hCd.le hCg.le hden hgain
      (hbd s hs) x v
  have hsub : Icc t₀ t ⊆ Icc t₀ T := Icc_subset_Icc_right ht.2
  have hQb' : ∀ s ∈ Icc t₀ t, ∀ x v,
      |Q s (flight t s x v) v| ≤ C * C * (Cg * P v + Cd * W t x v) := by
    intro s hs x v
    rw [← W_transported t s x v]
    exact hQb s (hsub hs) _ v
  have hQper : ∀ s x v (j : Lattice), Q s (x + lat j) v = Q s x v := by
    intro s x v j
    have : g s (x + lat j) = g s x := funext fun w => hp s x w j
    simp only [hQ, collisionRhs, gain, loss, this]
  -- the majorant
  have hMi : ∀ r v, IntegrableOn (fun x => C * C * (Cg * P v + Cd * W r x v)) cell :=
    fun r v => ((integrableOn_const localPhase_volume_cell_lt_top.ne).add
      (((W_cell_integrable r).1 v).const_mul Cd)).const_mul (C * C)
  have hMint : Integrable (fun v => ∫ x in cell, C * C * (Cg * P v + Cd * W t x v)) := by
    have e : (fun v => ∫ x in cell, C * C * (Cg * P v + Cd * W t x v)) = fun v =>
        C * C * (volume.real cell • (Cg * P v) + Cd * ∫ x in cell, W t x v) := by
      funext v
      rw [integral_const_mul, integral_add (integrableOn_const localPhase_volume_cell_lt_top.ne)
        (((W_cell_integrable t).1 v).const_mul Cd), setIntegral_const, integral_const_mul]
    rw [e]
    exact (((localPhase_P_integrable.const_mul Cg).smul (volume.real cell)).add
      ((W_cell_integrable t).2.const_mul Cd)).const_mul (C * C)
  have hIcc : volume (Icc t₀ t) ≠ ∞ := measure_Icc_lt_top.ne
  -- the character integrand
  set E : Vel → ℂ := fun x => Complex.exp (-(2 * Real.pi * ⟪lat k, x⟫ : ℝ) * Complex.I) with hE
  have hEm : Measurable E := Complex.measurable_exp.comp (by fun_prop)
  have hEn : ∀ x, ‖E x‖ = 1 := fun x => norm_cexp_neg_mul_I _
  set b : ℝ → Vel → ℂ := fun s v => ∫ x in cell, E x * (Q s (flight t s x v) v : ℂ) with hbdef
  -- step 1: the spatial coefficient as a time integral
  have hstep1 : ∀ v, xCoeff (fun x v => ∫ s in Icc t₀ t, Q s (flight t s x v) v) k v =
      ∫ s in Icc t₀ t, b s v := by
    intro v
    have hF : Measurable (fun z : Vel × ℝ => E z.1 * (Q z.2 (flight t z.2 z.1 v) v : ℂ)) :=
      (hEm.comp measurable_fst).mul (Complex.measurable_ofReal.comp
        (hQm.comp (f := fun z : Vel × ℝ => (z.2, flight t z.2 z.1 v, v))
          (by unfold flight; fun_prop)))
    have hint : Integrable (Function.uncurry fun x s => E x * (Q s (flight t s x v) v : ℂ))
        ((volume.restrict cell).prod (volume.restrict (Icc t₀ t))) := by
      refine Integrable.mono' ((hMi t v).mul_prod (integrableOn_const hIcc (C := (1 : ℝ))))
        hF.aestronglyMeasurable ?_
      have hae : ∀ᵐ z ∂((volume.restrict cell).prod (volume.restrict (Icc t₀ t))),
          z.2 ∈ Icc t₀ t :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
      filter_upwards [hae] with z hz
      simp only [Function.uncurry, norm_mul, hEn, one_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_one]
      exact hQb' z.2 hz z.1 v
    unfold xCoeff
    have e : ∀ x, Complex.exp (-(2 * Real.pi * ⟪lat k, x⟫ : ℝ) * Complex.I) *
        (((fun x v => ∫ s in Icc t₀ t, Q s (flight t s x v) v) x v : ℝ) : ℂ) =
        ∫ s in Icc t₀ t, E x * (Q s (flight t s x v) v : ℂ) := by
      intro x
      rw [integral_const_mul, integral_complex_ofReal]
    rw [integral_congr_ae (Eventually.of_forall e)]
    exact integral_integral_swap hint
  -- step 2: exchange the time and velocity integrals
  have hswap : ∫ v, Complex.exp (-((⟪ζ + τ t • Kf k, v⟫ : ℝ) : ℂ) * Complex.I) *
      ∫ s in Icc t₀ t, b s v = ∫ s in Icc t₀ t, ∫ v,
        Complex.exp (-((⟪ζ + τ t • Kf k, v⟫ : ℝ) : ℂ) * Complex.I) * b s v := by
    have hbm : StronglyMeasurable (fun z : Vel × ℝ => b z.2 z.1) := by
      have hF : Measurable (fun w : (Vel × ℝ) × Vel =>
          E w.2 * (Q w.1.2 (flight t w.1.2 w.2 w.1.1) w.1.1 : ℂ)) :=
        (hEm.comp measurable_snd).mul (Complex.measurable_ofReal.comp
          (hQm.comp (f := fun w : (Vel × ℝ) × Vel => (w.1.2, flight t w.1.2 w.2 w.1.1, w.1.1))
            (by unfold flight; fun_prop)))
      exact hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict cell)
    have hint : Integrable (Function.uncurry fun v s =>
        Complex.exp (-((⟪ζ + τ t • Kf k, v⟫ : ℝ) : ℂ) * Complex.I) * b s v)
        (volume.prod (volume.restrict (Icc t₀ t))) := by
      have hem : Measurable (fun z : Vel × ℝ =>
          Complex.exp (-((⟪ζ + τ t • Kf k, z.1⟫ : ℝ) : ℂ) * Complex.I)) :=
        Complex.measurable_exp.comp (by fun_prop)
      refine Integrable.mono' (hMint.mul_prod (integrableOn_const hIcc (C := (1 : ℝ))))
        (hem.aestronglyMeasurable.mul hbm.aestronglyMeasurable) ?_
      have hae : ∀ᵐ z : Vel × ℝ ∂((volume : Measure Vel).prod (volume.restrict (Icc t₀ t))),
          z.2 ∈ Icc t₀ t :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
      filter_upwards [hae] with z hz
      simp only [Function.uncurry, norm_mul, norm_cexp_neg_mul_I, one_mul, mul_one]
      refine norm_integral_le_of_norm_le (hMi t z.1) (Eventually.of_forall fun x => ?_)
      simp only [norm_mul, hEn, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hQb' z.2 hz x z.1
    simp_rw [← integral_const_mul]
    exact integral_integral_swap hint
  -- step 3: free transport at each time
  have hstep3 : ∀ s ∈ Icc t₀ t, ∫ v, Complex.exp (-((⟪ζ + τ t • Kf k, v⟫ : ℝ) : ℂ) *
      Complex.I) * b s v = phi (fun x v => Q s x v) k (ζ + τ s • Kf k) := by
    intro s hs
    have hm : Measurable (fun p : Vel × Vel => Q s p.1 p.2) :=
      hQm.comp (f := fun p : Vel × Vel => (s, p)) measurable_prodMk_left
    have hi : ∀ v, IntegrableOn (fun x => Q s x v) cell := fun v =>
      Integrable.mono' (hMi s v)
        ((hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]; exact hQb s (hsub hs) x v)
    have h := localPhase_phi_shift hm (fun x v j => hQper s x v j) hi (t - s) k (ζ + τ t • Kf k)
    have e : ζ + τ t • Kf k + (t - s) • Kf k = ζ + τ s • Kf k := by
      rw [add_assoc, ← add_smul]
      congr 2
      simp only [τ]; ring
    rw [e] at h
    rw [← h]
    rfl
  -- assemble
  show phi (fun x v => ∫ s in Icc t₀ t, Q s (flight t s x v) v) k (ζ + τ t • Kf k) = _
  unfold phi
  simp_rw [hstep1]
  rw [hswap]
  exact setIntegral_congr_fun measurableSet_Icc hstep3

end BoltzmannBlowup.Torus
