module

public import BoltzmannBlowup.Torus.Fourier.BobylevSlice
public import BoltzmannBlowup.Torus.Global.PhaseSource
public import BoltzmannBlowup.Torus.Fourier.TimeTwo

/-!
# Bobylev's formula in integrated form for the continuation

For a solution `SolBetween d a b E f₀ G` with `a ≥ 2`, the moving-frame
coefficient `u ↦ φ_k(u, ζ + τ(u) K_k)` has increments given by the time
integral of the right side of `eq:bob` (4.1) (`bobylevInt_bobylev`), which is
integrable. This is the Fourier form of the equation used in §5
(`sec:global`).

On each free line the mild equation writes `G(t)` as the free transport of
`G(a)` plus the time-integrated collision operator. Free transport shifts the
frequency (`localPhase_phi_shift`), the source part is
`localPhase_source_phi`, and at each time the coefficient of `Q(G,G)` is the
right side of `eq:bob` (`fourierBobylev_core_coef`). Integrability in time
follows from the `L¹` bound `∬ |Q| ≤ 2 ∫ ρ²` (`fourierBobylevQ_lintegral_le`)
and the bound on the density of `W` after time two.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- `|φ_k(η)| ≤ ‖f‖_{L¹(𝕋³ × ℝ³)}`. -/
private theorem bobylevInt_phi_enorm_le (f : Vel → Vel → ℝ) (k : Lattice) (η : Vel) :
    ‖phi f k η‖ₑ ≤ ∫⁻ v, ∫⁻ x in cell, ‖f x v‖ₑ := by
  unfold phi
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun v => ?_)
  rw [eNorm_mul, ← ofReal_norm (Complex.exp _), norm_cexp_neg_mul_I, ENNReal.ofReal_one, one_mul]
  unfold xCoeff
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x => ?_)
  rw [eNorm_mul, ← ofReal_norm (Complex.exp _), norm_cexp_neg_mul_I, ENNReal.ofReal_one, one_mul,
    ← ofReal_norm, Complex.norm_real, ofReal_norm]

/-- Time integrability of the moving-frame coefficient of the collision operator after
time two, for a Borel gas bounded by `C W`. -/
private theorem bobylevInt_rhs_integrable {C t₀ T : ℝ} {g : Gas} (ht₀ : 2 ≤ t₀) (hb : BorelGas g)
    (hC : 0 ≤ C) (hbd : ∀ s ∈ Icc t₀ T, ∀ x v, |g s x v| ≤ C * W s x v)
    (k : Lattice) (ζ : Vel) :
    IntegrableOn (fun s => phi (fun x v => collisionRhs κ g s x v) k (ζ + τ s • Kf k))
      (Icc t₀ T) := by
  obtain ⟨Cd, hCd, hden⟩ := localSol_density_late
  have hQm : Measurable (fun z : ℝ × Vel × Vel => collisionRhs κ g z.1 z.2.1 z.2.2) :=
    collisionRhs_measurable hb
  -- measurability
  have hmeas : StronglyMeasurable
      (fun s => phi (fun x v => collisionRhs κ g s x v) k (ζ + τ s • Kf k)) := by
    have hH : Measurable (fun q : (ℝ × Vel) × Vel =>
        Complex.exp (-(2 * Real.pi * ⟪lat k, q.2⟫ : ℝ) * Complex.I) *
          (collisionRhs κ g q.1.1 q.2 q.1.2 : ℂ)) :=
      (Complex.measurable_exp.comp (by fun_prop)).mul (Complex.measurable_ofReal.comp
        (hQm.comp (f := fun q : (ℝ × Vel) × Vel => (q.1.1, q.2, q.1.2)) (by fun_prop)))
    have h1 := hH.stronglyMeasurable.integral_prod_right' (ν := volume.restrict cell)
    have hK : StronglyMeasurable (fun p : ℝ × Vel =>
        Complex.exp (-((⟪ζ + τ p.1 • Kf k, p.2⟫ : ℝ) : ℂ) * Complex.I) *
          ∫ x in cell, Complex.exp (-(2 * Real.pi * ⟪lat k, x⟫ : ℝ) * Complex.I) *
            (collisionRhs κ g p.1 x p.2 : ℂ)) := by
      refine StronglyMeasurable.mul ?_ h1
      refine (Complex.measurable_exp.comp ?_).stronglyMeasurable
      unfold τ
      fun_prop
    exact hK.integral_prod_right' (ν := volume)
  -- the uniform bound
  set K : ℝ≥0∞ := 2 * (ENNReal.ofReal (C * Cd) ^ 2 * volume cell) with hKdef
  have hKt : K < ∞ := by
    rw [hKdef]
    exact ENNReal.mul_lt_top (by finiteness)
      (ENNReal.mul_lt_top (by finiteness) localPhase_volume_cell_lt_top)
  have hbound : ∀ s ∈ Icc t₀ T,
      ‖phi (fun x v => collisionRhs κ g s x v) k (ζ + τ s • Kf k)‖ₑ ≤ K := by
    intro s hs
    have hm : Measurable (fun p : Vel × Vel => g s p.1 p.2) :=
      hb.comp (f := fun p : Vel × Vel => (s, p)) measurable_prodMk_left
    have hρ : ∀ x, fourierBobylevRho (g s) x ≤ ENNReal.ofReal (C * Cd) := fun x => by
      calc ∫⁻ w, ‖g s x w‖ₑ ≤ ∫⁻ w, ENNReal.ofReal C * ENNReal.ofReal (W s x w) :=
            lintegral_mono fun w => by
              rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hC]
              exact ENNReal.ofReal_le_ofReal (hbd s hs x w)
        _ ≤ ENNReal.ofReal (C * Cd) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hC]
            gcongr
            exact hden s (ht₀.trans hs.1) x
    have hQs : Measurable (fun p : Vel × Vel => fourierBobylevQ (g s) p.1 p.2) := fourierBobylevQ_measurable hm
    have hswap : ∫⁻ v, ∫⁻ x in cell, ‖fourierBobylevQ (g s) x v‖ₑ =
        ∫⁻ x in cell, ∫⁻ v, ‖fourierBobylevQ (g s) x v‖ₑ :=
      lintegral_lintegral_swap ((hQs.comp measurable_swap).eNorm.aemeasurable)
    calc ‖phi (fun x v => collisionRhs κ g s x v) k (ζ + τ s • Kf k)‖ₑ
        ≤ ∫⁻ v, ∫⁻ x in cell, ‖fourierBobylevQ (g s) x v‖ₑ := bobylevInt_phi_enorm_le _ k _
      _ = ∫⁻ x in cell, ∫⁻ v, ‖fourierBobylevQ (g s) x v‖ₑ := hswap
      _ ≤ 2 * ∫⁻ x in cell, fourierBobylevRho (g s) x ^ 2 := fourierBobylevQ_lintegral_le hm
      _ ≤ 2 * ∫⁻ _ in cell, ENNReal.ofReal (C * Cd) ^ 2 := by
          gcongr with x
          exact hρ x
      _ = K := by rw [setLIntegral_const]
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  calc ∫⁻ s in Icc t₀ T, ‖phi (fun x v => collisionRhs κ g s x v) k (ζ + τ s • Kf k)‖ₑ
      ≤ ∫⁻ _ in Icc t₀ T, K := setLIntegral_mono measurable_const hbound
    _ < ∞ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top hKt measure_Icc_lt_top

/-- The mild equation along the free line ending at `(t,x,v)`. -/
private theorem bobylevInt_mild {a b t : ℝ} {G : Gas} (hl : ∀ z, MildLineFrom a b G z) (ht : t ∈ Icc a b)
    (x v : Vel) :
    G t x v = G a (flight t a x v) v + ∫ s in Icc a t, collisionRhs κ G s (flight t s x v) v := by
  have hfl : ∀ s : ℝ, x - t • v + s • v = flight t s x v := fun s => by
    unfold flight; rw [sub_smul]; abel
  have h := (hl (x - t • v, v)).equation t ht
  simp only [hfl] at h
  rw [show flight t t x v = x by unfold flight; simp] at h
  exact h

/-- The moving-frame coefficient of a mild solution after time two: free transport of
the value at `a` plus the time integral of the coefficients of `Q(G,G)`. -/
private theorem bobylevInt_phi_eq {C a b : ℝ} {G : Gas} (ha : 2 ≤ a) (hb : BorelGas G) (hp : Periodic G)
    (hbd : ∀ s ∈ Icc a b, ∀ x v, |G s x v| ≤ C * W s x v) (hl : ∀ z, MildLineFrom a b G z)
    (k : Lattice) {t : ℝ} (ht : t ∈ Icc a b) (ζ : Vel) :
    phi (G t) k (ζ + τ t • Kf k) = phi (G a) k (ζ + τ a • Kf k) +
      ∫ s in Icc a t, phi (fun x v => collisionRhs κ G s x v) k (ζ + τ s • Kf k) := by
  have haI : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  set f₁ : Vel → Vel → ℝ := fun x v => G a (x - (t - a) • v) v with hf₁
  set S : Vel → Vel → ℝ := fun x v => ∫ s in Icc a t, collisionRhs κ G s (flight t s x v) v
    with hS
  have hm₁ : Measurable (fun p : Vel × Vel => f₁ p.1 p.2) :=
    hb.comp (f := fun p : Vel × Vel => (a, p.1 - (t - a) • p.2, p.2)) (by fun_prop)
  have hmt : Measurable (fun p : Vel × Vel => G t p.1 p.2) :=
    hb.comp (f := fun p : Vel × Vel => (t, p)) measurable_prodMk_left
  have hb₁ : ∀ x v, |f₁ x v| ≤ C * W t x v := fun x v => by
    rw [← W_transported t a x v]
    exact hbd a haI _ v
  have hsl₁ : SliceBound C t f₁ := ⟨hm₁, hb₁⟩
  have hSeq : ∀ x v, S x v = G t x v - f₁ x v := fun x v => by
    rw [bobylevInt_mild hl ht x v]
    simp only [hS, hf₁, flight]
    ring
  have hslS : SliceBound (C + C) t S := by
    refine ⟨?_, fun x v => ?_⟩
    · have : (fun p : Vel × Vel => S p.1 p.2) = fun p => G t p.1 p.2 - f₁ p.1 p.2 :=
        funext fun p => hSeq p.1 p.2
      rw [this]
      exact hmt.sub hm₁
    · rw [hSeq, add_mul]
      exact (abs_sub _ _).trans (add_le_add (hbd t ht x v) (hb₁ x v))
  have hsplit : G t = fun x v => f₁ x v + S x v := by
    funext x v
    rw [hSeq]; ring
  -- the free part
  have hfree : phi f₁ k (ζ + τ t • Kf k) = phi (G a) k (ζ + τ a • Kf k) := by
    have hma : Measurable (fun p : Vel × Vel => G a p.1 p.2) :=
      hb.comp (f := fun p : Vel × Vel => (a, p)) measurable_prodMk_left
    have hia : ∀ v, IntegrableOn (fun x => G a x v) cell := fun v =>
      Integrable.mono' (((W_cell_integrable a).1 v).const_mul C)
        ((hma.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]; exact hbd a haI x v)
    have h := localPhase_phi_shift hma (fun x v j => hp a x v j) hia (t - a) k (ζ + τ t • Kf k)
    have e : ζ + τ t • Kf k + (t - a) • Kf k = ζ + τ a • Kf k := by
      rw [add_assoc, ← add_smul]
      congr 2
      simp only [τ]; ring
    rw [e] at h
    exact h
  -- the source part
  have hsrc : phi S k (ζ + τ t • Kf k) =
      ∫ s in Icc a t, phi (fun x v => collisionRhs κ G s x v) k (ζ + τ s • Kf k) :=
    localPhase_source_phi ha hb hp hbd k ht ζ
  rw [hsplit, phi_add hsl₁ hslS, hfree, hsrc]

/-- The right side of (4.1) at time `u` only depends on the coefficients at time `u`. -/
private theorem bobylevInt_bobylevRhs_congr {F F' : ℝ → Lattice → Vel → ℂ} {u : ℝ} (h : F u = F' u)
    (k : Lattice) (η : Vel) : bobylevRhs F k u η = bobylevRhs F' k u η := by
  unfold bobylevRhs bobylevGain bobylevLoss
  rw [h]

/-- Bobylev's formula (4.1) in integrated form for the solutions of §5: for a solution
on `[a,b]` with `a ≥ 2`, the moving-frame coefficient `u ↦ φ_k(u, ζ + τ(u)K_k)` has
increments given by the time integral of the right side of (4.1), which is integrable. -/
theorem bobylevInt_bobylev {d a b E : ℝ} {f₀ : Vel → Vel → ℝ} {G : Gas} (ha : 2 ≤ a)
    (hG : SolBetween d a b E f₀ G) (k : Lattice) (ζ : Vel) {s t : ℝ} (hs : a ≤ s)
    (hst : s ≤ t) (ht : t ≤ b) :
    IntegrableOn (fun u => bobylevRhs (fun u p η => fourierSlice (G u) p η) k u (ζ + τ u • Kf k))
      (Icc s t) ∧
    fourierSlice (G t) k (ζ + τ t • Kf k) - fourierSlice (G s) k (ζ + τ s • Kf k) =
      ∫ u in Icc s t, bobylevRhs (fun u p η => fourierSlice (G u) p η) k u (ζ + τ u • Kf k) := by
  obtain ⟨A, hA⟩ := hG.normW
  have htI : t ∈ Icc a b := ⟨hs.trans hst, ht⟩
  have hsI : s ∈ Icc a b := ⟨hs, hst.trans ht⟩
  have hbd : ∀ u ∈ Icc a b, ∀ x v, |G u x v| ≤ A * d * W u x v := fun u hu x v => by
    rw [abs_of_pos (hG.pos u hu x v)]
    exact hA u hu x v
  have hC : 0 ≤ A * d := localPhase_C_nonneg hbd htI
  have hsl : ∀ u ∈ Icc a b, SliceBound (A * d) u (G u) := fun u hu =>
    ⟨hG.borel.comp (f := fun p : Vel × Vel => (u, p)) measurable_prodMk_left, hbd u hu⟩
  set P : ℝ → ℂ := fun u => phi (fun x v => collisionRhs κ G u x v) k (ζ + τ u • Kf k) with hP
  have hPint : IntegrableOn P (Icc a b) := bobylevInt_rhs_integrable ha hG.borel hC hbd k ζ
  have hR : ∀ u ∈ Icc a b,
      bobylevRhs (fun u p η => fourierSlice (G u) p η) k u (ζ + τ u • Kf k) = P u := by
    intro u hu
    have hF : (fun u p η => fourierSlice (G u) p η) u = coef G u := by
      funext p η
      exact fourierSlice_eq_phi (hsl u hu) p η
    rw [bobylevInt_bobylevRhs_congr hF]
    exact (fourierBobylev_core_coef (hG.borel.comp (f := fun p : Vel × Vel => (u, p))
      measurable_prodMk_left) (localPhase_rho_sq_finite (ha.trans hu.1) hC (hbd u hu)) k _).symm
  have hpsi : ∀ r ∈ Icc a b, fourierSlice (G r) k (ζ + τ r • Kf k) =
      phi (G a) k (ζ + τ a • Kf k) + ∫ u in Icc a r, P u := fun r hr => by
    rw [fourierSlice_eq_phi (hsl r hr)]
    exact bobylevInt_phi_eq ha hG.borel hG.periodic hbd hG.lines k hr ζ
  have hI : ∀ x y, x ≤ y → ∫ u in Icc x y, P u = ∫ u in x..y, P u := fun x y hxy => by
    rw [intervalIntegral.integral_of_le hxy, integral_Icc_eq_integral_Ioc]
  have hII : ∀ x y, a ≤ x → x ≤ y → y ≤ b → IntervalIntegrable P volume x y :=
    fun x y hx hxy hy => (hPint.mono_set (by
      rw [uIcc_of_le hxy]; exact Icc_subset_Icc hx hy)).intervalIntegrable
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs ht
  refine ⟨(hPint.mono_set hsub).congr_fun (fun u hu => (hR u (hsub hu)).symm)
    measurableSet_Icc, ?_⟩
  rw [hpsi t htI, hpsi s hsI, setIntegral_congr_fun measurableSet_Icc
    (fun u hu => hR u (hsub hu)), hI a t (hs.trans hst), hI a s hs, hI s t hst,
    ← intervalIntegral.integral_add_adjacent_intervals (hII a s le_rfl hs (hst.trans ht))
      (hII s t hs hst ht)]
  ring

end BoltzmannBlowup.Torus
