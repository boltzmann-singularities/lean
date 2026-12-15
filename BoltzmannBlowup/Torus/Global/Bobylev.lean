module

public import BoltzmannBlowup.Torus.Global.APrioriBase
public import BoltzmannBlowup.Torus.Fourier.TimeTwo
public import BoltzmannBlowup.Torus.Fourier.Sobolev
public import BoltzmannBlowup.Torus.Datum.Properties
public import BoltzmannBlowup.Torus.Global.BobylevIntegrated

/-!
# Bobylev's formula for the continuation

Tools for the Fourier side of the a priori bounds of §5 (`sec:global`):
`apriori_zero_duhamel`, `apriori_nonzero` and `apriori_increment`.

* `bobylev_bobylev`: Bobylev's formula `eq:bob` (4.1) in integrated form for
  the solutions `SolBetween` on intervals `[a,b]` with `a ≥ 2`.
* `bobylev_duhamel`: the variation of constants formula for an integrated
  equation, which moves the damping term `p = k` of the loss to the left.
* `bobylev_rhs_damped_le`: the right side of `eq:bob` with the damping term
  removed, bounded term by term.
* `bobylevMajorantND`: the majorant of `eq:bob` without the damping term.
  Its time integral is bounded in `Global.BilinearHalfLine`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-! ### Notation -/

/-- The Fourier coefficients `(u, p, η) ↦ φ_p(u, η)` of a gas, by `fourierSlice`. -/
def bobylevCoef (G : Gas) : ℝ → Lattice → Vel → ℂ := fun u p η => fourierSlice (G u) p η

/-- The majorant of the right side of (4.1) without the damping term `p = k`
of the loss. -/
def bobylevMajorantND (Ψ : Lattice → Vel → ℝ≥0∞) (k : Lattice) (s : ℝ) (η : Vel) : ℝ≥0∞ :=
  ∑' p : Lattice, ((∫⁻ σ, Ψ p (postV η 0 σ.val - τ s • Kf p) *
      Ψ (k - p) (postW η 0 σ.val - τ s • Kf (k - p)) ∂scattering) +
    if p = k then 0 else Ψ p (η - τ s • Kf p) * Ψ (k - p) (-(τ s • Kf (k - p))))


/-! ### Elementary facts -/

/-- `u (2π k) = u K_k`. -/
theorem bobylev_smul_lat (u : ℝ) (k : Lattice) : (u * (2 * Real.pi)) • lat k = u • Kf k := by
  rw [Kf, smul_smul]

/-- The weight of the supremum norm is `b_p ⟨ζ⟩⁻⁶`. -/
theorem bobylev_supWeight_eq (p : Lattice) (ζ : Vel) :
    supWeight p ζ = ENNReal.ofReal (bB p / bracket ζ ^ 6) := by
  rw [supWeight, bk_eq_bB, Real.rpow_neg (bracket_pos ζ).le, div_eq_mul_inv]
  norm_cast

/-- A moving-frame weighted bound gives the majorant `c · b_p ⟨ζ⟩^{-6}`. -/
theorem bobylev_enorm_le {z : ℂ} {c : ℝ} {p : Lattice} {ζ : Vel}
    (h : bracket ζ ^ 6 * ‖z‖ ≤ c * bB p) : ‖z‖ₑ ≤ ENNReal.ofReal c * supWeight p ζ := by
  have hb : 0 < bracket ζ ^ 6 := pow_pos (bracket_pos ζ) 6
  have hB : 0 < bB p := bk_eq_bB p ▸ bk_pos p
  have hc : 0 ≤ c := by
    have : 0 ≤ c * bB p := le_trans (by positivity) h
    exact nonneg_of_mul_nonneg_left this hB
  rw [bobylev_supWeight_eq, ← ENNReal.ofReal_mul hc, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_assoc', le_div_iff₀ hb, mul_comm]
  exact h

/-- The real form of a majorant bound. -/
theorem bobylev_le_of_enorm {z : ℂ} {X : ℝ} (hX : 0 ≤ X) (h : ‖z‖ₑ ≤ ENNReal.ofReal X) :
    ‖z‖ ≤ X := by
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hX] at h

/-- `φ_0(0)` is the mass. -/
theorem bobylev_slice_zero {d t : ℝ} {G : Gas} (h : Conserved d G t) :
    fourierSlice (G t) 0 0 = (aprioriMass d : ℂ) := by
  have h1 := h.1.2
  simp only [one_mul] at h1
  unfold fourierSlice aprioriMass
  have hl : lat 0 = 0 := by ext i; simp [lat]
  rw [← h1, ← integral_complex_ofReal]
  congr 1
  funext z
  simp [hl]



/-- `K₀ = 0`. -/
theorem bobylev_Kf_zero : Kf 0 = 0 := by
  have hl : lat 0 = 0 := by ext i; simp [lat]
  rw [Kf, hl, smul_zero]

/-- `⟨ζ⟩⁶ ⟨ζ⟩⁻⁶ = 1`. -/
theorem bobylev_weight_cancel (ζ : Vel) : bracket ζ ^ 6 * bracket ζ ^ (-6 : ℝ) = 1 := by
  rw [Real.rpow_neg (bracket_pos ζ).le]
  norm_cast
  exact mul_inv_cancel₀ (pow_pos (bracket_pos ζ) 6).ne'

/-- A moving-frame weighted bound gives the plain bound `c b_p`. -/
theorem bobylev_norm_le {z : ℂ} {c : ℝ} {p : Lattice} {ζ : Vel}
    (h : bracket ζ ^ 6 * ‖z‖ ≤ c * bB p) : ‖z‖ ≤ c * bk p := by
  have h1 : 1 ≤ bracket ζ ^ 6 := one_le_pow₀ (one_le_bracket ζ)
  rw [bk_eq_bB]
  nlinarith [norm_nonneg z]

/-- The mass of the datum is non-negative. -/
theorem bobylev_mass_nonneg {d : ℝ} (hd : 0 < d) : 0 ≤ aprioriMass d :=
  integral_nonneg fun _ => (datum_pos hd _ _).le

/-! ### Duhamel's formula with damping -/

/-- `∫_r^t m e^{-m(t-u)} du = 1 - e^{-m(t-r)}`. -/
theorem bobylev_exp_integral (m : ℝ) {r t : ℝ} (hrt : r ≤ t) :
    ∫ u in Icc r t, m * Real.exp (-(m * (t - u))) = 1 - Real.exp (-(m * (t - r))) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hrt]
  have hd : ∀ u ∈ uIcc r t, HasDerivAt (fun u => Real.exp (-(m * (t - u))))
      (m * Real.exp (-(m * (t - u)))) u := fun u _ => by
    have h1 : HasDerivAt (fun u : ℝ => -(m * (t - u))) m u := by
      have := ((hasDerivAt_id u).const_mul m).sub_const (m * t)
      simp only [id, mul_one] at this
      convert this using 1
      funext x; ring
    simpa [mul_comm] using h1.exp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable; fun_prop)]
  simp

private theorem bobylev_enorm_exp (r : ℝ) : ‖((Real.exp r : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (Real.exp r) := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos r).le]

/-- Variation of constants for an integrated equation `ψ(t) - ψ(s) = ∫_s^t R`:
with the damping `m`, `ψ(t) = e^{-m(t-a)} ψ(a) + ∫_a^t e^{-m(t-u)} (R + mψ)(u) du`. -/
theorem bobylev_duhamel {ψ R : ℝ → ℂ} {a b m : ℝ} (hR : IntegrableOn R (Icc a b))
    (hψ : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ψ t - ψ s = ∫ u in Icc s t, R u)
    {t : ℝ} (hat : a ≤ t) (htb : t ≤ b) :
    ψ t = (Real.exp (-(m * (t - a))) : ℂ) * ψ a +
      ∫ u in Icc a t, (Real.exp (-(m * (t - u))) : ℂ) * (R u + (m : ℂ) * ψ u) := by
  set e : ℝ → ℝ := fun u => Real.exp (-(m * (t - u))) with he
  have hec : Continuous e := by fun_prop
  have hRt : IntegrableOn R (Icc a t) := hR.mono_set (Icc_subset_Icc le_rfl htb)
  have hψu : ∀ u ∈ Icc a t, ψ u = ψ a + ∫ r in Icc a u, R r := fun u hu => by
    rw [← hψ a u le_rfl hu.1 (hu.2.trans htb)]; ring
  have hΦc : ContinuousOn (fun u => ∫ r in Icc a u, R r) (Icc a t) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := R) (a := a)
      (b := t) (by rwa [uIcc_of_le hat])
    rw [uIcc_of_le hat] at this
    refine this.congr fun u hu => ?_
    simp only
    rw [intervalIntegral.integral_of_le hu.1, integral_Icc_eq_integral_Ioc]
  have hψc : ContinuousOn ψ (Icc a t) :=
    (continuousOn_const.add hΦc).congr fun u hu => hψu u hu
  have hE : IntegrableOn (fun u => ((e u : ℝ) : ℂ) * R u) (Icc a t) :=
    hRt.continuousOn_mul (by fun_prop) isCompact_Icc
  have hEψ : IntegrableOn (fun u => ((e u : ℝ) : ℂ) * ((m : ℂ) * ψ u)) (Icc a t) :=
    ((by fun_prop : Continuous fun u => ((e u : ℝ) : ℂ)).continuousOn.mul
      (continuousOn_const.mul hψc)).integrableOn_Icc
  -- the Fubini step
  have hfub : ∫ u in Icc a t, ((m * e u : ℝ) : ℂ) * ∫ r in Icc a u, R r =
      ∫ r in Icc a t, ((1 - e r : ℝ) : ℂ) * R r := by
    set F : ℝ × ℝ → ℂ := {z : ℝ × ℝ | z.2 ≤ z.1}.indicator
      (fun z => ((m * e z.1 : ℝ) : ℂ) * R z.2) with hFdef
    have hF : Integrable F ((volume.restrict (Icc a t)).prod (volume.restrict (Icc a t))) := by
      refine Integrable.indicator ?_ (measurableSet_le measurable_snd measurable_fst)
      exact Integrable.mul_prod (f := fun u => ((m * e u : ℝ) : ℂ))
        (Continuous.continuousOn (by fun_prop)).integrableOn_Icc hRt
    have h1 := integral_integral_swap (f := fun u r => F (u, r)) hF
    have hin1 : ∀ u ∈ Icc a t, ∫ r in Icc a t, F (u, r) =
        ((m * e u : ℝ) : ℂ) * ∫ r in Icc a u, R r := fun u hu => by
      have : (fun r => F (u, r)) = (Iic u).indicator (fun r => ((m * e u : ℝ) : ℂ) * R r) := by
        funext r
        simp only [hFdef, indicator, Set.mem_ofPred_eq, mem_Iic]
      have hs : Icc a t ∩ Iic u = Icc a u := by
        ext x; simp only [mem_inter_iff, mem_Icc, mem_Iic]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hu.2⟩, h.2⟩⟩
      rw [this, setIntegral_indicator measurableSet_Iic, hs, integral_const_mul]
    have hin2 : ∀ r ∈ Icc a t, ∫ u in Icc a t, F (u, r) = ((1 - e r : ℝ) : ℂ) * R r :=
      fun r hr => by
      have : (fun u => F (u, r)) = (Ici r).indicator (fun u => ((m * e u : ℝ) : ℂ) * R r) := by
        funext u
        simp only [hFdef, indicator, Set.mem_ofPred_eq, mem_Ici]
      have hs : Icc a t ∩ Ici r = Icc r t := by
        ext x; simp only [mem_inter_iff, mem_Icc, mem_Ici]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hr.1.trans h.1, h.2⟩, h.1⟩⟩
      rw [this, setIntegral_indicator measurableSet_Ici, hs, integral_mul_const, integral_complex_ofReal, bobylev_exp_integral m hr.2]
    rw [← setIntegral_congr_fun measurableSet_Icc hin1, h1,
      setIntegral_congr_fun measurableSet_Icc hin2]
  -- assembly
  have hsplit : ∫ u in Icc a t, ((e u : ℝ) : ℂ) * (R u + (m : ℂ) * ψ u) =
      (∫ u in Icc a t, ((e u : ℝ) : ℂ) * R u) +
        ∫ u in Icc a t, ((e u : ℝ) : ℂ) * ((m : ℂ) * ψ u) := by
    rw [← integral_add hE hEψ]
    congr 1; funext u; ring
  have hmψ : ∫ u in Icc a t, ((e u : ℝ) : ℂ) * ((m : ℂ) * ψ u) =
      ∫ u in Icc a t, (((m * e u : ℝ) : ℂ) * ψ a + ((m * e u : ℝ) : ℂ) * ∫ r in Icc a u, R r) := by
    refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
    rw [hψu u hu]; push_cast; ring
  have hc1 : IntegrableOn (fun u => ((m * e u : ℝ) : ℂ) * ψ a) (Icc a t) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  have hc2 : IntegrableOn (fun u => ((m * e u : ℝ) : ℂ) * ∫ r in Icc a u, R r) (Icc a t) :=
    ((by fun_prop : Continuous fun u => ((m * e u : ℝ) : ℂ)).continuousOn.mul
      hΦc).integrableOn_Icc
  have hc3 : ∫ u in Icc a t, ((m * e u : ℝ) : ℂ) * ψ a = ((1 - e a : ℝ) : ℂ) * ψ a := by
    rw [integral_mul_const, integral_complex_ofReal, bobylev_exp_integral m hat]
  have hc4 : ∫ r in Icc a t, ((1 - e r : ℝ) : ℂ) * R r =
      (∫ r in Icc a t, R r) - ∫ r in Icc a t, ((e r : ℝ) : ℂ) * R r := by
    rw [← integral_sub hRt hE]
    congr 1; funext r; push_cast; ring
  have hψt := hψ a t le_rfl hat htb
  show ψ t = ((e a : ℝ) : ℂ) * ψ a + ∫ u in Icc a t, ((e u : ℝ) : ℂ) * (R u + (m : ℂ) * ψ u)
  rw [hsplit, hmψ, integral_add hc1 hc2, hc3, hfub, hc4, ← hψt]
  push_cast
  ring

/-- The modulus form of `bobylev_duhamel`. -/
theorem bobylev_duhamel_enorm {ψ R : ℝ → ℂ} {a b m : ℝ} (hR : IntegrableOn R (Icc a b))
    (hψ : ∀ s t, a ≤ s → s ≤ t → t ≤ b → ψ t - ψ s = ∫ u in Icc s t, R u)
    {t : ℝ} (hat : a ≤ t) (htb : t ≤ b) :
    ‖ψ t‖ₑ ≤ ENNReal.ofReal (Real.exp (-(m * (t - a)))) * ‖ψ a‖ₑ +
      ∫⁻ u in Icc a t, ENNReal.ofReal (Real.exp (-(m * (t - u)))) * ‖R u + (m : ℂ) * ψ u‖ₑ := by
  rw [bobylev_duhamel (m := m) hR hψ hat htb]
  refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [eNorm_mul, bobylev_enorm_exp]
  · refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    congr 1
    funext u
    rw [eNorm_mul, bobylev_enorm_exp]

/-! ### The right side of (4.1) without the damping term -/

/-- Removing the damping term `p = k` from the loss of (4.1). -/
theorem bobylev_rhs_damped_le {F : ℝ → Lattice → Vel → ℂ} {u : ℝ} {k : Lattice} {η : Vel}
    (hsum : Summable fun p => F u p η * F u (k - p) 0) :
    ‖bobylevRhs F k u η + F u k η * F u 0 0‖ₑ ≤
      ∑' p, (‖∫ σ, F u p (postV η 0 σ.val) * F u (k - p) (postW η 0 σ.val) ∂scattering‖ₑ +
        if p = k then 0 else ‖F u p η * F u (k - p) 0‖ₑ) := by
  have hsplit := hsum.tsum_eq_add_tsum_ite k
  rw [sub_self] at hsplit
  unfold bobylevRhs bobylevLoss
  rw [hsplit, tsum_add]
  have : bobylevGain F k u η - (F u k η * F u 0 0 +
      ∑' p, if p = k then 0 else F u p η * F u (k - p) 0) + F u k η * F u 0 0 =
      bobylevGain F k u η - ∑' p, if p = k then 0 else F u p η * F u (k - p) 0 := by ring
  rw [this]
  refine (eNorm_sub_le).trans (add_le_add ?_ ?_)
  · exact eNorm_tsum_le_tsum_eNorm
  · refine eNorm_tsum_le_tsum_eNorm.trans (le_of_eq ?_)
    congr 1
    funext p
    split_ifs <;> simp

private theorem bobylev_majorantND_mono {Ψ Ψ' : Lattice → Vel → ℝ≥0∞} (h : ∀ p ζ, Ψ p ζ ≤ Ψ' p ζ)
    (k : Lattice) (s : ℝ) (η : Vel) : bobylevMajorantND Ψ k s η ≤ bobylevMajorantND Ψ' k s η := by
  unfold bobylevMajorantND
  refine tsum_le_tsum fun p => add_le_add ?_ ?_
  · exact lintegral_mono fun σ => mul_le_mul' (h _ _) (h _ _)
  · split_ifs
    · exact le_rfl
    · exact mul_le_mul' (h _ _) (h _ _)

/-- The majorant is homogeneous of degree two in its input. -/
theorem bobylev_majorantND_smul (c : ℝ≥0∞) (hc : c ≠ ⊤) (Ψ : Lattice → Vel → ℝ≥0∞) (k : Lattice)
    (s : ℝ) (η : Vel) :
    bobylevMajorantND (fun p ζ => c * Ψ p ζ) k s η = c ^ 2 * bobylevMajorantND Ψ k s η := by
  unfold bobylevMajorantND
  rw [← ENNReal.tsum_mul_left]
  congr 1
  funext p
  have : ∀ a b : ℝ≥0∞, c * a * (c * b) = c ^ 2 * (a * b) := fun a b => by ring
  simp_rw [this]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc), mul_add]
  split_ifs <;> simp

/-- The rhs of (4.1) without damping is bounded by the majorant without damping. -/
theorem bobylev_rhs_damped_le_majorant {F : ℝ → Lattice → Vel → ℂ} {Ψ : Lattice → Vel → ℝ≥0∞}
    {u : ℝ} (hF : ∀ p ζ, ‖F u p (ζ + τ u • Kf p)‖ₑ ≤ Ψ p ζ) {k : Lattice} {η : Vel}
    (hsum : Summable fun p => F u p η * F u (k - p) 0) :
    ‖bobylevRhs F k u η + F u k η * F u 0 0‖ₑ ≤ bobylevMajorantND Ψ k u η := by
  have hF' : ∀ p η, ‖F u p η‖ₑ ≤ Ψ p (η - τ u • Kf p) := fun p η => by
    simpa using hF p (η - τ u • Kf p)
  refine (bobylev_rhs_damped_le hsum).trans (tsum_le_tsum fun p => add_le_add ?_ ?_)
  · refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun σ => ?_)
    rw [eNorm_mul]
    exact mul_le_mul' (hF' _ _) (hF' _ _)
  · split_ifs
    · exact le_rfl
    · rw [eNorm_mul]
      refine mul_le_mul' (hF' _ _) ?_
      simpa using hF' (k - p) 0

/-- `∑_p b_p b_{k-p} < ∞`. -/
theorem bobylev_summable_conv (k : Lattice) : Summable fun p : Lattice => bk p * bk (k - p) := by
  have h2 := lattice_sums_sobolev.2
  have h3 : Summable fun p : Lattice => bk (k - p) ^ 2 :=
    (Equiv.subLeft k).summable_iff.mpr h2
  refine Summable.of_nonneg_of_le (fun p => (mul_pos (bk_pos p) (bk_pos _)).le)
    (fun p => ?_) (h2.add h3)
  nlinarith [sq_nonneg (bk p - bk (k - p)), bk_pos p, bk_pos (k - p)]

/-- Summability of the loss of (4.1) under majorant bounds. -/
theorem bobylev_loss_summable {F : ℝ → Lattice → Vel → ℂ} {c u : ℝ} {k : Lattice} {η : Vel}
    (hF : ∀ p ξ, ‖F u p ξ‖ ≤ c * bk p) :
    Summable fun p => F u p η * F u (k - p) 0 := by
  refine Summable.of_norm_bounded ((bobylev_summable_conv k).mul_left (c ^ 2)) fun p => ?_
  rw [norm_mul]
  have h1 := hF p η
  have h2 := hF (k - p) 0
  have hn1 := norm_nonneg (F u p η)
  have hn2 := norm_nonneg (F u (k - p) 0)
  calc ‖F u p η‖ * ‖F u (k - p) 0‖ ≤ (c * bk p) * (c * bk (k - p)) :=
        mul_le_mul h1 h2 hn2 (hn1.trans h1)
    _ = c ^ 2 * (bk p * bk (k - p)) := by ring

/-! ### Bobylev's formula for the continuation -/

/-- Bobylev's formula (4.1) in integrated form for the solutions of §5.
For a solution on `[a,b]` with `a ≥ 2`, the moving-frame coefficient
`u ↦ φ_k(u, ζ + τ(u)K_k)` has increments given by the time integral of the
right side of (4.1) (for `f` itself, so without the amplitude), which is
integrable. We integrate the mild equation along the free lines against
`e^{-i(K_k·x+η·v)}` over `𝕋³ × ℝ³` (free transport becomes the shift of `η` in
the moving frame), the Fourier transform of the gain by the σ-representation
and the exchange of relative directions, and of the loss as a convolution in
`k`; the sums and the time integrals converge absolutely by the Fourier bound
`normF`, `∑ b_p b_{k-p} < ∞`, and the density and profile bounds. -/
theorem bobylev_bobylev {d a b E : ℝ} {f₀ : Vel → Vel → ℝ} {G : Gas} (_hd : 0 < d) (ha : 2 ≤ a)
    (hG : SolBetween d a b E f₀ G) (k : Lattice) (ζ : Vel) {s t : ℝ} (hs : a ≤ s)
    (hst : s ≤ t) (ht : t ≤ b) :
    IntegrableOn (fun u => bobylevRhs (bobylevCoef G) k u (ζ + τ u • Kf k)) (Icc s t) ∧
    fourierSlice (G t) k (ζ + τ t • Kf k) - fourierSlice (G s) k (ζ + τ s • Kf k) =
      ∫ u in Icc s t, bobylevRhs (bobylevCoef G) k u (ζ + τ u • Kf k) := by
  exact bobylevInt_bobylev ha hG k ζ hs hst ht

end BoltzmannBlowup.Torus
