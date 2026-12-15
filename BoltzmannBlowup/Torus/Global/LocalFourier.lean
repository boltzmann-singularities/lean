module

public import BoltzmannBlowup.Torus.Global.LocalCore
public import BoltzmannBlowup.Torus.Global.LocalSigned
public import BoltzmannBlowup.Torus.Fourier.BobylevInput
public import BoltzmannBlowup.Torus.Fourier.TimeTwo
public import BoltzmannBlowup.Torus.Fourier.Estimates
public import BoltzmannBlowup.Torus.Conservation.EntropyTransport
public import BoltzmannBlowup.Torus.Datum.Properties

/-!
# The Fourier bound for the local solution

The Fourier bound `eq:four` (4.3) on the local solution of §5.1
(`sec:global`). The unscaled signed iterates
`F_n = localFourierUnscale t₀ l (localFourierIter l f₀ n)` satisfy
`ψ_k(F_{n+1})(t,ζ) = φ_k(f₀)(ζ + τ(t₀)K_k) + ∫_{t₀}^t (rhs of (4.1) for F_n) ds`.
Free transport is a shift in the moving frame (`localFourier_phi_transport`),
and the integral term is Bobylev's formula `eq:bob` (`localFourier_psi_source`).
By the weighted supremum estimate `bilinear_sup` on `[t₀, t₀ + 2l]` the bound
`⟨ζ⟩⁶ |ψ_k(F_n)| ≤ 2 max(M,1) ε b_k` propagates when
`4 C ε max(M,1) √(2l) ≤ 1`. The iterates converge pointwise to
`localSolution t₀ l f₀` (`localFourier_unscale_tendsto`), and the bound passes
to the limit by dominated convergence.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-! ### Free transport in the moving frame -/

/-- Translation invariance of cell integrals of complex periodic functions. -/
private theorem localFourier_cell_integral_add {G : Vel → ℂ} (hper : ∀ x (k : Lattice), G (x + lat k) = G x)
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
private theorem localFourier_cexp_add (k : Lattice) (x a : Vel) :
    Complex.exp (-(2 * Real.pi * ⟪lat k, x + a⟫ : ℝ) * Complex.I) =
      Complex.exp (-(2 * Real.pi * ⟪lat k, x⟫ : ℝ) * Complex.I) *
        Complex.exp (-(2 * Real.pi * ⟪lat k, a⟫ : ℝ) * Complex.I) := by
  rw [← Complex.exp_add, inner_add_right]
  congr 1
  push_cast; ring

/-- Free transport over a time `c` shifts the velocity frequency by `c K_k`. -/
private theorem localFourier_phi_transport {f : Vel → Vel → ℝ} {B t : ℝ} (hf : SliceBound B t f)
    (hper : ∀ x v (k : Lattice), f (x + lat k) v = f x v) (c : ℝ) (k : Lattice) (η : Vel) :
    phi (fun x v => f (x - c • v) v) k η = phi f k (η + c • Kf k) := by
  have hx : ∀ v, xCoeff (fun x v => f (x - c • v) v) k v =
      Complex.exp (-(2 * Real.pi * ⟪lat k, c • v⟫ : ℝ) * Complex.I) * xCoeff f k v := by
    intro v
    set a := c • v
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
    have hmeas : Measurable G := by
      have hm : Measurable (fun y : Vel => f y v) :=
        hf.measurable.comp (measurable_id.prodMk measurable_const)
      exact (Complex.measurable_exp.comp (by fun_prop)).mul (Complex.measurable_ofReal.comp hm)
    have hnorm : ∀ y, ‖G y‖ = |f y v| := fun y => by
      simp only [hG, norm_mul, norm_cexp_neg_mul_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    have hi : Integrable G (volume.restrict cell) := by
      refine Integrable.mono' (((W_cell_integrable t).1 v).const_mul B)
        hmeas.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      rw [hnorm]; exact hf.bound y v
    have hi' : Integrable (fun y => G (y + -a)) (volume.restrict cell) := by
      refine Integrable.mono' (((W_cell_integrable (t + c)).1 v).const_mul B)
        (hmeas.comp (measurable_add_const _)).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [hnorm]
      refine (hf.bound _ v).trans_eq ?_
      have h := W_transported (t + c) t y v
      simp only [flight, add_sub_cancel_left] at h
      rw [← sub_eq_add_neg, h]
    have h := localFourier_cell_integral_add hGper (-a) hi hi'
    unfold xCoeff
    have e1 : ∀ y, G (y + -a) = Complex.exp (-(2 * Real.pi * ⟪lat k, y⟫ : ℝ) * Complex.I) *
        (f (y - c • v) v : ℂ) := fun y => by
      simp only [hG, ← sub_eq_add_neg, sub_add_cancel, a]
    have e2 : ∀ y, G y = Complex.exp (-(2 * Real.pi * ⟪lat k, a⟫ : ℝ) * Complex.I) *
        (Complex.exp (-(2 * Real.pi * ⟪lat k, y⟫ : ℝ) * Complex.I) * (f y v : ℂ)) := fun y => by
      simp only [hG, localFourier_cexp_add]; ring
    simp only [e1, e2, integral_const_mul] at h
    exact h
  unfold phi
  congr 1
  funext v
  rw [hx, ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [Kf, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm v (lat k)]
  push_cast; ring

/-! ### Dominated convergence at a fixed time -/

/-- Dominated convergence of `φ_k` for slices bounded by the weight at a fixed time. -/
private theorem localFourier_phi_tendsto {C t : ℝ} {G : ℕ → Vel → Vel → ℝ} {g : Vel → Vel → ℝ}
    (hG : ∀ n, SliceBound C t (G n)) (_hg : SliceBound C t g)
    (hlim : ∀ x v, Tendsto (fun n => G n x v) atTop (𝓝 (g x v))) (k : Lattice) (η : Vel) :
    Tendsto (fun n => phi (G n) k η) atTop (𝓝 (phi g k η)) := by
  have hx : ∀ v, Tendsto (fun n => xCoeff (G n) k v) atTop (𝓝 (xCoeff g k v)) := by
    intro v
    refine tendsto_integral_of_dominated_convergence (fun x => C * W t x v)
      (fun n => ((hG n).xInt_integrable k v).aestronglyMeasurable)
      (((W_cell_integrable t).1 v).const_mul C)
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · change ‖xInt (G n) k v x‖ ≤ _
      unfold xInt
      rw [norm_mul, norm_cexp_neg_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (hG n).bound x v
    · exact ((Complex.continuous_ofReal.tendsto _).comp (hlim x v)).const_mul _
  refine tendsto_integral_of_dominated_convergence (fun v => C * ∫ x in cell, W t x v)
    (fun n => ((hG n).vInt_integrable k η).aestronglyMeasurable)
    ((W_cell_integrable t).2.const_mul C)
    (fun n => Eventually.of_forall fun v => ?_) (Eventually.of_forall fun v => ?_)
  · change ‖vInt (G n) k η v‖ ≤ _
    unfold vInt
    rw [norm_mul, norm_cexp_neg_mul_I, one_mul]
    exact (hG n).xCoeff_norm_le k v
  · exact (hx v).const_mul _

/-! ### Conversions between the bounds -/

private theorem localFourier_smul_lat (u : ℝ) (k : Lattice) : (u * (2 * Real.pi)) • lat k = u • Kf k := by
  rw [Kf, smul_smul]

private theorem localFourier_weight_cancel (ζ : Vel) : bracket ζ ^ 6 * bracket ζ ^ (-6 : ℝ) = 1 := by
  rw [Real.rpow_neg (bracket_pos ζ).le]
  norm_cast
  exact mul_inv_cancel₀ (pow_pos (bracket_pos ζ) 6).ne'

/-- A weighted bound with constant `c ≤ c'`, `0 ≤ c'`, gives the majorant `c' b_p ⟨ζ⟩^{-6}`. -/
private theorem localFourier_enorm_le {z : ℂ} {c c' : ℝ} {p : Lattice} {ζ : Vel}
    (h : bracket ζ ^ 6 * ‖z‖ ≤ c * bB p) (hcc : c ≤ c') (hc' : 0 ≤ c') :
    ‖z‖ₑ ≤ ENNReal.ofReal c' * supWeight p ζ := by
  have hb : 0 < bracket ζ ^ 6 := pow_pos (bracket_pos ζ) 6
  have hB : 0 < bB p := bk_eq_bB p ▸ bk_pos p
  have hr : 0 < bracket ζ ^ (-6 : ℝ) := Real.rpow_pos_of_pos (bracket_pos ζ) _
  rw [supWeight, ← ENNReal.ofReal_mul hc', ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have hw := localFourier_weight_cancel ζ
  rw [bk_eq_bB]
  have h2 : c * bB p ≤ c' * bB p := mul_le_mul_of_nonneg_right hcc hB.le
  have h3 : ‖z‖ = bracket ζ ^ 6 * ‖z‖ * bracket ζ ^ (-6 : ℝ) := by
    rw [mul_comm (bracket ζ ^ 6), mul_assoc, hw, mul_one]
  rw [h3]
  calc bracket ζ ^ 6 * ‖z‖ * bracket ζ ^ (-6 : ℝ) ≤ c' * bB p * bracket ζ ^ (-6 : ℝ) :=
        mul_le_mul_of_nonneg_right (h.trans h2) hr.le
    _ = c' * (bB p * bracket ζ ^ (-6 : ℝ)) := by ring

/-- The majorant bound gives the weighted bound. -/
private theorem localFourier_of_enorm_le {z : ℂ} {c : ℝ} {p : Lattice} {ζ : Vel} (hc : 0 ≤ c)
    (h : ‖z‖ₑ ≤ ENNReal.ofReal c * supWeight p ζ) : bracket ζ ^ 6 * ‖z‖ ≤ c * bB p := by
  have hb : 0 < bracket ζ ^ 6 := pow_pos (bracket_pos ζ) 6
  have hr : 0 < bracket ζ ^ (-6 : ℝ) := Real.rpow_pos_of_pos (bracket_pos ζ) _
  have hk := bk_pos p
  rw [supWeight, ← ENNReal.ofReal_mul hc, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have hw := localFourier_weight_cancel ζ
  rw [← bk_eq_bB]
  calc bracket ζ ^ 6 * ‖z‖ ≤ bracket ζ ^ 6 * (c * (bk p * bracket ζ ^ (-6 : ℝ))) :=
        mul_le_mul_of_nonneg_left h hb.le
    _ = c * bk p * (bracket ζ ^ 6 * bracket ζ ^ (-6 : ℝ)) := by ring
    _ = c * bk p := by rw [hw, mul_one]

/-! ### The induction on the signed iterates -/

namespace LocalSolSetup

variable {d A M Cd Cg t₀ l : ℝ} {f₀ : Vel → Vel → ℝ}

/-- The datum is a slice bounded by `A ε W(t₀)`. -/
private theorem localFourier_datum_slice (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) :
    SliceBound (A * d) t₀ f₀ where
  measurable := hs.data.continuous.measurable
  bound x v := by
    rw [abs_of_pos (hs.data.pos x v)]; exact hs.data.le_W x v

/-- The transported datum is a slice bounded by `A ε W(t)`. -/
private theorem localFourier_transport_slice (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (t : ℝ) :
    SliceBound (A * d) t (fun x v => f₀ (x - (t - t₀) • v) v) where
  measurable := (hs.data.continuous.comp (show Continuous (fun p : Vel × Vel =>
    (p.1 - (t - t₀) • p.2, p.2)) by fun_prop)).measurable
  bound x v := by
    rw [abs_of_pos (hs.data.pos _ v)]
    refine (hs.data.le_W _ v).trans_eq ?_
    rw [← W_transported t t₀ x v]
    rfl

/-- The unscaled iterates are slices bounded by `2 A ε W(t)`. -/
private theorem localFourier_iter_slice (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (n : ℕ) (t : ℝ) :
    SliceBound (2 * A * d) t (localFourierUnscale t₀ l (localFourierIter l f₀ n) t) where
  measurable := (hs.localFourier_unscale_borel n).comp (measurable_const.prodMk measurable_id)
  bound x v := hs.localFourier_unscale_bound (hs.localFourier_iter_ball n) t x v

/-- The local solution is a slice bounded by `2 A ε W(t)`. -/
private theorem localFourier_sol_slice (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (t : ℝ) :
    SliceBound (2 * A * d) t (localSolution t₀ l f₀ t) where
  measurable := hs.borel.comp (f := fun p : Vel × Vel => (t, p)) (by fun_prop)
  bound x v := hs.localFourier_unscale_bound hs.localFourier_scaled_sball t x v

/-- The source part of an unscaled iterate. -/
private theorem localFourier_source_slice (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc t₀ (t₀ + 2 * l)) :
    SliceBound (2 * A * d + A * d) t
      (fun x v => localFourierSource t₀ (localFourierUnscale t₀ l (localFourierIter l f₀ n)) t x v) := by
  have he : ∀ x v, localFourierSource t₀ (localFourierUnscale t₀ l (localFourierIter l f₀ n)) t x v =
      localFourierUnscale t₀ l (localFourierIter l f₀ (n + 1)) t x v - f₀ (x - (t - t₀) • v) v := fun x v => by
    rw [hs.localFourier_unscale_succ n ht]; ring
  have h1 := hs.localFourier_iter_slice (n + 1) t
  have h2 := hs.localFourier_transport_slice t
  refine ⟨?_, fun x v => ?_⟩
  · simp only [he]
    exact h1.measurable.sub h2.measurable
  · rw [he, add_mul]
    exact (abs_sub _ _).trans (add_le_add (h1.bound x v) (h2.bound x v))

/-- The moving-frame coefficients of the next iterate. -/
private theorem localFourier_psi_succ (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc t₀ (t₀ + 2 * l)) (k : Lattice) (ζ : Vel) :
    psi (localFourierUnscale t₀ l (localFourierIter l f₀ (n + 1))) k t ζ =
      phi f₀ k (ζ + τ t₀ • Kf k) + ∫ s in Icc t₀ t,
        bobylevRhs (coef (localFourierUnscale t₀ l (localFourierIter l f₀ n))) k s (ζ + τ s • Kf k) := by
  have he : localFourierUnscale t₀ l (localFourierIter l f₀ (n + 1)) t = fun x v =>
      f₀ (x - (t - t₀) • v) v + localFourierSource t₀ (localFourierUnscale t₀ l (localFourierIter l f₀ n)) t x v := by
    funext x v; exact hs.localFourier_unscale_succ n ht x v
  have hsrc := localFourier_psi_source (C := 2 * A * d) (T := t₀ + 2 * l) hs.ht₀ (hs.localFourier_unscale_borel n)
    (hs.localFourier_unscale_periodic n) (fun s _ x v => hs.localFourier_unscale_bound (hs.localFourier_iter_ball n) s x v)
    k ht ζ
  unfold psi at hsrc ⊢
  rw [he, phi_add (hs.localFourier_transport_slice t) (hs.localFourier_source_slice n ht), hsrc,
    localFourier_phi_transport hs.localFourier_datum_slice (fun x v j => hs.data.periodic x v j)]
  congr 2
  rw [add_assoc, ← add_smul]
  congr 2
  simp only [τ]; ring

/-- The datum in the moving frame at time `t₀`. -/
private theorem localFourier_datum_enorm (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) (k : Lattice) (ζ : Vel) :
    ‖phi f₀ k (ζ + τ t₀ • Kf k)‖ₑ ≤ ENNReal.ofReal (max M 1 * d) * supWeight k ζ := by
  have h := hs.data.fourier k (ζ + τ t₀ • Kf k)
  rw [localFourier_smul_lat, add_sub_cancel_right, fourierSlice_eq_phi hs.localFourier_datum_slice] at h
  exact localFourier_enorm_le h (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.hd.le)
    (mul_nonneg (le_trans zero_le_one (le_max_right _ _)) hs.hd.le)

/-- The bound `⟨ζ⟩⁶ |ψ_k(F_n)| ≤ 2 max(M,1) ε b_k` for all unscaled iterates. -/
private theorem localFourier_iter_fourier (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) {C : ℝ} (hC : 0 ≤ C)
    (hbil : ∀ k ζ, ∫⁻ s in Icc t₀ (t₀ + 2 * l), bobylevMajorant supWeight k s (ζ + τ s • Kf k) ≤
      ENNReal.ofReal (C * Real.sqrt (2 * l) * bk k * bracket ζ ^ (-6 : ℝ)))
    (hsm : 4 * max M 1 * d * C * Real.sqrt (2 * l) ≤ 1) (n : ℕ) :
    ∀ t ∈ Icc t₀ (t₀ + 2 * l), ∀ k ζ,
      ‖psi (localFourierUnscale t₀ l (localFourierIter l f₀ n)) k t ζ‖ₑ ≤
        ENNReal.ofReal (2 * max M 1 * d) * supWeight k ζ := by
  set M₁ := max M 1 with hM₁
  have hM₁ : 1 ≤ M₁ := le_max_right _ _
  have hd := hs.hd
  induction n with
  | zero =>
    intro t _ k ζ
    have h0 : localFourierUnscale t₀ l (localFourierIter l f₀ 0) t = fun x v => l⁻¹ * (0 : ℝ) := rfl
    simp only [psi, h0, mul_zero, phi, xCoeff, Complex.ofReal_zero, integral_zero, eNorm_zero,
      zero_le]
  | succ n ih =>
    intro t ht k ζ
    set Ψ : Lattice → Vel → ℝ≥0∞ := fun p ζ => ENNReal.ofReal (2 * M₁ * d) * supWeight p ζ
    rw [hs.localFourier_psi_succ n ht k ζ]
    have hrhs : ∀ s ∈ Icc t₀ t, ‖bobylevRhs (coef (localFourierUnscale t₀ l (localFourierIter l f₀ n))) k s
        (ζ + τ s • Kf k)‖ₑ ≤ bobylevMajorant Ψ k s (ζ + τ s • Kf k) := fun s hs' =>
      bobylevRhs_enorm_le (fun p ξ => ih s ⟨hs'.1, hs'.2.trans ht.2⟩ p ξ) k _
    have hint : ‖∫ s in Icc t₀ t, bobylevRhs (coef (localFourierUnscale t₀ l (localFourierIter l f₀ n))) k s
        (ζ + τ s • Kf k)‖ₑ ≤ ENNReal.ofReal (2 * M₁ * d) ^ 2 *
          ENNReal.ofReal (C * Real.sqrt (2 * l) * bk k * bracket ζ ^ (-6 : ℝ)) := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      refine (setLIntegral_mono' measurableSet_Icc hrhs).trans ?_
      refine (lintegral_mono_set (Icc_subset_Icc le_rfl ht.2)).trans ?_
      simp only [Ψ, bobylevMajorant_smul _ ENNReal.ofReal_ne_top]
      rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
      exact mul_le_mul' le_rfl (hbil k ζ)
    refine (eNorm_add_le _ _).trans ((add_le_add (hs.localFourier_datum_enorm k ζ) hint).trans ?_)
    have hr : 0 ≤ bracket ζ ^ (-6 : ℝ) := (Real.rpow_pos_of_pos (bracket_pos ζ) _).le
    have hk := bk_pos k
    have hsq := Real.sqrt_nonneg (2 * l)
    set x := bk k * bracket ζ ^ (-6 : ℝ) with hx
    have hx0 : 0 ≤ x := by positivity
    rw [supWeight, ← hx, show C * Real.sqrt (2 * l) * bk k * bracket ζ ^ (-6 : ℝ) =
      C * Real.sqrt (2 * l) * x by rw [hx]; ring,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have key : (2 * M₁ * d) ^ 2 * (C * Real.sqrt (2 * l)) ≤ M₁ * d := by
      have : (2 * M₁ * d) ^ 2 * (C * Real.sqrt (2 * l)) =
          M₁ * d * (4 * M₁ * d * C * Real.sqrt (2 * l)) := by ring
      rw [this]
      have hMd : 0 ≤ M₁ * d := by positivity
      calc M₁ * d * (4 * M₁ * d * C * Real.sqrt (2 * l)) ≤ M₁ * d * 1 :=
            mul_le_mul_of_nonneg_left hsm hMd
        _ = M₁ * d := mul_one _
    have : M₁ * d * x + (2 * M₁ * d) ^ 2 * (C * Real.sqrt (2 * l) * x) =
        (M₁ * d + (2 * M₁ * d) ^ 2 * (C * Real.sqrt (2 * l))) * x := by ring
    rw [this]
    have h2 : M₁ * d + (2 * M₁ * d) ^ 2 * (C * Real.sqrt (2 * l)) ≤ 2 * M₁ * d := by linarith
    exact mul_le_mul_of_nonneg_right h2 hx0

/-- The Fourier bound of the local solution. -/
private theorem localFourier_fourier (hs : LocalSolSetup d A M Cd Cg t₀ l f₀) {C : ℝ} (hC : 0 ≤ C)
    (hbil : ∀ k ζ, ∫⁻ s in Icc t₀ (t₀ + 2 * l), bobylevMajorant supWeight k s (ζ + τ s • Kf k) ≤
      ENNReal.ofReal (C * Real.sqrt (2 * l) * bk k * bracket ζ ^ (-6 : ℝ)))
    (hsm : 4 * max M 1 * d * C * Real.sqrt (2 * l) ≤ 1) :
    ∀ t ∈ Icc t₀ (t₀ + 2 * l), FourierBound (2 * max M 1 * d) (localSolution t₀ l f₀ t) t := by
  intro t ht k η
  set ζ := η - τ t • Kf k with hζ
  have hη : η = ζ + τ t • Kf k := by rw [hζ, sub_add_cancel]
  have hlim := localFourier_phi_tendsto (fun n => hs.localFourier_iter_slice n t) (hs.localFourier_sol_slice t)
    (fun x v => hs.localFourier_unscale_tendsto t x v) k η
  have hbd : ‖phi (localSolution t₀ l f₀ t) k η‖ₑ ≤ ENNReal.ofReal (2 * max M 1 * d) * supWeight k ζ := by
    refine le_of_tendsto' ((continuous_eNorm.tendsto _).comp hlim) fun n => ?_
    have h := hs.localFourier_iter_fourier hC hbil hsm n t ht k ζ
    unfold psi at h
    rwa [← hη] at h
  have hc : 0 ≤ 2 * max M 1 * d :=
    mul_nonneg (mul_nonneg zero_le_two (le_trans zero_le_one (le_max_right _ _))) hs.hd.le
  rw [localFourier_smul_lat, ← hζ, fourierSlice_eq_phi (hs.localFourier_sol_slice t)]
  exact localFourier_of_enorm_le hc hbd

end LocalSolSetup

/-- §5.1, Fourier norm. For small `l` the local solution has a finite Fourier norm
(4.3) on `[t₀, t₀ + 2l]`: the signed iterates of the local problem satisfy the
bound `⟨ζ⟩⁶ |ψ_k| ≤ 2 max(M,1) ε b_k` for `4Cε max(M,1) √(2l) ≤ 1`, by Bobylev's
formula (`localFourier_psi_source`) and the weighted supremum estimate (`bilinear_sup`),
and they converge pointwise to the local solution. -/
theorem localSol_fourier (d A M : ℝ) (hd : 0 < d) : ∃ h₅ : ℝ, 0 < h₅ ∧ ∀ l : ℝ, 0 < l → l ≤ h₅ →
    ∀ t₀ : ℝ, 2 ≤ t₀ → ∀ f₀ : Vel → Vel → ℝ, LocalData d A M t₀ f₀ →
      ∃ M' : ℝ, ∀ t ∈ Icc t₀ (t₀ + 2 * l), FourierBound (M' * d) (localSolution t₀ l f₀ t) t := by
  obtain ⟨Cd, hCd, hden⟩ := localSol_density_late
  obtain ⟨Cg, hCg, hgain⟩ := localSol_gain_late
  obtain ⟨C, hC, hbil⟩ := bilinear_sup
  have hK : 0 < 2 * Cd + 2 * Cg + 1 := by positivity
  have hmA : 0 < max A 1 := lt_max_of_lt_right one_pos
  set M₁ := max M 1 with hM₁
  have hM₁p : 0 < M₁ := lt_max_of_lt_right one_pos
  set l₀ := 1 / (16 * (max A 1 * d) * (2 * Cd + 2 * Cg + 1)) with hl₀
  have hl₀pos : 0 < l₀ := by positivity
  set q := 1 / (4 * M₁ * d * (C + 1)) with hq
  have hqpos : 0 < q := by positivity
  set hF := q ^ 2 / 2 with hhF
  have hFpos : 0 < hF := by positivity
  refine ⟨min l₀ (min 1 hF), lt_min hl₀pos (lt_min one_pos hFpos), fun l hl hlh t₀ ht₀ f₀ hf₀ => ?_⟩
  have hl0 : l ≤ l₀ := hlh.trans (min_le_left _ _)
  have hl1 : l ≤ 1 := hlh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlF : l ≤ hF := hlh.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hA := hf₀.localSol_A_pos hd
  have hsmall : 16 * (l * A * d) * (2 * Cd + 2 * Cg + 1) ≤ 1 := by
    have e : 16 * (l₀ * max A 1 * d) * (2 * Cd + 2 * Cg + 1) = 1 := by
      rw [hl₀]; field_simp
    refine le_trans ?_ e.le
    gcongr
    exact le_max_left _ _
  have hs : LocalSolSetup d A M Cd Cg t₀ l f₀ :=
    ⟨hd, ht₀, hl, hCd.le, hCg.le, hden, hgain, hf₀, hsmall⟩
  have hsqrt : Real.sqrt (2 * l) ≤ q := by
    calc Real.sqrt (2 * l) ≤ Real.sqrt (q ^ 2) := Real.sqrt_le_sqrt (by rw [hhF] at hlF; linarith)
      _ = q := Real.sqrt_sq hqpos.le
  have hsm : 4 * max M 1 * d * C * Real.sqrt (2 * l) ≤ 1 := by
    rw [← hM₁]
    have h4 : 0 ≤ 4 * M₁ * d * C := by positivity
    calc 4 * M₁ * d * C * Real.sqrt (2 * l) ≤ 4 * M₁ * d * C * q :=
          mul_le_mul_of_nonneg_left hsqrt h4
      _ = C / (C + 1) := by rw [hq]; field_simp
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨2 * max M 1, fun t ht => ?_⟩
  exact hs.localFourier_fourier hC (fun k ζ => hbil t₀ (2 * l) (by positivity) (by linarith) k ζ) hsm
    t ht

end BoltzmannBlowup.Torus
