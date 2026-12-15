module

public import BoltzmannBlowup.Torus.Fourier.HolderLattice
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Complex.OperatorNorm

/-!
# The Hölder endpoint for Fourier series (§4.4, `eq:holder`)

A continuous `ℤ³`-periodic function `u` with spatial Fourier coefficients
`|c_k| ≤ A d_k` is the sum of its absolutely convergent Fourier series
(uniqueness of Fourier coefficients on the torus, from Mathlib's
`UnitAddTorus`). Since `∑ n_k² d_k < ∞` the series may be differentiated
twice term by term, and since
`∑_k |k|² min(1, h|k|) d_k ≲ h^{1/2}` (`endpoint_lattice_holder`) the second
derivatives are `1/2`-Hölder; hence `‖u‖_{C^{2,1/2}} ≲ A`
(`endpoint_holder_of_coeff`). This is the uniform `C^{2,1/2}` endpoint bound of Theorem 1
(`theo:main`), the borderline case of (1.4).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-! ### Characters -/

/-- The character `e_k(x) = exp(2πi k·x)`. -/
def endpointChar (k : Lattice) (x : Vel) : ℂ :=
  Complex.exp (((2 * Real.pi * ⟪lat k, x⟫ : ℝ) : ℂ) * Complex.I)

private def endpointE (s : ℝ) : ℂ := Complex.exp ((s : ℂ) * Complex.I)

private theorem endpointE_hasDerivAt (s : ℝ) : HasDerivAt endpointE (endpointE s * Complex.I) s := by
  have := ((hasDerivAt_id s).ofReal_comp.mul_const Complex.I).cexp
  simp only [id, Complex.ofReal_one, one_mul] at this
  convert this using 1 <;> rfl

private theorem endpointE_iteratedDeriv (j : ℕ) :
    iteratedDeriv j endpointE = fun s => Complex.I ^ j * endpointE s := by
  induction j with
  | zero => funext s; simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    rw [((endpointE_hasDerivAt s).const_mul (Complex.I ^ j)).deriv, pow_succ]
    ring

private theorem endpointE_contDiff (n : ℕ) : ContDiff ℝ n endpointE := by
  unfold endpointE
  exact Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

private theorem endpointE_norm (j : ℕ) (s : ℝ) : ‖iteratedFDeriv ℝ j endpointE s‖ = 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, endpointE_iteratedDeriv]
  simp only [endpointE, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  exact Complex.norm_exp_ofReal_mul_I s

/-- The phase `x ↦ 2π k·x`. -/
private def endpointPhase (k : Lattice) : Vel →L[ℝ] ℝ := (2 * Real.pi) • innerSL ℝ (lat k)

private theorem endpointPhase_norm (k : Lattice) : ‖endpointPhase k‖ ≤ 2 * Real.pi * ‖lat k‖ := by
  unfold endpointPhase
  refine (norm_smul_le (2 * Real.pi) (innerSL ℝ (lat k))).trans (le_of_eq ?_)
  rw [innerSL_apply_norm, Real.norm_eq_abs, abs_of_pos (by positivity)]

private theorem endpointChar_eq (k : Lattice) : endpointChar k = endpointE ∘ endpointPhase k := by
  funext x
  simp [endpointChar, endpointE, endpointPhase]

/-- The character `x ↦ e^{2πik·x}` is smooth. -/
theorem endpointChar_contDiff (k : Lattice) (n : ℕ) : ContDiff ℝ n (endpointChar k) := by
  rw [endpointChar_eq]
  exact (endpointE_contDiff n).comp (endpointPhase k).contDiff

/-- `‖D^j e_k‖ ≤ (2π|k|)^j`. -/
theorem endpointChar_iteratedFDeriv_le (k : Lattice) (j : ℕ) (x : Vel) :
    ‖iteratedFDeriv ℝ j (endpointChar k) x‖ ≤ (2 * Real.pi * ‖lat k‖) ^ j := by
  rw [endpointChar_eq, ContinuousLinearMap.iteratedFDeriv_comp_right (endpointPhase k)
    (endpointE_contDiff j) x le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [endpointE_norm, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (norm_nonneg _) (endpointPhase_norm k) j

/-- The second derivatives of `e_k` are Lipschitz with constant `(2π|k|)³`. -/
private theorem endpointChar_second_lipschitz (k : Lattice) (x y : Vel) :
    ‖iteratedFDeriv ℝ 2 (endpointChar k) x - iteratedFDeriv ℝ 2 (endpointChar k) y‖ ≤
      (2 * Real.pi * ‖lat k‖) ^ 3 * ‖x - y‖ := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ 2 (endpointChar k)) :=
    (endpointChar_contDiff k 3).differentiable_iteratedFDeriv (by norm_num)
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd z)
    (fun z _ => by rw [norm_fderiv_iteratedFDeriv]; exact endpointChar_iteratedFDeriv_le k 3 z)
    (mem_univ y) (mem_univ x)

/-! ### Fourier reconstruction -/

/-- The projection `ℝ³ → 𝕋³`. -/
private abbrev endpointProj (y : Fin 3 → ℝ) : UnitAddTorus (Fin 3) := fun i => (y i : UnitAddCircle)

private theorem endpointProj_isOpenQuotientMap : IsOpenQuotientMap endpointProj :=
  IsOpenQuotientMap.piMap (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)

private theorem endpointProj_eq {a b : Fin 3 → ℝ} (h : endpointProj a = endpointProj b) :
    ∃ m : Lattice, ∀ i, a i = b i + m i := by
  have : ∀ i, ∃ n : ℤ, a i = b i + n := by
    intro i
    have hi := congrFun h i
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hi)
    refine ⟨-n, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hn
    push_cast
    linarith
  choose m hm using this
  exact ⟨m, hm⟩

private theorem endpoint_lift (u : Vel → ℝ) (hu : Continuous u)
    (hper : ∀ x (k : Lattice), u (x + lat k) = u x) :
    ∃ U : C(UnitAddTorus (Fin 3), ℂ), ∀ y, U (endpointProj y) = (u (WithLp.toLp 2 y) : ℂ) := by
  have hq := endpointProj_isOpenQuotientMap
  have surj := hq.surjective
  set U0 : UnitAddTorus (Fin 3) → ℂ := fun z => (u (WithLp.toLp 2 (Function.surjInv surj z)) : ℂ)
  have hU0 : ∀ y, U0 (endpointProj y) = (u (WithLp.toLp 2 y) : ℂ) := by
    intro y
    obtain ⟨m, hm⟩ := endpointProj_eq (Function.surjInv_eq surj (endpointProj y))
    have : WithLp.toLp 2 (Function.surjInv surj (endpointProj y)) = WithLp.toLp 2 y + lat m := by
      ext i
      simp [lat_apply, hm i]
    simp only [U0]
    rw [this, hper]
  have hc : Continuous U0 := by
    rw [← hq.continuous_comp_iff]
    have : U0 ∘ endpointProj = fun y => (u (WithLp.toLp 2 y) : ℂ) := funext hU0
    rw [this]
    exact Complex.continuous_ofReal.comp (hu.comp (PiLp.continuous_toLp 2 _))
  exact ⟨⟨U0, hc⟩, hU0⟩

private theorem endpoint_mFourier (n : Lattice) (y : Fin 3 → ℝ) :
    UnitAddTorus.mFourier n (endpointProj y) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * (y i : ℂ)) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, endpointProj, fourier_coe_apply]
  rw [← Complex.exp_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

private theorem endpoint_inner_lat (k : Lattice) (y : Fin 3 → ℝ) :
    ⟪lat k, WithLp.toLp 2 y⟫ = ∑ i, (k i : ℝ) * y i := by
  simp [PiLp.inner_apply, lat_apply, mul_comm]

/-- The coefficient `c_k(u) = ∫_cell e^{-2πik·x} u(x) dx`. -/
def endpointCoeff (u : Vel → ℝ) (k : Lattice) : ℂ := xCoeff (fun x _ => u x) k 0

private theorem endpoint_mFourierCoeff (u : Vel → ℝ) (U : C(UnitAddTorus (Fin 3), ℂ))
    (hU : ∀ y, U (endpointProj y) = (u (WithLp.toLp 2 y) : ℂ)) (k : Lattice) :
    UnitAddTorus.mFourierCoeff U k = endpointCoeff u k := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral U k 0]
  set F : Vel → ℂ := fun z => Complex.exp (-(((2 * Real.pi * ⟪lat k, z⟫ : ℝ)) : ℂ) * Complex.I) *
    (u z : ℂ)
  have hint : ∀ x : Fin 3 → ℝ, UnitAddTorus.mFourier (-k) (fun i => (x i : UnitAddCircle)) •
      U (fun i => (x i : UnitAddCircle)) = F (WithLp.toLp 2 x) := by
    intro x
    rw [show (fun i => (x i : UnitAddCircle)) = endpointProj x from rfl, endpoint_mFourier, hU,
      smul_eq_mul]
    simp only [F]
    congr 2
    rw [endpoint_inner_lat]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.neg_apply, Int.cast_neg]
    ring
  simp_rw [hint]
  have hset1 : {x : Fin 3 → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin 3 → ℝ) i) ((0 : Fin 3 → ℝ) i + 1)} =
      univ.pi (fun _ => Ioc (0 : ℝ) 1) := by
    ext x; simp [Set.mem_pi]
  have hset2 : (WithLp.toLp 2 : (Fin 3 → ℝ) → Vel) ⁻¹' cell = univ.pi (fun _ => Ico (0 : ℝ) 1) := by
    ext x; simp [cell, Set.mem_pi]
  have hae : (univ.pi (fun _ => Ioc (0 : ℝ) 1) : Set (Fin 3 → ℝ)) =ᵐ[volume]
      univ.pi (fun _ => Ico (0 : ℝ) 1) :=
    (Measure.univ_pi_Ioc_ae_eq_Icc (f := fun _ => (0 : ℝ)) (g := fun _ => 1)).trans
      (Measure.univ_pi_Ico_ae_eq_Icc (f := fun _ => (0 : ℝ)) (g := fun _ => 1)).symm
  rw [hset1, setIntegral_congr_set hae, ← hset2,
    (PiLp.volume_preserving_toLp (Fin 3)).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding F cell]
  rfl

/-- **Fourier reconstruction**: a continuous periodic function with absolutely summable
coefficients is the sum of its Fourier series. -/
theorem endpoint_fourier_series (u : Vel → ℝ) (hu : Continuous u)
    (hper : ∀ x (k : Lattice), u (x + lat k) = u x) (hs : Summable fun k => ‖endpointCoeff u k‖)
    (x : Vel) : (u x : ℂ) = ∑' k, endpointCoeff u k * endpointChar k x := by
  obtain ⟨U, hU⟩ := endpoint_lift u hu hper
  have hcoef := endpoint_mFourierCoeff u U hU
  have hsum : Summable (UnitAddTorus.mFourierCoeff U) := by
    rw [show UnitAddTorus.mFourierCoeff U = endpointCoeff u from funext hcoef]
    exact hs.of_norm
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum (endpointProj (WithLp.ofLp x))
  rw [hU, WithLp.toLp_ofLp] at h
  rw [← h.tsum_eq]
  refine tsum_congr fun k => ?_
  rw [hcoef, smul_eq_mul, endpoint_mFourier]
  congr 1
  simp only [endpointChar]
  congr 1
  have := endpoint_inner_lat k (WithLp.ofLp x)
  rw [WithLp.toLp_ofLp] at this
  rw [this]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-! ### The Hölder bound -/

private theorem endpoint_norm_lat_le (k : Lattice) : ‖lat k‖ ≤ nk k := by
  unfold nk bracket
  refine Real.le_sqrt_of_sq_le ?_
  linarith

/-- **The Hölder endpoint** (§4.4). A continuous periodic function whose
Fourier coefficients are bounded by `A d_k` is `C²`, and its `C^{2,1/2}` norm
is at most `C A`. -/
theorem endpoint_holder_of_coeff : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Vel → ℝ, Continuous u →
    (∀ x (k : Lattice), u (x + lat k) = u x) → ∀ A : ℝ, 0 ≤ A →
    (∀ k, ‖xCoeff (fun x _ => u x) k 0‖ ≤ A * dk k) →
    ContDiff ℝ 2 u ∧ holderNorm (1 / 2) univ u ≤ ENNReal.ofReal (C * A) := by
  obtain ⟨hsum2, C₀, hC₀, hC₀b⟩ := endpoint_lattice_holder
  have hπ := Real.pi_pos
  have hπ1 : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
  have hsj : ∀ j : ℕ, j ≤ 2 → Summable (fun k : Lattice => dk k * (2 * Real.pi * nk k) ^ j) := by
    intro j hj
    refine Summable.of_nonneg_of_le (fun k => by have := dk_pos k; have := nk_pos k; positivity)
      (fun k => ?_) (hsum2.mul_left ((2 * Real.pi) ^ j))
    have h1 := one_le_nk k
    have := dk_pos k
    have h2 : nk k ^ j ≤ nk k ^ 2 := pow_le_pow_right₀ h1 hj
    calc dk k * (2 * Real.pi * nk k) ^ j = (2 * Real.pi) ^ j * (nk k ^ j * dk k) := by ring
      _ ≤ (2 * Real.pi) ^ j * (nk k ^ 2 * dk k) := by gcongr
  set s : ℕ → ℝ := fun j => ∑' k, dk k * (2 * Real.pi * nk k) ^ j with hsdef
  have hs0 : ∀ j, 0 ≤ s j := fun j => tsum_nonneg fun k => by
    have := dk_pos k; have := nk_pos k; positivity
  set S₂ := ∑' k, nk k ^ 2 * dk k
  have hS₂ : 0 ≤ S₂ := tsum_nonneg fun k => by have := dk_pos k; positivity
  set K := 8 * Real.pi ^ 3 * (C₀ + S₂)
  have hK : 0 ≤ K := by positivity
  refine ⟨s 0 + s 1 + s 2 + K, by linarith [hs0 0, hs0 1, hs0 2], ?_⟩
  intro u hu hper A hA hco
  set c := endpointCoeff u
  have hc : ∀ k, ‖c k‖ ≤ A * dk k := hco
  have hcs : Summable fun k => ‖c k‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hc ?_
    have := (hsj 0 (by norm_num)).mul_left A
    simpa using this
  set T : Lattice → Vel → ℂ := fun k x => c k * endpointChar k x
  have hT : ∀ k, T k = c k • endpointChar k := fun k => by funext x; simp [T, smul_eq_mul]
  have hTd : ∀ (j : ℕ) k x, ‖iteratedFDeriv ℝ j (T k) x‖ ≤ ‖c k‖ * (2 * Real.pi * nk k) ^ j := by
    intro j k x
    rw [hT, iteratedFDeriv_const_smul_apply ((endpointChar_contDiff k j).contDiffAt), norm_smul]
    refine mul_le_mul_of_nonneg_left ((endpointChar_iteratedFDeriv_le k j x).trans ?_) (norm_nonneg _)
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (endpoint_norm_lat_le k) (by positivity)) j
  set v : ℕ → Lattice → ℝ := fun j k => A * (dk k * (2 * Real.pi * nk k) ^ j)
  have hv : ∀ j : ℕ, (j : ℕ∞) ≤ (2 : ℕ∞) → Summable (v j) := fun j hj =>
    (hsj j (by exact_mod_cast hj)).mul_left A
  have h'f : ∀ (j : ℕ) (k : Lattice) (x : Vel), (j : ℕ∞) ≤ (2 : ℕ∞) →
      ‖iteratedFDeriv ℝ j (T k) x‖ ≤ v j k := by
    intro j k x _
    refine (hTd j k x).trans ?_
    have := nk_pos k
    calc ‖c k‖ * (2 * Real.pi * nk k) ^ j ≤ (A * dk k) * (2 * Real.pi * nk k) ^ j :=
          mul_le_mul_of_nonneg_right (hc k) (by positivity)
      _ = v j k := by simp only [v]; ring
  have hTc : ∀ k, ContDiff ℝ (2 : ℕ∞) (T k) := fun k => by
    exact contDiff_const.mul (endpointChar_contDiff k 2)
  set Sf : Vel → ℂ := fun x => ∑' k, T k x
  have hSc : ContDiff ℝ (2 : ℕ∞) Sf := contDiff_tsum hTc hv h'f
  have hD : ∀ j : ℕ, j ≤ 2 → ∀ x,
      iteratedFDeriv ℝ j Sf x = ∑' k, iteratedFDeriv ℝ j (T k) x := fun j hj x =>
    iteratedFDeriv_tsum_apply hTc hv h'f (by exact_mod_cast hj) x
  have hu_eq : u = Complex.reCLM ∘ Sf := by
    funext x
    simp only [Function.comp_apply, Complex.reCLM_apply, Sf, T, c]
    rw [← endpoint_fourier_series u hu hper hcs x, Complex.ofReal_re]
  have hDu : ∀ j : ℕ, j ≤ 2 → ∀ x, iteratedFDeriv ℝ j u x =
      Complex.reCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ j Sf x) := fun j hj x => by
    rw [hu_eq]
    exact Complex.reCLM.iteratedFDeriv_comp_left hSc.contDiffAt (by exact_mod_cast hj)
  -- bounds on the derivatives
  have hbound : ∀ j : ℕ, j ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ j u x‖ ≤ A * s j := by
    intro j hj x
    rw [hDu j hj x]
    refine (Complex.reCLM.norm_compContinuousMultilinearMap_le _).trans ?_
    rw [Complex.reCLM_norm, one_mul, hD j hj x]
    have hj' : (j : ℕ∞) ≤ (2 : ℕ∞) := by exact_mod_cast hj
    have hsum : Summable (v j) := hv j hj'
    refine (norm_tsum_le_tsum_norm (hsum.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => h'f j k x hj'))).trans ?_
    refine (Summable.tsum_le_tsum (fun k => h'f j k x hj')
      (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => h'f j k x hj')) hsum).trans ?_
    simp only [v]
    rw [tsum_mul_left]
  -- the Hölder bound
  have hsub : ∀ m1 m2 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Vel) ℂ,
      Complex.reCLM.compContinuousMultilinearMap m1 - Complex.reCLM.compContinuousMultilinearMap m2 =
        Complex.reCLM.compContinuousMultilinearMap (m1 - m2) := fun m1 m2 => by
    ext w; simp
  have hhol : ∀ x y : Vel, x ≠ y → ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤
      A * K * ‖x - y‖ ^ (1 / 2 : ℝ) := by
    intro x y hxy
    set h := ‖x - y‖
    have hh : 0 < h := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    rw [hDu 2 le_rfl x, hDu 2 le_rfl y, hsub]
    refine (Complex.reCLM.norm_compContinuousMultilinearMap_le _).trans ?_
    rw [Complex.reCLM_norm, one_mul, hD 2 le_rfl x, hD 2 le_rfl y]
    have h2' : ((2 : ℕ) : ℕ∞) ≤ (2 : ℕ∞) := le_rfl
    have hsx : Summable fun k => iteratedFDeriv ℝ 2 (T k) x :=
      ((hv 2 h2').of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => h'f 2 k x h2')).of_norm
    have hsy : Summable fun k => iteratedFDeriv ℝ 2 (T k) y :=
      ((hv 2 h2').of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => h'f 2 k y h2')).of_norm
    rw [← hsx.tsum_sub hsy]
    set w : Lattice → ℝ := fun k => A * (8 * Real.pi ^ 3 * (nk k ^ 2 * min 1 (h * nk k) * dk k))
    have hw : ∀ k, ‖iteratedFDeriv ℝ 2 (T k) x - iteratedFDeriv ℝ 2 (T k) y‖ ≤ w k := by
      intro k
      rw [hT, iteratedFDeriv_const_smul_apply ((endpointChar_contDiff k 2).contDiffAt),
        iteratedFDeriv_const_smul_apply ((endpointChar_contDiff k 2).contDiffAt), ← smul_sub,
        norm_smul]
      have hn := nk_pos k
      have hn1 := one_le_nk k
      have hd := dk_pos k
      have hl := endpoint_norm_lat_le k
      have hchar : ‖iteratedFDeriv ℝ 2 (endpointChar k) x - iteratedFDeriv ℝ 2 (endpointChar k) y‖ ≤
          8 * Real.pi ^ 3 * (nk k ^ 2 * min 1 (h * nk k)) := by
        have ha : 2 * Real.pi * ‖lat k‖ ≤ 2 * Real.pi * nk k :=
          mul_le_mul_of_nonneg_left hl (by positivity)
        rcases le_total 1 (h * nk k) with hm | hm
        · rw [min_eq_left hm]
          refine (norm_sub_le _ _).trans ?_
          have e1 := (endpointChar_iteratedFDeriv_le k 2 x).trans
            (pow_le_pow_left₀ (by positivity) ha 2)
          have e2 := (endpointChar_iteratedFDeriv_le k 2 y).trans
            (pow_le_pow_left₀ (by positivity) ha 2)
          have : 2 * (2 * Real.pi * nk k) ^ 2 ≤ 8 * Real.pi ^ 3 * (nk k ^ 2 * 1) := by
            have : 0 ≤ Real.pi ^ 2 * nk k ^ 2 := by positivity
            nlinarith
          linarith
        · rw [min_eq_right hm]
          refine (endpointChar_second_lipschitz k x y).trans ?_
          calc (2 * Real.pi * ‖lat k‖) ^ 3 * h ≤ (2 * Real.pi * nk k) ^ 3 * h := by gcongr
            _ = 8 * Real.pi ^ 3 * (nk k ^ 2 * (h * nk k)) := by ring
      calc ‖c k‖ * ‖iteratedFDeriv ℝ 2 (endpointChar k) x - iteratedFDeriv ℝ 2 (endpointChar k) y‖
          ≤ (A * dk k) * (8 * Real.pi ^ 3 * (nk k ^ 2 * min 1 (h * nk k))) :=
            mul_le_mul (hc k) hchar (norm_nonneg _) (by positivity)
        _ = w k := by simp only [w]; ring
    have hmin : ∀ k, 0 ≤ nk k ^ 2 * min 1 (h * nk k) * dk k := fun k => by
      have := nk_pos k; have := dk_pos k
      have : 0 ≤ min 1 (h * nk k) := le_min zero_le_one (by positivity)
      positivity
    have hsmin : Summable fun k => nk k ^ 2 * min 1 (h * nk k) * dk k :=
      hsum2.of_nonneg_of_le hmin fun k => by
        have := nk_pos k; have := dk_pos k
        have : min 1 (h * nk k) ≤ 1 := min_le_left _ _
        have : 0 ≤ nk k ^ 2 * dk k := by positivity
        calc nk k ^ 2 * min 1 (h * nk k) * dk k = min 1 (h * nk k) * (nk k ^ 2 * dk k) := by ring
          _ ≤ 1 * (nk k ^ 2 * dk k) := by gcongr
          _ = _ := one_mul _
    have hws : Summable w := (hsmin.mul_left _).mul_left _
    refine (norm_tsum_le_tsum_norm (hws.of_nonneg_of_le (fun _ => norm_nonneg _) hw)).trans ?_
    refine (Summable.tsum_le_tsum hw (hws.of_nonneg_of_le (fun _ => norm_nonneg _) hw) hws).trans ?_
    simp only [w]
    rw [tsum_mul_left, tsum_mul_left]
    have hsumh : ∑' k, nk k ^ 2 * min 1 (h * nk k) * dk k ≤ (C₀ + S₂) * h ^ (1 / 2 : ℝ) := by
      have hr : 0 ≤ h ^ (1 / 2 : ℝ) := Real.rpow_nonneg hh.le _
      rcases le_total h 1 with h1 | h1
      · have := hC₀b h hh h1
        nlinarith [mul_nonneg hS₂ hr]
      · have hle : ∑' k, nk k ^ 2 * min 1 (h * nk k) * dk k ≤ S₂ :=
          Summable.tsum_le_tsum (fun k => by
            have := nk_pos k; have := dk_pos k
            have : min 1 (h * nk k) ≤ 1 := min_le_left _ _
            have : 0 ≤ nk k ^ 2 * dk k := by positivity
            calc nk k ^ 2 * min 1 (h * nk k) * dk k = min 1 (h * nk k) * (nk k ^ 2 * dk k) := by
                  ring
              _ ≤ 1 * (nk k ^ 2 * dk k) := by gcongr
              _ = _ := one_mul _) hsmin hsum2
        have h1r : 1 ≤ h ^ (1 / 2 : ℝ) := Real.one_le_rpow h1 (by norm_num)
        nlinarith [mul_nonneg hC₀ hr]
    calc A * (8 * Real.pi ^ 3 * ∑' k, nk k ^ 2 * min 1 (h * nk k) * dk k)
        ≤ A * (8 * Real.pi ^ 3 * ((C₀ + S₂) * h ^ (1 / 2 : ℝ))) := by gcongr
      _ = A * K * h ^ (1 / 2 : ℝ) := by simp only [K]; ring
  -- assembly
  have hC2 : ContDiff ℝ 2 u := by
    rw [hu_eq]; exact Complex.reCLM.contDiff.comp hSc
  refine ⟨hC2, ?_⟩
  unfold holderNorm
  have h1 : (⨆ x ∈ (univ : Set Vel), (‖u x‖ₑ + ‖fderiv ℝ u x‖ₑ + ‖iteratedFDeriv ℝ 2 u x‖ₑ)) ≤
      ENNReal.ofReal (A * (s 0 + s 1 + s 2)) := by
    refine iSup₂_le fun x _ => ?_
    have b0 := hbound 0 (by norm_num) x
    rw [norm_iteratedFDeriv_zero] at b0
    have b1 := hbound 1 (by norm_num) x
    rw [norm_iteratedFDeriv_one] at b1
    have b2 := hbound 2 le_rfl x
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  have h2 : (⨆ x ∈ (univ : Set Vel), ⨆ y ∈ (univ : Set Vel), ⨆ (_ : x ≠ y),
      ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ₑ / ENNReal.ofReal (‖x - y‖ ^ (1 / 2 : ℝ))) ≤
      ENNReal.ofReal (A * K) := by
    refine iSup₂_le fun x _ => iSup₂_le fun y _ => iSup_le fun hxy => ?_
    refine ENNReal.div_le_of_le_mul ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hhol x y hxy)
  calc _ ≤ ENNReal.ofReal (A * (s 0 + s 1 + s 2)) + ENNReal.ofReal (A * K) := add_le_add h1 h2
    _ = ENNReal.ofReal ((s 0 + s 1 + s 2 + K) * A) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hA (by linarith [hs0 0, hs0 1, hs0 2]))
          (mul_nonneg hA hK)]
        congr 1
        ring

end BoltzmannBlowup.Torus
