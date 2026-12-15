module

public import BoltzmannBlowup.Torus.Global.Continuation
public import BoltzmannBlowup.Torus.Losses.Base
public import BoltzmannBlowup.Torus.Global.WeightedGain
public import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# The density bound from the Fourier bound

A step of §5.1 (`sec:global`). For `t ≥ 2` the moving-frame Fourier bound
`eq:four` (4.3) at `η = 0` bounds the spatial Fourier coefficients of the
density, `|φ_k(t,0)| ≤ N b_k ⟨τ K_k⟩⁻⁶ ≤ N ⟨k⟩⁻⁶` since `|τ| ≥ 1`. They are
summable, and the density is bounded by their sum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- The constant `∑ₖ ⟨k⟩⁻⁶` bounding the density by the Fourier bound. -/
def gronwallCρ : ℝ := ∑' k : Lattice, (1 + ‖lat k‖ ^ 2) ^ (-(3 : ℝ))

/-- The constant `gronwallCρ` is non-negative. -/
theorem gronwall_Cρ_nonneg : 0 ≤ gronwallCρ := tsum_nonneg fun _ => by positivity

/-- The density `∫ g(x,w) dw` as a lower integral. -/
def gronwallRho (g : Vel → Vel → ℝ) (x : Vel) : ℝ≥0∞ := ∫⁻ w, ENNReal.ofReal (g x w)

/-- The unit cube `(0,1]³` in coordinates. -/
def gronwallCube : Set (Fin 3 → ℝ) := {x | ∀ i, x i ∈ Ioc (0 : ℝ) 1}

/-- The density of a continuous non-negative phase function is lower semicontinuous. -/
private theorem gronwall_rho_lsc {g : Vel → Vel → ℝ} (hc : Continuous (fun z : Vel × Vel => g z.1 z.2))
    (hnn : ∀ x v, 0 ≤ g x v) : LowerSemicontinuous (gronwallRho g) := by
  have hcont : ∀ n : ℕ, Continuous
      (fun x => ∫⁻ w in Metric.closedBall (0 : Vel) n, ENNReal.ofReal (g x w)) := by
    intro n
    have h1 : Continuous (fun x => ∫ w in Metric.closedBall (0 : Vel) n, g x w) :=
      continuous_parametric_integral_of_continuous (f := g) hc (isCompact_closedBall _ _)
    refine (ENNReal.continuous_ofReal.comp h1).congr fun x => ?_
    simp only [Function.comp]
    refine ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun w => hnn x w)
    exact (hc.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have heq : gronwallRho g = fun x =>
      ⨆ n : ℕ, ∫⁻ w in Metric.closedBall (0 : Vel) n, ENNReal.ofReal (g x w) := by
    funext x
    have hm : ∀ n : ℕ, Measurable ((Metric.closedBall (0 : Vel) n).indicator
        (fun w => ENNReal.ofReal (g x w))) := fun n =>
      (ENNReal.measurable_ofReal.comp
        (hc.comp (continuous_const.prodMk continuous_id)).measurable).indicator
        measurableSet_closedBall
    have hmono : Monotone fun n : ℕ => (Metric.closedBall (0 : Vel) n).indicator
        (fun w => ENNReal.ofReal (g x w)) := by
      intro m n hmn w
      exact indicator_le_indicator_of_subset
        (Metric.closedBall_subset_closedBall (by exact_mod_cast hmn)) (fun _ => bot_le) w
    simp_rw [← lintegral_indicator measurableSet_closedBall]
    rw [← lintegral_iSup hm hmono]
    refine lintegral_congr fun w => ?_
    refine le_antisymm ?_ (iSup_le fun n => indicator_le_self _ _ w)
    obtain ⟨n, hn⟩ := exists_nat_ge ‖w‖
    refine le_iSup_of_le n (le_of_eq ?_)
    rw [indicator_of_mem (by rwa [mem_closedBall_zero_iff])]
  rw [heq]
  exact lowerSemicontinuous_iSup fun n => (hcont n).lowerSemicontinuous

/-! ### The Fourier coefficients of the density -/

/-- The unit cell has finite volume. -/
theorem gronwall_cell_finite : volume cell < ⊤ := by
  refine lt_of_le_of_lt (measure_mono (t := Metric.closedBall (0 : Vel) 2) fun x hx => ?_)
    measure_closedBall_lt_top
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  have h : ∑ i, ‖x.ofLp i‖ ^ 2 ≤ 4 := by
    have hi : ∀ i, ‖x.ofLp i‖ ^ 2 ≤ 1 := by
      intro i
      have := hx i
      rw [Real.norm_eq_abs, sq_abs]
      have h0 : 0 ≤ x i := this.1
      have h1 : x i < 1 := this.2
      change x i ^ 2 ≤ 1
      nlinarith
    calc ∑ i, ‖x.ofLp i‖ ^ 2 ≤ ∑ _i : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun i _ => hi i
      _ ≤ 4 := by norm_num
  calc √(∑ i, ‖x.ofLp i‖ ^ 2) ≤ √4 := Real.sqrt_le_sqrt h
    _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The density is measurable in position. -/
private theorem gronwall_rho_measurable {g : Vel → Vel → ℝ} (hc : Continuous (fun z : Vel × Vel => g z.1 z.2)) :
    Measurable (gronwallRho g) :=
  Measurable.lintegral_prod_right' (f := fun z : Vel × Vel => ENNReal.ofReal (g z.1 z.2))
    (ENNReal.measurable_ofReal.comp hc.measurable)

/-- Fubini: the coefficient `φ_k(0)` is the `k`-th Fourier coefficient of the density on
the unit cube. -/
private theorem gronwall_slice_coeff {g : Vel → Vel → ℝ} (hc : Continuous (fun z : Vel × Vel => g z.1 z.2))
    (hnn : ∀ x v, 0 ≤ g x v)
    (hfin : ∃ Mρ : ℝ, ∀ x, ∫⁻ w, ENNReal.ofReal (g x w) ≤ ENNReal.ofReal Mρ) (k : Lattice) :
    fourierSlice g k 0 = ∫ y in gronwallCube,
      Complex.exp (-(((2 * Real.pi * ∑ i, (k i : ℝ) * y i : ℝ)) : ℂ) * Complex.I) *
        ((gronwallRho g (WithLp.toLp 2 y)).toReal : ℂ) := by
  obtain ⟨Mρ, hMρ⟩ := hfin
  have : IsFiniteMeasure (volume.restrict cell) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact gronwall_cell_finite⟩
  set Φ : Vel × Vel → ℂ := fun z =>
    Complex.exp (-(((2 * Real.pi * ⟪lat k, z.1⟫ + ⟪(0 : Vel), z.2⟫ : ℝ) : ℂ)) * Complex.I) *
      (g z.1 z.2 : ℂ) with hΦ
  have hgm : Measurable (fun z : Vel × Vel => g z.1 z.2) := hc.measurable
  have hgi : Integrable (fun z : Vel × Vel => g z.1 z.2) phase := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have he : ∀ z : Vel × Vel, ‖g z.1 z.2‖ₑ = ENNReal.ofReal (g z.1 z.2) := fun z =>
      Real.eNorm_of_nonneg (hnn _ _)
    simp_rw [he]
    show ∫⁻ z, ENNReal.ofReal (g z.1 z.2) ∂((volume.restrict cell).prod volume) < ⊤
    rw [lintegral_prod (fun z : Vel × Vel => ENNReal.ofReal (g z.1 z.2))
      (ENNReal.measurable_ofReal.comp hgm).aemeasurable]
    calc ∫⁻ x, ∫⁻ w, ENNReal.ofReal (g (x, w).1 (x, w).2) ∂volume ∂(volume.restrict cell)
        ≤ ∫⁻ _x, ENNReal.ofReal Mρ ∂(volume.restrict cell) := lintegral_mono fun x => hMρ x
      _ < ⊤ := by
          rw [lintegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hΦi : Integrable Φ phase := by
    refine hgi.mono' ?_ (ae_of_all _ fun z => le_of_eq ?_)
    · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
        (Complex.measurable_ofReal.comp hgm).aestronglyMeasurable
    · simp only [hΦ, norm_mul]
      rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hnn _ _)]
  unfold fourierSlice
  rw [← hΦ, integral_prod Φ hΦi]
  have hin : ∀ x : Vel, ∫ w, Φ (x, w) = Complex.exp (-(((2 * Real.pi * ⟪lat k, x⟫ : ℝ)) : ℂ) *
      Complex.I) * ((gronwallRho g x).toReal : ℂ) := by
    intro x
    simp only [hΦ, inner_zero_left, add_zero]
    rw [integral_const_mul, integral_complex_ofReal, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun w => hnn x w)
      (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable]
    rfl
  simp_rw [hin]
  have hemb := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
  have hpre := (PiLp.volume_preserving_toLp (Fin 3)).setIntegral_preimage_emb hemb
    (fun x : Vel => Complex.exp (-(((2 * Real.pi * ⟪lat k, x⟫ : ℝ)) : ℂ) * Complex.I) *
      ((gronwallRho g x).toReal : ℂ)) cell
  rw [← hpre]
  have hset : (WithLp.toLp 2 : (Fin 3 → ℝ) → Vel) ⁻¹' cell = Set.pi univ (fun _ => Ico (0 : ℝ) 1) := by
    ext y; simp [cell]
  have hcube : gronwallCube = Set.pi univ (fun _ => Ioc (0 : ℝ) 1) := by
    ext y; simp [gronwallCube]
  have hae : (Set.pi univ fun _ : Fin 3 => Ico (0 : ℝ) 1) =ᵐ[volume]
      (Set.pi univ fun _ : Fin 3 => Ioc (0 : ℝ) 1) := by
    rw [volume_pi]; exact Measure.ae_eq_set_pi fun i _ => Ico_ae_eq_Ioc
  rw [hset, hcube, setIntegral_congr_set hae]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun y _ => ?_
  have hinner : ⟪lat k, WithLp.toLp 2 y⟫ = ∑ i, (k i : ℝ) * y i := by
    simp [PiLp.inner_apply, lat, mul_comm]
  simp only [hinner]

/-- The Fourier bound at `η = 0` with `|τ| ≥ 1`: `|φ_k(0)| ≤ N ⟨k⟩⁻⁶`. -/
private theorem gronwall_slice_bound {g : Vel → Vel → ℝ} {N t : ℝ} (hτ : 1 ≤ |τ t|)
    (hF : FourierBound N g t) (k : Lattice) :
    ‖fourierSlice g k 0‖ ≤ N * (1 + ‖lat k‖ ^ 2) ^ (-(3 : ℝ)) := by
  have h := hF k 0
  have hB : bB k ≤ 1 := by
    unfold bB
    refine (gronwall_B_le_br (lat k)).trans ?_
    exact div_le_one_of_le₀ (one_le_pow₀ (gronwall_one_le_br _)) (pow_pos (gronwall_br_pos _) 3).le
  set c := τ t * (2 * Real.pi)
  have hc : 1 ≤ c ^ 2 := by
    have h2 : 1 ≤ |c| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [Real.two_le_pi]
    nlinarith [sq_abs c, abs_nonneg c]
  have hbr : (1 + ‖lat k‖ ^ 2) ^ 3 ≤ bracket ((0 : Vel) - c • lat k) ^ 6 := by
    rw [show bracket ((0 : Vel) - c • lat k) ^ 6 = (bracket ((0 : Vel) - c • lat k) ^ 2) ^ 3 by ring,
      bracket_sq, zero_sub, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have : ‖lat k‖ ^ 2 ≤ c ^ 2 * ‖lat k‖ ^ 2 := le_mul_of_one_le_left (by positivity) hc
    gcongr
  have hpos : 0 < (1 + ‖lat k‖ ^ 2) ^ 3 := by positivity
  have hn := norm_nonneg (fourierSlice g k 0)
  have hBp := B_pos (lat k)
  have hN : 0 ≤ N := by
    by_contra hneg
    rw [not_le] at hneg
    have : N * bB k < 0 := mul_neg_of_neg_of_pos hneg hBp
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ bracket ((0 : Vel) - c • lat k) ^ 6) hn]
  rw [Real.rpow_neg (by positivity), show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ hpos]
  calc ‖fourierSlice g k 0‖ * (1 + ‖lat k‖ ^ 2) ^ 3
      ≤ bracket ((0 : Vel) - c • lat k) ^ 6 * ‖fourierSlice g k 0‖ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hbr hn
    _ ≤ N * bB k := h
    _ ≤ N := mul_le_of_le_one_right hN hB

section Torus

attribute [local instance high] instMeasureSpaceUnitAddCircle

/-- The normalised measure on `ℝ / ℤ` is a Haar measure (as in `AddCircleMulti`). -/
local instance gronwall_haar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

/-- The normalised measure on `ℝ / ℤ` is a probability measure. -/
local instance gronwall_prob : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- §5.1, the density bound on the cube. Almost everywhere on the unit cube the
density is bounded by `N ∑ₖ ⟨k⟩⁻⁶`: the density is bounded and periodic, its
Fourier coefficients on `𝕋³` are `φ_k(0)` (`gronwall_slice_coeff`), with
`|φ_k(0)| ≤ N ⟨k⟩⁻⁶` (`gronwall_slice_bound`); by Fourier uniqueness in `L²(𝕋³)`
it equals the uniformly convergent series almost everywhere. -/
theorem gronwall_ae_cube {g : Vel → Vel → ℝ} {N t : ℝ}
    (hc : Continuous (fun z : Vel × Vel => g z.1 z.2))
    (hnn : ∀ x v, 0 ≤ g x v)
    (hfin : ∃ Mρ : ℝ, ∀ x, ∫⁻ w, ENNReal.ofReal (g x w) ≤ ENNReal.ofReal Mρ)
    (hτ : 1 ≤ |τ t|) (hF : FourierBound N g t) :
    ∀ᵐ x ∂(volume.restrict gronwallCube), gronwallRho g (WithLp.toLp 2 x) ≤
      ENNReal.ofReal (N * gronwallCρ) := by
  obtain ⟨Mρ, hMρ⟩ := hfin
  have hcube_meas : MeasurableSet gronwallCube := by
    have : gronwallCube = Set.pi univ (fun _ => Ioc (0 : ℝ) 1) := by
      ext y; simp [gronwallCube]
    rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  set lift : UnitAddTorus (Fin 3) → (Fin 3 → ℝ) := fun q =>
    ((UnitAddTorus.measurableEquivPiIoc (0 : Fin 3 → ℝ) q) : Fin 3 → ℝ) with hlift
  have hliftm : Measurable lift :=
    measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc (0 : Fin 3 → ℝ)).measurable
  have hlift_coe : ∀ x ∈ gronwallCube, lift (fun i => (x i : UnitAddCircle)) = x := by
    intro x hx; funext i
    simp only [hlift, UnitAddTorus.coe_measurableEquivPiIoc_apply]
    have hxi : x i ∈ Ioc ((0 : Fin 3 → ℝ) i) ((0 : Fin 3 → ℝ) i + 1) := by
      simpa using hx i
    rw [AddCircle.equivIoc_coe_eq hxi]
  set ρt : (Fin 3 → ℝ) → ℝ := fun y => (gronwallRho g (WithLp.toLp 2 y)).toReal with hρt
  have hρtm : Measurable ρt := ENNReal.measurable_toReal.comp
    ((gronwall_rho_measurable hc).comp (PiLp.continuous_toLp 2 _).measurable)
  have hρt_le : ∀ y, ρt y ≤ max Mρ 0 := fun y => ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
    ((hMρ _).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hρt_nn : ∀ y, 0 ≤ ρt y := fun y => ENNReal.toReal_nonneg
  set ρq : UnitAddTorus (Fin 3) → ℂ := fun q => (ρt (lift q) : ℂ) with hρq
  have hρqm : Measurable ρq := Complex.measurable_ofReal.comp (hρtm.comp hliftm)
  have hmem : MemLp ρq 2 volume := MemLp.of_bound hρqm.aestronglyMeasurable (max Mρ 0)
    (ae_of_all _ fun q => by
      rw [hρq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hρt_nn _)]
      exact hρt_le _)
  -- the Fourier coefficients
  set c : (Fin 3 → ℤ) → ℂ := UnitAddTorus.mFourierCoeff ρq with hc_def
  have hset : {x : Fin 3 → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin 3 → ℝ) i) ((0 : Fin 3 → ℝ) i + 1)} =
      gronwallCube := by
    ext x; simp [gronwallCube]
  have hc_eq : ∀ k, c k = fourierSlice g k 0 := by
    intro k
    rw [gronwall_slice_coeff hc hnn ⟨Mρ, hMρ⟩ k, hc_def, UnitAddTorus.mFourierCoeff_eq_integral ρq k 0,
      hset]
    refine setIntegral_congr_fun hcube_meas fun x hx => ?_
    simp only [hρq, hlift_coe x hx, smul_eq_mul, hρt]
    congr 1
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_coe_apply]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, neg_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hbound : ∀ k, ‖c k‖ ≤ N * (1 + ‖lat k‖ ^ 2) ^ (-(3 : ℝ)) := fun k => by
    rw [hc_eq k]; exact gronwall_slice_bound hτ hF k
  have hsumb : Summable (fun k : Lattice => N * (1 + ‖lat k‖ ^ 2) ^ (-(3 : ℝ))) :=
    (loss_summable (p := 3) (by norm_num)).mul_left N
  have hsum : Summable (fun k => c k • UnitAddTorus.mFourier k) :=
    Summable.of_norm_bounded hsumb fun k => by
      rw [norm_smul, UnitAddTorus.mFourier_norm, mul_one]; exact hbound k
  set F := ∑' k, c k • UnitAddTorus.mFourier k with hF_def
  -- `L²` identification
  have hcoef : ∀ k, UnitAddTorus.mFourierCoeff (hmem.toLp ρq) k = c k := by
    intro k
    unfold UnitAddTorus.mFourierCoeff
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with q hq
    rw [hq]
  have hL2 := UnitAddTorus.hasSum_mFourier_series_L2 (hmem.toLp ρq)
  simp only [hcoef] at hL2
  have hF2 := (ContinuousMap.toLp (E := ℂ) 2 volume ℂ).hasSum hsum.hasSum
  simp only [map_smul] at hF2
  have heq : hmem.toLp ρq = ContinuousMap.toLp (E := ℂ) 2 volume ℂ F := hL2.unique hF2
  have hae1 : ρq =ᵐ[volume] F := by
    have h1 := hmem.coeFn_toLp
    rw [heq] at h1
    exact h1.symm.trans (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume F)
  have hFb : ∀ q, ‖F q‖ ≤ N * gronwallCρ := by
    intro q
    have hpt : ∀ k, ‖(c k • UnitAddTorus.mFourier k) q‖ ≤ N * (1 + ‖lat k‖ ^ 2) ^ (-(3 : ℝ)) := by
      intro k
      rw [ContinuousMap.smul_apply, norm_smul]
      calc ‖c k‖ * ‖UnitAddTorus.mFourier k q‖ ≤ ‖c k‖ * 1 := by
            gcongr
            exact (ContinuousMap.norm_coe_le_norm _ q).trans_eq UnitAddTorus.mFourier_norm
        _ ≤ _ := by rw [mul_one]; exact hbound k
    rw [hF_def, ← ContinuousMap.tsum_apply hsum q]
    refine (norm_tsum_le_tsum_norm (hsumb.of_nonneg_of_le (fun _ => norm_nonneg _) hpt)).trans ?_
    refine (Summable.tsum_le_tsum hpt (hsumb.of_nonneg_of_le (fun _ => norm_nonneg _) hpt)
      hsumb).trans (le_of_eq ?_)
    rw [tsum_mul_left]; rfl
  have hbad : ∀ᵐ q ∂(volume : Measure (UnitAddTorus (Fin 3))), ρt (lift q) ≤ N * gronwallCρ := by
    filter_upwards [hae1] with q hq
    have := hFb q
    rw [← hq, hρq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hρt_nn _)] at this
    exact this
  -- transfer to the cube
  set Φ : UnitAddTorus (Fin 3) → ℝ≥0∞ := fun q => if N * gronwallCρ < ρt (lift q) then 1 else 0
    with hΦ
  have hΦm : Measurable Φ :=
    Measurable.ite (measurableSet_lt measurable_const (hρtm.comp hliftm)) measurable_const
      measurable_const
  have hΦ0 : ∫⁻ q, Φ q = 0 := by
    rw [lintegral_eq_zero_iff hΦm]
    filter_upwards [hbad] with q hq
    simp [hΦ, not_lt.mpr hq]
  rw [UnitAddTorus.lintegral_preimage Φ 0, hset] at hΦ0
  have hcm : Measurable (fun x : Fin 3 → ℝ => (fun i => (x i : UnitAddCircle))) :=
    measurable_pi_iff.mpr fun i => AddCircle.measurable_mk'.comp (measurable_pi_apply i)
  have h0 := (lintegral_eq_zero_iff (hΦm.comp hcm)).mp hΦ0
  filter_upwards [h0, ae_restrict_mem hcube_meas] with x hx hxc
  simp only [Function.comp, hΦ, hlift_coe x hxc, Pi.zero_apply, ite_eq_right_iff, one_ne_zero,
    imp_false, not_lt] at hx
  have hfin' : gronwallRho g (WithLp.toLp 2 x) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hMρ _)
  rw [← ENNReal.ofReal_toReal hfin']
  exact ENNReal.ofReal_le_ofReal hx

end Torus

/-- §5.1, density by summation at `η = 0`. A continuous, periodic,
non-negative phase slice with bounded density and the Fourier bound
`FourierBound N g t` at a time with `|τ t| ≥ 1` has density at most
`N ∑ₖ ⟨k⟩⁻⁶` at every point: the bound holds almost everywhere
(`gronwall_ae_cube`), and the density is lower semicontinuous (`gronwall_rho_lsc`),
so the set where it fails is open, periodic and null, hence empty. -/
theorem gronwall_density_bound {g : Vel → Vel → ℝ} {N t : ℝ}
    (hc : Continuous (fun z : Vel × Vel => g z.1 z.2))
    (hper : ∀ x v (k : Lattice), g (x + lat k) v = g x v) (hnn : ∀ x v, 0 ≤ g x v)
    (hfin : ∃ Mρ : ℝ, ∀ x, ∫⁻ w, ENNReal.ofReal (g x w) ≤ ENNReal.ofReal Mρ)
    (hτ : 1 ≤ |τ t|) (hF : FourierBound N g t) (x : Vel) :
    ∫⁻ w, ENNReal.ofReal (g x w) ≤ ENNReal.ofReal (N * gronwallCρ) := by
  set R := ENNReal.ofReal (N * gronwallCρ)
  have hae := gronwall_ae_cube hc hnn hfin hτ hF
  set U : Set (Fin 3 → ℝ) := (fun y => gronwallRho g (WithLp.toLp 2 y)) ⁻¹' Ioi R with hU
  have hUo : IsOpen U :=
    ((gronwall_rho_lsc hc hnn).isOpen_preimage R).preimage (PiLp.continuous_toLp 2 _)
  -- periodicity of the open set
  have hshift : ∀ (k : Fin 3 → ℤ) (y : Fin 3 → ℝ),
      gronwallRho g (WithLp.toLp 2 (y + fun i => (k i : ℝ))) = gronwallRho g (WithLp.toLp 2 y) := by
    intro k y
    have : WithLp.toLp 2 (y + fun i => (k i : ℝ)) = WithLp.toLp 2 y + lat k := by
      ext i; simp [lat_apply]
    unfold gronwallRho
    rw [this]
    simp_rw [hper]
  -- `U` is null on the cube
  have hcube : volume (U ∩ gronwallCube) = 0 := by
    have hcm : MeasurableSet gronwallCube := by
      have : gronwallCube = Set.pi univ (fun _ => Ioc (0 : ℝ) 1) := by
        ext y; simp [gronwallCube]
      rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
    rw [ae_restrict_iff' hcm, ae_iff] at hae
    refine measure_mono_null (fun y hy => ?_) hae
    simp only [mem_ofPred_eq, not_imp, not_le]
    exact ⟨hy.2, hy.1⟩
  -- `U` is null
  have hnull : volume U = 0 := by
    have hcover : U ⊆ ⋃ k : Fin 3 → ℤ, (fun y => y + fun i => (k i : ℝ)) ⁻¹' (U ∩ gronwallCube) := by
      intro y hy
      refine mem_iUnion.mpr ⟨fun i => 1 - ⌈y i⌉, ?_, ?_⟩
      · have h := hshift (fun i => 1 - ⌈y i⌉) y
        simp only [U, mem_preimage, mem_Ioi] at hy ⊢
        rwa [h]
      · intro i
        simp only [Pi.add_apply, Int.cast_sub, Int.cast_one]
        constructor
        · linarith [Int.ceil_lt_add_one (y i)]
        · linarith [Int.le_ceil (y i)]
    refine measure_mono_null hcover (measure_iUnion_null fun k => ?_)
    rw [measure_preimage_add_right]
    exact hcube
  by_contra hlt
  rw [not_le] at hlt
  have hmem : WithLp.ofLp x ∈ U := by
    simp only [U, mem_preimage, mem_Ioi, WithLp.toLp_ofLp]
    exact hlt
  exact (hUo.measure_pos volume ⟨_, hmem⟩).ne' hnull

end BoltzmannBlowup.Torus
