module

public import BoltzmannBlowup.Torus.Global.WeightedDensity

/-!
# Fourier series of bounded periodic functions on `𝕋³`

A tool for the uniform supremum bound at the end of §5.3 (`sec:global`). A
bounded measurable function on the unit cube whose Fourier coefficients `c_k`
(`k ≠ 0`) are dominated by a summable sequence `s_k` stays within `∑ s_k` of
its mean `c_0` almost everywhere (`bobylevSup_fourier_ae`, by Fourier
uniqueness in `L²(𝕋³)`). For continuous periodic functions this holds
everywhere (`bobylevSup_fourier_everywhere`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- The `k`-th Fourier coefficient of a function on the unit cube `(0,1]³`. -/
def bobylevSupCoef (h : (Fin 3 → ℝ) → ℝ) (k : Lattice) : ℂ :=
  ∫ y in gronwallCube, Complex.exp (-(((2 * Real.pi * ∑ i, (k i : ℝ) * y i : ℝ)) : ℂ) * Complex.I) *
    (h y : ℂ)

/-- The unit cube is measurable. -/
theorem bobylevSup_cube_meas : MeasurableSet gronwallCube := by
  have : gronwallCube = Set.pi univ (fun _ => Ioc (0 : ℝ) 1) := by
    ext y; simp [gronwallCube]
  rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc

section Torus

attribute [local instance high] instMeasureSpaceUnitAddCircle

/-- The normalised measure on `ℝ / ℤ` is a Haar measure (as in `AddCircleMulti`). -/
local instance bobylevSup_haar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

/-- The normalised measure on `ℝ / ℤ` is a probability measure. -/
local instance bobylevSup_prob : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Fourier uniqueness in `L²(𝕋³)`: a bounded measurable function on the cube
whose non-zero Fourier coefficients are dominated by a summable sequence `s`
is within `∑ s` of its mean almost everywhere. -/
theorem bobylevSup_fourier_ae {h : (Fin 3 → ℝ) → ℝ} (hm : Measurable h) {Mh : ℝ}
    (hb : ∀ y, |h y| ≤ Mh) {s : Lattice → ℝ} (hs0 : ∀ k, 0 ≤ s k) (hs : Summable s)
    (hcs : ∀ k, k ≠ 0 → ‖bobylevSupCoef h k‖ ≤ s k) :
    ∀ᵐ y ∂(volume.restrict gronwallCube), |h y - (bobylevSupCoef h 0).re| ≤ ∑' k, s k := by
  classical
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
  set ρq : UnitAddTorus (Fin 3) → ℂ := fun q => (h (lift q) : ℂ) with hρq
  have hρqm : Measurable ρq := Complex.measurable_ofReal.comp (hm.comp hliftm)
  have hmem : MemLp ρq 2 volume := MemLp.of_bound hρqm.aestronglyMeasurable Mh
    (ae_of_all _ fun q => by
      rw [hρq, Complex.norm_real, Real.norm_eq_abs]
      exact hb _)
  set c : (Fin 3 → ℤ) → ℂ := UnitAddTorus.mFourierCoeff ρq with hc_def
  have hset : {x : Fin 3 → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin 3 → ℝ) i) ((0 : Fin 3 → ℝ) i + 1)} =
      gronwallCube := by
    ext x; simp [gronwallCube]
  have hc_eq : ∀ k, c k = bobylevSupCoef h k := by
    intro k
    rw [hc_def, UnitAddTorus.mFourierCoeff_eq_integral ρq k 0, hset, bobylevSupCoef]
    refine setIntegral_congr_fun bobylevSup_cube_meas fun x hx => ?_
    simp only [hρq, hlift_coe x hx, smul_eq_mul]
    congr 1
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_coe_apply]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, neg_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  set s' : Lattice → ℝ := fun k => if k = 0 then ‖c 0‖ else s k with hs'
  have hbound : ∀ k, ‖c k‖ ≤ s' k := fun k => by
    by_cases hk : k = 0
    · subst hk; simp [hs']
    · simp only [hs', hk, ite_false]; rw [hc_eq k]; exact hcs k hk
  have hsumb : Summable s' := by
    refine (hs.add (summable_of_ne_finset_zero (s := {0})
      (f := fun k : Lattice => if k = 0 then ‖c 0‖ else 0) ?_)).of_nonneg_of_le
      (fun k => (norm_nonneg _).trans (hbound k)) ?_
    · intro k hk; simp only [Finset.mem_singleton] at hk; simp [hk]
    · intro k
      by_cases hk : k = 0
      · subst hk; simp [hs', hs0 0]
      · simp [hs', hk]
  have hsum : Summable (fun k => c k • UnitAddTorus.mFourier k) :=
    Summable.of_norm_bounded hsumb fun k => by
      rw [norm_smul, UnitAddTorus.mFourier_norm, mul_one]; exact hbound k
  set F := ∑' k, c k • UnitAddTorus.mFourier k with hF_def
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
  -- the bound on `F - c₀`
  have hsumq : ∀ q, Summable (fun k => (c k • UnitAddTorus.mFourier k) q) := fun q =>
    (ContinuousMap.evalCLM ℂ q).summable hsum
  have hFb : ∀ q, ‖F q - c 0‖ ≤ ∑' k, s k := by
    intro q
    have hpt : ∀ k, ‖(if k = 0 then 0 else (c k • UnitAddTorus.mFourier k) q)‖ ≤ s k := by
      intro k
      by_cases hk : k = 0
      · simp [hk, hs0 0]
      · simp only [hk, ite_false]
        rw [ContinuousMap.smul_apply, norm_smul]
        calc ‖c k‖ * ‖UnitAddTorus.mFourier k q‖ ≤ ‖c k‖ * 1 := by
              gcongr
              exact (ContinuousMap.norm_coe_le_norm _ q).trans_eq UnitAddTorus.mFourier_norm
          _ ≤ _ := by rw [mul_one]; exact hcs k hk |>.trans_eq' (by rw [hc_eq])
    have hF : F q - c 0 = ∑' k, (if k = 0 then 0 else (c k • UnitAddTorus.mFourier k) q) := by
      rw [hF_def, ← ContinuousMap.tsum_apply hsum q, (hsumq q).tsum_eq_add_tsum_ite 0]
      simp [UnitAddTorus.mFourier_zero]
    rw [hF]
    refine (norm_tsum_le_tsum_norm (hs.of_nonneg_of_le (fun _ => norm_nonneg _) hpt)).trans ?_
    exact Summable.tsum_le_tsum hpt (hs.of_nonneg_of_le (fun _ => norm_nonneg _) hpt) hs
  have hc0 : c 0 = ((bobylevSupCoef h 0).re : ℂ) := by
    rw [hc_eq, Complex.ext_iff]
    refine ⟨by simp, ?_⟩
    simp only [Complex.ofReal_im]
    unfold bobylevSupCoef
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero,
      Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul]
    rw [integral_complex_ofReal, Complex.ofReal_im]
  have hbad : ∀ᵐ q ∂(volume : Measure (UnitAddTorus (Fin 3))),
      |h (lift q) - (bobylevSupCoef h 0).re| ≤ ∑' k, s k := by
    filter_upwards [hae1] with q hq
    have := hFb q
    rw [← hq, hρq, hc0, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
    exact this
  -- transfer to the cube
  set Φ : UnitAddTorus (Fin 3) → ℝ≥0∞ :=
    fun q => if ∑' k, s k < |h (lift q) - (bobylevSupCoef h 0).re| then 1 else 0 with hΦ
  have hΦm : Measurable Φ :=
    Measurable.ite (measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((hm.comp hliftm).sub measurable_const))) measurable_const measurable_const
  have hΦ0 : ∫⁻ q, Φ q = 0 := by
    rw [lintegral_eq_zero_iff hΦm]
    filter_upwards [hbad] with q hq
    simp [hΦ, not_lt.mpr hq]
  rw [UnitAddTorus.lintegral_preimage Φ 0, hset] at hΦ0
  have hcm : Measurable (fun x : Fin 3 → ℝ => (fun i => (x i : UnitAddCircle))) :=
    measurable_pi_iff.mpr fun i => AddCircle.measurable_mk'.comp (measurable_pi_apply i)
  have h0 := (lintegral_eq_zero_iff (hΦm.comp hcm)).mp hΦ0
  filter_upwards [h0, ae_restrict_mem bobylevSup_cube_meas] with x hx hxc
  simp only [Function.comp, hΦ, hlift_coe x hxc, Pi.zero_apply, ite_eq_right_iff, one_ne_zero,
    imp_false, not_lt] at hx
  exact hx

end Torus

/-- An open periodic set of positions which is null on the unit cube is empty. -/
theorem bobylevSup_open_periodic_empty {U : Set (Fin 3 → ℝ)} (hUo : IsOpen U)
    (hper : ∀ (k : Fin 3 → ℤ) (y : Fin 3 → ℝ), y ∈ U → (y + fun i => (k i : ℝ)) ∈ U)
    (hcube : volume (U ∩ gronwallCube) = 0) : U = ∅ := by
  have hnull : volume U = 0 := by
    have hcover : U ⊆ ⋃ k : Fin 3 → ℤ, (fun y => y + fun i => (k i : ℝ)) ⁻¹' (U ∩ gronwallCube) := by
      intro y hy
      refine mem_iUnion.mpr ⟨fun i => 1 - ⌈y i⌉, hper _ y hy, ?_⟩
      intro i
      simp only [Pi.add_apply, Int.cast_sub, Int.cast_one]
      constructor
      · linarith [Int.ceil_lt_add_one (y i)]
      · linarith [Int.le_ceil (y i)]
    refine measure_mono_null hcover (measure_iUnion_null fun k => ?_)
    rw [measure_preimage_add_right]
    exact hcube
  by_contra hne
  obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hne
  exact (hUo.measure_pos volume ⟨y, hy⟩).ne' hnull

/-- Everywhere version of `bobylevSup_fourier_ae` for continuous periodic functions on `Vel`. -/
theorem bobylevSup_fourier_everywhere {h : Vel → ℝ} (hc : Continuous h)
    (hper : ∀ x (k : Lattice), h (x + lat k) = h x) {Mh : ℝ} (hb : ∀ y, |h y| ≤ Mh)
    {s : Lattice → ℝ} (hs0 : ∀ k, 0 ≤ s k) (hs : Summable s)
    (hcs : ∀ k, k ≠ 0 → ‖bobylevSupCoef (fun y => h (WithLp.toLp 2 y)) k‖ ≤ s k) (x : Vel) :
    |h x - (bobylevSupCoef (fun y => h (WithLp.toLp 2 y)) 0).re| ≤ ∑' k, s k := by
  set h' : (Fin 3 → ℝ) → ℝ := fun y => h (WithLp.toLp 2 y) with hh'
  have hc' : Continuous h' := hc.comp (PiLp.continuous_toLp 2 _)
  have hae := bobylevSup_fourier_ae hc'.measurable (fun y => hb _) hs0 hs hcs
  set c := (bobylevSupCoef h' 0).re
  set U : Set (Fin 3 → ℝ) := {y | ∑' k, s k < |h' y - c|} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const ((hc'.sub continuous_const).abs)
  have hper' : ∀ (k : Fin 3 → ℤ) (y : Fin 3 → ℝ), y ∈ U → (y + fun i => (k i : ℝ)) ∈ U := by
    intro k y hy
    have : WithLp.toLp 2 (y + fun i => (k i : ℝ)) = WithLp.toLp 2 y + lat k := by
      ext i; simp [lat_apply]
    simp only [hU, mem_ofPred_eq, hh'] at hy ⊢
    rwa [this, hper]
  have hcube : volume (U ∩ gronwallCube) = 0 := by
    rw [ae_restrict_iff' bobylevSup_cube_meas, ae_iff] at hae
    refine measure_mono_null (fun y hy => ?_) hae
    simp only [mem_ofPred_eq, not_imp, not_le]
    exact ⟨hy.2, hy.1⟩
  have hempty := bobylevSup_open_periodic_empty hUo hper' hcube
  by_contra hlt
  rw [not_le] at hlt
  have hmem : WithLp.ofLp x ∈ U := by
    simp only [hU, mem_ofPred_eq, hh', WithLp.toLp_ofLp]
    exact hlt
  rw [hempty] at hmem
  exact hmem

end BoltzmannBlowup.Torus
