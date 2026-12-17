module

public import BoltzmannSoft.Phase.DifferenceMultiplier
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Tactic.FieldSimp

/-!
# A dyadic Fourier bound from directional differences

Theorem 1 (`theo:main`), §2.4. Our dyadic decomposition uses Fourier
frequencies. Each high frequency has a coordinate in a dyadic band. A
suitable translation on this band has Fourier character with nonpositive
real part. Plancherel for fifth differences and Fatou's lemma then give
`dyadic_sobolev`. All constants are independent of the phase function.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real
open scoped FourierTransform RealInnerProductSpace ENNReal

namespace BoltzmannSoft.PhaseDifference

/-- Translation corresponding to the band [2ⁿ, 2ⁿ⁺¹). -/
def step (n : ℕ) : ℝ := 1 / (4 * (2 : ℝ) ^ n)

/-- Squared Sobolev weight of the lower endpoint of the band. -/
def scale (s : ℝ) (n : ℕ) : ℝ := ((2 : ℝ) ^ n) ^ (2 * s)

/-- Each band has positive weight. -/
theorem scale_pos (s : ℝ) (n : ℕ) : 0 < scale s n := by
  unfold scale
  positivity

/-- The phase advance on the selected band lies between a quarter
and half a period in absolute value. -/
theorem symbol_lower {n : ℕ} {r : ℝ} (hl : (2 : ℝ) ^ n ≤ ‖r‖)
    (hu : ‖r‖ < (2 : ℝ) ^ (n+1)) :
    1 ≤ ‖(fourierChar (step n * r) : ℂ) - 1‖ := by
  rw [Real.norm_eq_abs] at hl hu
  rw [pow_succ] at hu
  have hla : 1/4 ≤ step n * |r| := by
    unfold step
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith only [hl]
  have hua : step n * |r| ≤ 1/2 := by
    unfold step
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith only [hu]
  have hc : Real.cos (2 * π * (step n * r)) ≤ 0 := by
    rw [← Real.cos_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * π), abs_mul,
      abs_of_pos (by unfold step; positivity : 0 < step n)]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le
      (by linarith only [mul_le_mul_of_nonneg_left hla Real.pi_pos.le])
      (by linarith only [mul_le_mul_of_nonneg_left hua Real.pi_pos.le, Real.pi_pos])
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  rw [Complex.sub_re, Complex.one_re, Real.fourierChar_apply, Complex.exp_ofReal_mul_I_re]
  exact le_trans (by linarith only [hc]) (neg_le_abs _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Weighted fifth-difference energy for one scale and direction. -/
private def block (s : ℝ) (F : E → ℂ) (e : E) (n : ℕ) (ξ : E) : ℝ :=
  scale s n * ‖𝓕 (increment F (step n • e) 5) ξ‖ ^ 2

private theorem block_nonneg (s : ℝ) (F : E → ℂ) (e : E) (n : ℕ) (ξ : E) :
    0 ≤ block s F e n ξ := mul_nonneg (scale_pos s n).le (sq_nonneg _)

private theorem block_integral (s : ℝ) {F : E → ℂ} (hi : Integrable F)
    (h₂ : Integrable (fun z => ‖F z‖ ^ 2)) (e : E) (n : ℕ) :
    Integrable (block s F e n) ∧
    (∫ ξ, block s F e n ξ) = scale s n * ∫ z, ‖increment F (step n • e) 5 z‖ ^ 2 := by
  obtain ⟨ha,hb⟩ := increment_integrable hi h₂ (step n • e) 5
  obtain ⟨hc,he⟩ := slice_plancherel ha hb
  exact ⟨hc.const_mul _, by rw [← he, ← integral_const_mul]; rfl⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem large_coordinate {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ E)
    {ξ : E} (h : ¬ ‖ξ‖ ^ 2 ≤ m) :
    ∃ i, 1 + ‖ξ‖ ^ 2 ≤ (1 + (m : ℝ)) * ‖⟪b i, ξ⟫‖ ^ 2 := by
  by_contra! hn
  have hsum : ∑ i, (1 + (m : ℝ)) * ‖⟪b i, ξ⟫‖ ^ 2 ≤
      ∑ _ : Fin m, (1 + ‖ξ‖ ^ 2) := Finset.sum_le_sum fun i _ => (hn i).le
  rw [← Finset.mul_sum, b.sum_sq_norm_inner_right, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact h (by linarith)

/-- The low-frequency energy and a finite collection of dyadic weights. -/
private def partialWeight {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ E)
    (s : ℝ) (F : E → ℂ) (N : ℕ) (ξ : E) : ℝ :=
  (4 * (1 + (m : ℝ))) ^ s * (‖𝓕 F ξ‖ ^ 2 +
    ∑ i, ∑ n ∈ Finset.range N, block s F (b i) n ξ)

private theorem partialWeight_nonneg {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ E)
    (s : ℝ) (F : E → ℂ) (N : ℕ) (ξ : E) : 0 ≤ partialWeight b s F N ξ :=
  mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => block_nonneg ..))

private theorem pointwise_bound {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ E)
    {s : ℝ} (hs : 0 ≤ s) {F : E → ℂ} (hi : Integrable F)
    (h₂ : Integrable (fun z => ‖F z‖ ^ 2)) (ξ : E) :
    ∀ᶠ N in atTop, (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 F ξ‖ ^ 2 ≤ partialWeight b s F N ξ := by
  have hsum (N : ℕ) (i : Fin m) : 0 ≤ ∑ n ∈ Finset.range N, block s F (b i) n ξ :=
    Finset.sum_nonneg fun _ _ => block_nonneg ..
  by_cases h : ‖ξ‖ ^ 2 ≤ m
  · refine Eventually.of_forall fun N => mul_le_mul
      (Real.rpow_le_rpow (by positivity) ?_ hs)
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hsum N i)) (sq_nonneg _) (by positivity)
    linarith only [h, Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨i, hξ⟩ := large_coordinate b h
  have hr : 1 ≤ ‖⟪b i, ξ⟫‖ := by
    have hl : 1 < ‖⟪b i, ξ⟫‖ ^ 2 :=
      lt_of_mul_lt_mul_left (a := 1 + (m : ℝ)) (by linarith only [h, hξ]) (by positivity)
    nlinarith only [hl, norm_nonneg ⟪b i, ξ⟫]
  obtain ⟨n,hl,hu⟩ := exists_nat_pow_near hr (by norm_num : (1 : ℝ) < 2)
  have hsym : ‖𝓕 F ξ‖ ^ 2 ≤ ‖𝓕 (increment F (step n • b i) 5) ξ‖ ^ 2 := by
    rw [increment_fourier hi h₂, real_inner_smul_left, norm_mul, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (symbol_lower hl hu))) 2
  have hw : (1 + ‖ξ‖ ^ 2) ^ s ≤ (4 * (1 + (m : ℝ))) ^ s * scale s n := by
    unfold scale
    rw [Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 ^ n), Real.rpow_ofNat,
      ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) (hξ.trans ?_) hs
    rw [pow_succ] at hu
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu.le 2)
      (by positivity : 0 ≤ 1 + (m : ℝ))).trans_eq (by ring)
  filter_upwards [eventually_gt_atTop n] with N hN
  refine (mul_le_mul hw hsym (sq_nonneg _) (mul_nonneg (by positivity) (scale_pos ..).le)).trans ?_
  rw [mul_assoc, partialWeight]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact ((Finset.single_le_sum (s := Finset.range N)
    (fun n _ => block_nonneg s F (b i) n ξ) (Finset.mem_range.mpr hN)).trans
    (Finset.single_le_sum (s := Finset.univ) (fun j _ => hsum N j)
      (Finset.mem_univ i))).trans (le_add_of_nonneg_left (sq_nonneg _))

private theorem partialWeight_integral {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ E)
    {s : ℝ} {F : E → ℂ} (hi : Integrable F) (h₂ : Integrable (fun z => ‖F z‖ ^ 2))
    {K : ℝ} (hb : ∀ e : E, ‖e‖ ≤ 1 → ∀ N : ℕ,
      (∑ n ∈ Finset.range N, scale s n * ∫ z, ‖increment F (step n • e) 5 z‖ ^ 2) ≤ K)
    (N : ℕ) :
    Integrable (partialWeight b s F N) ∧
    (∫ ξ, partialWeight b s F N ξ) ≤
      (4 * (1 + (m : ℝ))) ^ s * ((∫ z, ‖F z‖ ^ 2) + m * K) := by
  obtain ⟨hP, he⟩ := slice_plancherel hi h₂
  have hdir (i : Fin m) : Integrable (fun ξ => ∑ n ∈ Finset.range N, block s F (b i) n ξ) :=
    integrable_finsetSum _ fun n _ => (block_integral s hi h₂ _ n).1
  have hS := integrable_finsetSum Finset.univ (fun i _ => hdir i)
  have hkb (i : Fin m) : (∫ ξ, ∑ n ∈ Finset.range N, block s F (b i) n ξ) ≤ K := by
    rw [integral_finsetSum _ (fun n _ => (block_integral s hi h₂ _ n).1)]
    simp_rw [(block_integral s hi h₂ (b i) _).2]
    exact hb _ (b.norm_eq_one i).le N
  refine ⟨(hP.add hS).const_mul _, ?_⟩
  unfold partialWeight
  rw [integral_const_mul, integral_add hP hS, he, integral_finsetSum _ (fun i _ => hdir i)]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  refine (Finset.sum_le_sum (fun i _ => hkb i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Uniform partial sums of the dyadic fifth-difference energies control
the full inhomogeneous Sobolev norm on any real Euclidean space. -/
theorem dyadic_sobolev {s : ℝ} (hs : 0 ≤ s) {F : E → ℂ} (hi : Integrable F)
    (h₂ : Integrable (fun z => ‖F z‖ ^ 2)) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ e : E, ‖e‖ ≤ 1 → ∀ N : ℕ,
      (∑ n ∈ Finset.range N, scale s n * ∫ z, ‖increment F (step n • e) 5 z‖ ^ 2) ≤ K) :
    Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 F ξ‖ ^ 2) ∧
    (∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 F ξ‖ ^ 2) ≤
      (4 * (1 + (Module.finrank ℝ E : ℝ))) ^ s *
        ((∫ z, ‖F z‖ ^ 2) + (Module.finrank ℝ E : ℝ) * K) := by
  let b := stdOrthonormalBasis ℝ E
  let G := fun ξ => (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 F ξ‖ ^ 2
  let C := (4 * (1 + (Module.finrank ℝ E : ℝ))) ^ s *
      ((∫ z, ‖F z‖ ^ 2) + (Module.finrank ℝ E : ℝ) * K)
  have hC : 0 ≤ C := by
    have hn : 0 ≤ ∫ z, ‖F z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    unfold C
    positivity
  have hm : Measurable G := by
    have hc := slice_fourier_continuous hi
    unfold G
    fun_prop
  have hn : 0 ≤ᵐ[volume] G := Eventually.of_forall fun ξ => by
    change 0 ≤ (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 F ξ‖ ^ 2
    positivity
  have hN := partialWeight_integral b hi h₂ hb
  have hfat := lintegral_liminf_le' (u := atTop)
    (f := fun N ξ => ENNReal.ofReal (partialWeight b s F N ξ)) (μ := volume)
    (fun N => (hN N).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal)
  have hlim : (∫⁻ ξ, ENNReal.ofReal (G ξ)) ≤ ENNReal.ofReal C := by
    refine le_trans ?_ (hfat.trans ?_)
    · refine lintegral_mono fun ξ => le_liminf_of_le ?_ ?_
      · isBoundedDefault
      · exact (pointwise_bound b hs hi h₂ ξ).mono fun _ h => ENNReal.ofReal_le_ofReal h
    refine liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall fun N => ?_))
    rw [← ofReal_integral_eq_lintegral_ofReal (hN N).1
      (Eventually.of_forall (partialWeight_nonneg b s F N))]
    exact ENNReal.ofReal_le_ofReal (hN N).2
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hn).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlim), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlim).trans_eq (ENNReal.toReal_ofReal hC)

end BoltzmannSoft.PhaseDifference
