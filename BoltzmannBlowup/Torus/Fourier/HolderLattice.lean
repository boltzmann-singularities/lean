module

public import BoltzmannBlowup.Torus.Fourier.Variables
public import BoltzmannBlowup.Torus.Construction.Counting

/-!
# The lattice sums of the Hölder endpoint (§4.4, `eq:holder`)

`n_k² d_k ≤ n_k^{-7/2}`, and `∑_k n_k^{-7/2} min(1, h n_k) ≲ h^{1/2}` for
`0 < h ≤ 1`. We subordinate the weight to Gaussians,
`n^{-7/2} min(1,hn) ≲ ∫_{h²/4}^1 h β^{1/4} e^{-βn²} dβ + ∫_0^{h²} β^{3/4} e^{-βn²} dβ`,
and use the theta bound `∑_k e^{-β n_k²} ≲ β^{-3/2}` (`gaussSum_le_small`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace BoltzmannBlowup.Torus

private theorem endpointLattice_nk_sq (k : Lattice) : nk k ^ 2 = 1 + ‖lat k‖ ^ 2 := by rw [nk, bracket_sq]

/-- `n_k² d_k ≤ n_k^{-7/2}`. -/
private theorem endpoint_nk_sq_dk_le (k : Lattice) : nk k ^ 2 * dk k ≤ nk k ^ (-(7 / 2) : ℝ) := by
  have hn := nk_pos k
  have hL := one_lt_Lk k
  unfold dk ck bk Rk
  set n := nk k
  set L := Lk k
  have hL0 : 0 < L := by linarith
  have e1 : n ^ (-(7 / 2) : ℝ) = n ^ (-3 : ℝ) * n ^ (2 : ℝ) / n ^ (1 : ℝ) / n ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hn, ← Real.rpow_sub hn, ← Real.rpow_sub hn]; norm_num
  have e2 : L ^ (-(9 / 10 : ℝ)) / L ^ (-(1 / 16 : ℝ)) ≤ 1 := by
    rw [← Real.rpow_sub hL0]; exact Real.rpow_le_one_of_one_le_of_nonpos hL.le (by norm_num)
  rw [e1, Real.rpow_one, Real.rpow_two]
  have h1 : 0 < n ^ (3 / 2 : ℝ) := by positivity
  have h2 : 0 < L ^ (-(1 / 16 : ℝ)) := by positivity
  have h3 : 0 < n ^ (-3 : ℝ) := by positivity
  have h4 : 0 < L ^ (-(9 / 10 : ℝ)) := by positivity
  have : n ^ 2 * (n ^ (-3 : ℝ) * L ^ (-(9 / 10 : ℝ)) / (n ^ (3 / 2 : ℝ) * L ^ (-(1 / 16 : ℝ))) / n) =
      (n ^ (-3 : ℝ) * n ^ 2 / n / n ^ (3 / 2 : ℝ)) *
        (L ^ (-(9 / 10 : ℝ)) / L ^ (-(1 / 16 : ℝ))) := by
    field_simp
  rw [this]
  have hpos : 0 < n ^ (-3 : ℝ) * n ^ 2 / n / n ^ (3 / 2 : ℝ) := by positivity
  calc _ ≤ (n ^ (-3 : ℝ) * n ^ 2 / n / n ^ (3 / 2 : ℝ)) * 1 := mul_le_mul_of_nonneg_left e2 hpos.le
    _ = _ := mul_one _

/-! ### Gaussian sums -/

/-- The constant of the theta bound. -/
private def endpointLatticeCG : ℝ := Real.exp 3 * (2 * Real.pi) ^ ((3 : ℝ) / 2)

private theorem endpointLatticeCG_pos : 0 < endpointLatticeCG := by unfold endpointLatticeCG; positivity

private theorem endpointLattice_gauss {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∑' k : Lattice, ENNReal.ofReal (Real.exp (-(β * nk k ^ 2))) ≤
      ENNReal.ofReal (endpointLatticeCG * β ^ (-(3 / 2) : ℝ)) := by
  calc ∑' k : Lattice, ENNReal.ofReal (Real.exp (-(β * nk k ^ 2))) ≤ gaussSum β 0 := by
        unfold gaussSum
        refine tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        rw [endpointLattice_nk_sq, zero_sub, norm_neg]
        nlinarith
    _ ≤ _ := gaussSum_le_small hβ hβ1 0
    _ = _ := by
        congr 1
        unfold endpointLatticeCG
        rw [Real.div_rpow (by positivity) hβ.le, div_eq_mul_inv, Real.rpow_neg hβ.le]
        ring_nf

/-! ### Subordination -/

/-- The Gaussian majorant of `n^{-7/2} min(1, hn)`. -/
private def endpointLatticeG (h n : ℝ) : ℝ≥0∞ :=
  (∫⁻ β in Ioc (h ^ 2 / 4) 1, ENNReal.ofReal (h * β ^ (1 / 4 : ℝ) * Real.exp (-(β * n ^ 2)))) +
    ∫⁻ β in Ioc 0 (h ^ 2), ENNReal.ofReal (β ^ (3 / 4 : ℝ) * Real.exp (-(β * n ^ 2)))

/-- A lower bound for a set integral over an interval. -/
private theorem endpointLattice_lower {a b m : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ∀ β ∈ Ioc a b, m ≤ f β) :
    ENNReal.ofReal (m * (b - a)) ≤ ∫⁻ β in Ioc a b, ENNReal.ofReal (f β) := by
  by_cases hm : m ≤ 0
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hm (by linarith))]
    exact zero_le
  push Not at hm
  calc ENNReal.ofReal (m * (b - a)) = ∫⁻ _ in Ioc a b, ENNReal.ofReal m := by
        rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul hm.le]
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioc fun β hβ => ENNReal.ofReal_le_ofReal (hf β hβ)

private theorem endpointLattice_pointwise {h n : ℝ} (hh : 0 < h) (hn : 1 ≤ n) :
    ENNReal.ofReal (n ^ (-(7 / 2) : ℝ) * min 1 (h * n)) ≤ ENNReal.ofReal (64 * Real.exp 1) * endpointLatticeG h n := by
  have hn0 : 0 < n := by linarith
  set x := n ^ (1 / 2 : ℝ) with hxdef
  have hx : 0 < x := by positivity
  have hx2 : x ^ 2 = n := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hn72 : n ^ (-(7 / 2) : ℝ) = (x ^ 7)⁻¹ := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_neg hn0.le]; norm_num
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hq : (1 / (2 * x)) ^ 4 = 1 / (16 * n ^ 2) := by rw [← hx2]; field_simp; ring
  have hq0 : 0 < 1 / (2 * x) := by positivity
  -- bounds on the powers on `[1/(16n²), ∞)`
  have hp14 : ∀ β, 1 / (16 * n ^ 2) ≤ β → 1 / (2 * x) ≤ β ^ (1 / 4 : ℝ) := by
    intro β hβ
    have := Real.rpow_le_rpow (by positivity) hβ (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have e : ((1 / (2 * x)) ^ 4) ^ (1 / 4 : ℝ) = 1 / (2 * x) := by
      rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast hq0.le (by norm_num)
    rwa [← hq, e] at this
  have hp34 : ∀ β, 1 / (16 * n ^ 2) ≤ β → (1 / (2 * x)) ^ 3 ≤ β ^ (3 / 4 : ℝ) := by
    intro β hβ
    have := Real.rpow_le_rpow (by positivity) hβ (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rwa [← hq, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le,
      show ((4 : ℕ) : ℝ) * (3 / 4) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  rcases le_total (h * n) (1 / 2) with hhn | hhn
  · -- small modes: the first integral
    have hmin : min 1 (h * n) = h * n := min_eq_right (by linarith)
    rw [hmin]
    have hsub : Ioc (1 / (16 * n ^ 2)) (1 / n ^ 2) ⊆ Ioc (h ^ 2 / 4) 1 := by
      refine Ioc_subset_Ioc ?_ ?_
      · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [mul_pos hh hn0]
      · rw [div_le_one (by positivity)]; nlinarith
    have hlow := endpointLattice_lower (a := 1 / (16 * n ^ 2)) (b := 1 / n ^ 2)
      (m := h * (1 / (2 * x)) * Real.exp (-1))
      (f := fun β => h * β ^ (1 / 4 : ℝ) * Real.exp (-(β * n ^ 2)))
      (one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg n])) (fun β hβ => by
        have hβ0 : 0 < β := lt_trans (by positivity) hβ.1
        have : 0 ≤ β ^ (1 / 4 : ℝ) := by positivity
        have hb1 : β * n ^ 2 ≤ 1 := by
          have := hβ.2; rw [le_div_iff₀ (by positivity)] at this; linarith
        have := hp14 β hβ.1.le
        have : Real.exp (-1) ≤ Real.exp (-(β * n ^ 2)) := Real.exp_le_exp.mpr (by linarith)
        gcongr)
    unfold endpointLatticeG
    refine le_trans ?_ (mul_le_mul' le_rfl ((hlow.trans (lintegral_mono_set hsub)).trans le_self_add))
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hn72, ← hx2]
    have : 64 * Real.exp 1 * (h * (1 / (2 * x)) * Real.exp (-1) * (1 / (x ^ 2) ^ 2 -
        1 / (16 * (x ^ 2) ^ 2))) = 30 * h / x ^ 5 := by
      field_simp
      rw [mul_assoc 64, show Real.exp 1 * Real.exp (-1) = 1 by rw [← Real.exp_add]; simp]
      norm_num
    rw [this]
    rw [show (x ^ 7)⁻¹ * (h * x ^ 2) = h / x ^ 5 by field_simp]
    have : 0 < h / x ^ 5 := by positivity
    rw [mul_div_assoc]
    linarith
  · -- large modes: the second integral
    have hmin : min 1 (h * n) ≤ 1 := min_le_left _ _
    have hsub : Ioc (1 / (16 * n ^ 2)) (1 / (4 * n ^ 2)) ⊆ Ioc 0 (h ^ 2) := by
      refine Ioc_subset_Ioc (by positivity) ?_
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hh hn0]
    have hlow := endpointLattice_lower (a := 1 / (16 * n ^ 2)) (b := 1 / (4 * n ^ 2))
      (m := (1 / (2 * x)) ^ 3 * Real.exp (-1))
      (f := fun β => β ^ (3 / 4 : ℝ) * Real.exp (-(β * n ^ 2)))
      (one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg n])) (fun β hβ => by
        have hβ0 : 0 < β := lt_trans (by positivity) hβ.1
        have : 0 ≤ β ^ (3 / 4 : ℝ) := by positivity
        have hb1 : β * n ^ 2 ≤ 1 := by
          have := hβ.2; rw [le_div_iff₀ (by positivity)] at this; linarith
        have := hp34 β hβ.1.le
        have : Real.exp (-1) ≤ Real.exp (-(β * n ^ 2)) := Real.exp_le_exp.mpr (by linarith)
        gcongr)
    unfold endpointLatticeG
    refine le_trans ?_ (mul_le_mul' le_rfl ((hlow.trans (lintegral_mono_set hsub)).trans le_add_self))
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hn72, ← hx2]
    have : 64 * Real.exp 1 * ((1 / (2 * x)) ^ 3 * Real.exp (-1) * (1 / (4 * (x ^ 2) ^ 2) -
        1 / (16 * (x ^ 2) ^ 2))) = 3 / 2 / x ^ 7 := by
      field_simp
      rw [mul_assoc 64, show Real.exp 1 * Real.exp (-1) = 1 by rw [← Real.exp_add]; simp]
      norm_num
    rw [this]
    have h7 : 0 < (x ^ 7)⁻¹ := by positivity
    calc (x ^ 7)⁻¹ * min 1 (h * x ^ 2) ≤ (x ^ 7)⁻¹ * 1 := by
          rw [hx2]; exact mul_le_mul_of_nonneg_left hmin h7.le
      _ ≤ 3 / 2 / x ^ 7 := by rw [mul_one, div_eq_mul_inv]; linarith

/-! ### Summation -/

/-- `∫_a^b c β^r dβ` in `ℝ≥0∞`. -/
private theorem endpointLattice_lintegral_rpow {a b c r : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hr : -1 < r ∨ 0 < a) (hr1 : r ≠ -1) :
    ∫⁻ β in Ioc a b, ENNReal.ofReal (c * β ^ r) =
      ENNReal.ofReal (c * ((b ^ (r + 1) - a ^ (r + 1)) / (r + 1))) := by
  have hii : IntervalIntegrable (fun β : ℝ => β ^ r) volume a b := by
    rcases hr with hr | hr
    · exact intervalIntegral.intervalIntegrable_rpow' hr
    · refine intervalIntegral.intervalIntegrable_rpow (Or.inr ?_)
      rw [uIcc_of_le hab]; exact fun h0 => by linarith [h0.1]
  have hint : IntegrableOn (fun β : ℝ => c * β ^ r) (Ioc a b) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hii).const_mul c
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun β hβ =>
      mul_nonneg hc (Real.rpow_nonneg (ha.trans hβ.1.le) _))),
    integral_const_mul, ← intervalIntegral.integral_of_le hab, integral_rpow]
  rcases hr with hr | hr
  · exact Or.inl hr
  · refine Or.inr ⟨hr1, ?_⟩
    rw [uIcc_of_le hab]; exact fun h0 => by linarith [h0.1]

private theorem endpointLattice_sum_G {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    ∑' k : Lattice, endpointLatticeG h (nk k) ≤ ENNReal.ofReal (12 * endpointLatticeCG * h ^ (1 / 2 : ℝ)) := by
  have hCG := endpointLatticeCG_pos
  have hmeas1 : ∀ k : Lattice, AEMeasurable (fun β : ℝ =>
      ENNReal.ofReal (h * β ^ (1 / 4 : ℝ) * Real.exp (-(β * nk k ^ 2))))
      (volume.restrict (Ioc (h ^ 2 / 4) 1)) := fun k => by fun_prop
  have hmeas2 : ∀ k : Lattice, AEMeasurable (fun β : ℝ =>
      ENNReal.ofReal (β ^ (3 / 4 : ℝ) * Real.exp (-(β * nk k ^ 2))))
      (volume.restrict (Ioc 0 (h ^ 2))) := fun k => by fun_prop
  unfold endpointLatticeG
  rw [tsum_add, ← lintegral_tsum hmeas1, ← lintegral_tsum hmeas2]
  have hb1 : ∀ β ∈ Ioc (h ^ 2 / 4) 1, ∑' k : Lattice,
      ENNReal.ofReal (h * β ^ (1 / 4 : ℝ) * Real.exp (-(β * nk k ^ 2))) ≤
      ENNReal.ofReal (h * endpointLatticeCG * β ^ (-(5 / 4) : ℝ)) := by
    intro β hβ
    have hβ0 : 0 < β := lt_of_le_of_lt (by positivity) hβ.1
    simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ h * β ^ (1 / 4 : ℝ))]
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul' le_rfl (endpointLattice_gauss hβ0 hβ.2)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show (-(5 / 4) : ℝ) = 1 / 4 + -(3 / 2) by norm_num, Real.rpow_add hβ0]
    ring
  have hb2 : ∀ β ∈ Ioc 0 (h ^ 2), ∑' k : Lattice,
      ENNReal.ofReal (β ^ (3 / 4 : ℝ) * Real.exp (-(β * nk k ^ 2))) ≤
      ENNReal.ofReal (endpointLatticeCG * β ^ (-(3 / 4) : ℝ)) := by
    intro β hβ
    have hβ0 : 0 < β := hβ.1
    have hβ1 : β ≤ 1 := hβ.2.trans (by nlinarith)
    simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ β ^ (3 / 4 : ℝ))]
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul' le_rfl (endpointLattice_gauss hβ0 hβ1)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show (-(3 / 4) : ℝ) = 3 / 4 + -(3 / 2) by norm_num, Real.rpow_add hβ0]
    ring
  have hh2 : h ^ 2 / 4 ≤ 1 := by nlinarith
  have I1 := (setLIntegral_mono' measurableSet_Ioc hb1).trans (le_of_eq
    (endpointLattice_lintegral_rpow (a := h ^ 2 / 4) (b := 1) (c := h * endpointLatticeCG) (r := -(5 / 4)) hh2
      (by positivity) (by positivity) (Or.inr (by positivity)) (by norm_num)))
  have I2 := (setLIntegral_mono' measurableSet_Ioc hb2).trans (le_of_eq
    (endpointLattice_lintegral_rpow (a := 0) (b := h ^ 2) (c := endpointLatticeCG) (r := -(3 / 4)) (by positivity)
      hCG.le le_rfl (Or.inl (by norm_num)) (by norm_num)))
  refine (add_le_add I1 I2).trans ?_
  rw [← ENNReal.ofReal_add (by
      have : (1 : ℝ) ^ (-(5 / 4) + 1 : ℝ) - (h ^ 2 / 4) ^ (-(5 / 4) + 1 : ℝ) ≤ 0 := by
        rw [Real.one_rpow]
        exact sub_nonpos.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) hh2
          (by norm_num))
      have : (-(5 / 4) + 1 : ℝ) < 0 := by norm_num
      exact mul_nonneg (by positivity) (div_nonneg_of_nonpos (by linarith) this.le))
    (by
      rw [Real.zero_rpow (by norm_num), sub_zero]
      exact mul_nonneg hCG.le (div_nonneg (by positivity) (by norm_num)))]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the explicit values
  set y := h ^ (1 / 2 : ℝ) with hydef
  have hy : 0 < y := by positivity
  have hy2 : y ^ 2 = h := by
    rw [hydef, ← Real.rpow_natCast, ← Real.rpow_mul hh.le]; norm_num
  have e1 : (h ^ 2) ^ (-(3 / 4) + 1 : ℝ) = y := by
    rw [← hy2, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hy.le]; norm_num
  have e2 : (h ^ 2 / 4) ^ (-(5 / 4) + 1 : ℝ) ≤ 2 / y := by
    have hq : (y / 2) ^ 4 ≤ h ^ 2 / 4 := by
      rw [← hy2]; have : 0 < y ^ 4 := by positivity
      nlinarith
    calc (h ^ 2 / 4) ^ (-(5 / 4) + 1 : ℝ) ≤ ((y / 2) ^ 4) ^ (-(5 / 4) + 1 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hq (by norm_num)
      _ = 2 / y := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            show ((4 : ℕ) : ℝ) * (-(5 / 4) + 1) = -1 by norm_num, Real.rpow_neg_one]
          field_simp
  rw [e1, Real.one_rpow, Real.zero_rpow (by norm_num), sub_zero]
  have h1 : h * endpointLatticeCG * ((1 - (h ^ 2 / 4) ^ (-(5 / 4) + 1 : ℝ)) / (-(5 / 4) + 1)) ≤
      h * endpointLatticeCG * (4 * (2 / y)) := by
    have : (1 - (h ^ 2 / 4) ^ (-(5 / 4) + 1 : ℝ)) / (-(5 / 4) + 1) =
        4 * ((h ^ 2 / 4) ^ (-(5 / 4) + 1 : ℝ) - 1) := by ring
    rw [this]
    have : 0 ≤ h * endpointLatticeCG := by positivity
    gcongr
    linarith
  have h2 : h * endpointLatticeCG * (4 * (2 / y)) = 8 * endpointLatticeCG * y := by
    rw [← hy2]; field_simp; norm_num
  have h3 : endpointLatticeCG * (y / (-(3 / 4) + 1)) = 4 * endpointLatticeCG * y := by ring
  rw [h3]
  nlinarith [mul_pos hCG hy]

/-- **The lattice sums of the Hölder endpoint** (§4.4). -/
theorem endpoint_lattice_holder : Summable (fun k : Lattice => nk k ^ 2 * dk k) ∧
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∑' k : Lattice, nk k ^ 2 * min 1 (h * nk k) * dk k ≤ C₀ * h ^ (1 / 2 : ℝ) := by
  have hCG := endpointLatticeCG_pos
  set C₁ := 64 * Real.exp 1 * (12 * endpointLatticeCG)
  have hC₁ : 0 ≤ C₁ := by positivity
  -- the bound in `ℝ≥0∞`
  have key : ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∑' k : Lattice, ENNReal.ofReal (nk k ^ 2 * min 1 (h * nk k) * dk k) ≤
        ENNReal.ofReal (C₁ * h ^ (1 / 2 : ℝ)) := by
    intro h hh hh1
    calc ∑' k : Lattice, ENNReal.ofReal (nk k ^ 2 * min 1 (h * nk k) * dk k)
        ≤ ∑' k : Lattice, ENNReal.ofReal (64 * Real.exp 1) * endpointLatticeG h (nk k) := by
          refine tsum_le_tsum fun k => le_trans (ENNReal.ofReal_le_ofReal ?_)
            (endpointLattice_pointwise hh (one_le_nk k))
          have := endpoint_nk_sq_dk_le k
          have hm : 0 ≤ min 1 (h * nk k) := le_min zero_le_one (by have := nk_pos k; positivity)
          calc nk k ^ 2 * min 1 (h * nk k) * dk k = min 1 (h * nk k) * (nk k ^ 2 * dk k) := by ring
            _ ≤ min 1 (h * nk k) * nk k ^ (-(7 / 2) : ℝ) := mul_le_mul_of_nonneg_left this hm
            _ = _ := mul_comm _ _
      _ = ENNReal.ofReal (64 * Real.exp 1) * ∑' k : Lattice, endpointLatticeG h (nk k) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (64 * Real.exp 1) * ENNReal.ofReal (12 * endpointLatticeCG * h ^ (1 / 2 : ℝ)) :=
          mul_le_mul' le_rfl (endpointLattice_sum_G hh hh1)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          simp only [C₁]
          ring
  have hnn : ∀ h : ℝ, 0 < h → ∀ k : Lattice, 0 ≤ nk k ^ 2 * min 1 (h * nk k) * dk k := by
    intro h hh k
    have := nk_pos k; have := dk_pos k
    have : 0 ≤ min 1 (h * nk k) := le_min zero_le_one (by positivity)
    positivity
  have hsumm : ∀ h : ℝ, 0 < h → h ≤ 1 →
      Summable (fun k : Lattice => nk k ^ 2 * min 1 (h * nk k) * dk k) := by
    intro h hh hh1
    have := ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (key h hh hh1))
    simpa [ENNReal.toReal_ofReal (hnn h hh _)] using this
  refine ⟨?_, C₁, hC₁, fun h hh hh1 => ?_⟩
  · have := hsumm 1 one_pos le_rfl
    refine this.congr fun k => ?_
    rw [one_mul, min_eq_left (one_le_nk k), mul_one]
  · have h1 := key h hh hh1
    rw [← ENNReal.ofReal_tsum_of_nonneg (hnn h hh) (hsumm h hh hh1)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1

end BoltzmannBlowup.Torus
