module

public import BoltzmannBlowup.Torus.Fourier.CutoffProduct

/-!
# The uniform `H⁴` tail bound after a cutoff (§4.4, `sec:trace`)

Let `χ` be a cutoff with the Fourier facts `PhaseCutoffChi χ R C` and `u` a slice bounded by
`B W(t)` with the coefficient bound `|u_k(v)| ≤ A d_k` and moving-frame majorants `Ψ`
satisfying (4.3), `eq:four`. With `h = χ u`:

* `phaseCutoff_E1`: `w_k² |h_k(v)| ≤ 1_{|v| ≤ R} F_k`, where `F = c * e` is a lattice convolution
  of `c_m = 4C w_m⁻⁴` and `e_j = A w_j² d_j`, so `F ∈ ℓ²`;
* `phaseCutoff_E2`: `w(ζ)² |ĥ(k, ζ + τk)| ≤ H(k,ζ)`, where `H = K * G` is a convolution on
  `ℤ³ × ℝ³` of `K = c w^{-4}` and `G(j,ζ) = w(ζ)² Ψ_j(2πζ)`, so `H ∈ L²`;
* `phaseCutoff_E3`: the part of `‖h‖²_{H⁴}` where the weight exceeds `N` is at most
  `phaseCutoffT N`, which does not depend on `u` and tends to zero (`phaseCutoff_T_tendsto`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Torus

/-! ### The majorants -/

/-- The kernel `c_m = 4 C w_m^{-4}` of the spatial convolution. -/
def phaseCutoffCA (C : ℝ) (m : Lattice) : ℝ≥0∞ := ENNReal.ofReal (4 * C * (phaseCutoffWk m ^ 4)⁻¹)

/-- The sequence `e_j = A w_j² d_j`. -/
def phaseCutoffEA (A : ℝ) (j : Lattice) : ℝ≥0∞ := ENNReal.ofReal (A * (phaseCutoffWk j ^ 2 * dk j))

/-- The `ℓ²` majorant `F = c * e` of the weighted spatial coefficients. -/
def phaseCutoffF (C A : ℝ) (k : Lattice) : ℝ≥0∞ := ∑' m, phaseCutoffCA C m * phaseCutoffEA A (k - m)

/-- The kernel `K = 4·3⁶ C w^{-4}` on `ℤ³ × ℝ³`. -/
def phaseCutoffKb (C : ℝ) (q : Lattice × Vel) : ℝ≥0∞ :=
  ENNReal.ofReal (4 * 3 ^ 6 * C * (phaseCutoffW q.1 q.2 ^ 4)⁻¹)

/-- `G(j,ζ) = w(ζ)² Ψ_j(2πζ)`. -/
def phaseCutoffGb (Ψ : Lattice → Vel → ℝ≥0∞) (p : Lattice × Vel) : ℝ≥0∞ :=
  ENNReal.ofReal (phaseCutoffWv p.2 ^ 2) * Ψ p.1 ((2 * Real.pi) • p.2)

/-- The `L²` majorant `H = K * G` of the weighted phase coefficients in the moving frame. -/
def phaseCutoffH (C : ℝ) (Ψ : Lattice → Vel → ℝ≥0∞) (p : Lattice × Vel) : ℝ≥0∞ :=
  ∫⁻ q, phaseCutoffKb C q * phaseCutoffGb Ψ (p - q) ∂phaseCutoffν

/-- The uniform bound for the part of the `H⁴` norm where the weight exceeds `N`. -/
def phaseCutoffT (R C A : ℝ) (Ψ : Lattice → Vel → ℝ≥0∞) (N : ℝ) : ℝ≥0∞ :=
  5 ^ 4 * (volume (Metric.closedBall (0 : Vel) R) *
      ∑' k, (if N / 5 < phaseCutoffWk k then phaseCutoffF C A k ^ 2 else 0) +
    ∫⁻ p, (if N / 5 < phaseCutoffWv p.2 then phaseCutoffH C Ψ p ^ 2 else 0) ∂phaseCutoffν)

private theorem phaseCutoff_measurable_Kb (C : ℝ) : Measurable (phaseCutoffKb C) := by
  refine phaseCutoff_measurable_of_slices fun k => ?_
  unfold phaseCutoffKb phaseCutoffW; fun_prop

private theorem phaseCutoff_measurable_Gb {Ψ : Lattice → Vel → ℝ≥0∞} (hΨ : ∀ k, Measurable (Ψ k)) :
    Measurable (phaseCutoffGb Ψ) := by
  refine phaseCutoff_measurable_of_slices fun k => ?_
  unfold phaseCutoffGb
  exact (ENNReal.measurable_ofReal.comp ((phaseCutoff_measurable_wv.comp measurable_id).pow_const 2)).mul
    ((hΨ k).comp (measurable_const_smul _))

private theorem phaseCutoff_measurable_H (C : ℝ) {Ψ : Lattice → Vel → ℝ≥0∞} (hΨ : ∀ k, Measurable (Ψ k)) :
    Measurable (phaseCutoffH C Ψ) := by
  have hm : Measurable (fun z : (Lattice × Vel) × (Lattice × Vel) =>
      phaseCutoffKb C z.2 * phaseCutoffGb Ψ (z.1 - z.2)) :=
    ((phaseCutoff_measurable_Kb C).comp measurable_snd).mul
      ((phaseCutoff_measurable_Gb hΨ).comp (measurable_fst.sub measurable_snd))
  exact hm.lintegral_prod_right'

/-! ### Finiteness of the majorants -/

private theorem phaseCutoff_F_sq_lt_top {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) :
    ∑' k, phaseCutoffF C A k ^ 2 < ⊤ := by
  have hY := phaseCutoff_young (μ := (Measure.count : Measure Lattice)) (K := phaseCutoffCA C)
    (F := phaseCutoffEA A) (measurable_of_countable _) (measurable_of_countable _)
  simp only [lintegral_count] at hY
  have h1 : ∑' m, phaseCutoffCA C m < ⊤ := by
    unfold phaseCutoffCA
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by have := phaseCutoff_wk_pos m; positivity)
      ((phaseCutoff_wk_inv_summable (by norm_num)).mul_left (4 * C))]
    exact ENNReal.ofReal_lt_top
  have h2 : ∑' j, phaseCutoffEA A j ^ 2 < ⊤ := by
    unfold phaseCutoffEA
    have : ∀ j, ENNReal.ofReal (A * (phaseCutoffWk j ^ 2 * dk j)) ^ 2 =
        ENNReal.ofReal (A ^ 2 * (phaseCutoffWk j ^ 4 * dk j ^ 2)) := by
      intro j
      rw [← ENNReal.ofReal_pow (by have := phaseCutoff_wk_pos j; have := dk_pos j; positivity)]
      congr 1; ring
    simp_rw [this]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by have := phaseCutoff_wk_pos j; positivity)
      (phaseCutoff_wk_dk_summable.mul_left _)]
    exact ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt hY (ENNReal.mul_lt_top (ENNReal.pow_lt_top h1) h2)

private theorem phaseCutoff_Gb_sq_lt_top {M : ℝ} {Ψ : Lattice → Vel → ℝ≥0∞} (hΨ : MajorantBounds M Ψ) :
    ∫⁻ p, phaseCutoffGb Ψ p ^ 2 ∂phaseCutoffν < ⊤ := by
  have hM : MajorantBounds (max M 0) Ψ := hΨ.nonneg
  set M' := max M 0
  have hM0 : 0 ≤ M' := le_max_right _ _
  rw [phaseCutoff_lintegral_ν ((phaseCutoff_measurable_Gb hΨ.measurable).pow_const 2)]
  have hpt : ∀ j ζ, phaseCutoffGb Ψ (j, ζ) ^ 2 ≤
      ENNReal.ofReal (M' ^ 2 * bk j ^ 2) * ENNReal.ofReal ((phaseCutoffWv ζ ^ 2)⁻¹) := by
    intro j ζ
    unfold phaseCutoffGb
    have hs := hM.sup j ((2 * Real.pi) • ζ)
    have hb := bk_pos j
    have hz := bracket_rpow_neg_six_pos ((2 * Real.pi) • ζ)
    calc (ENNReal.ofReal (phaseCutoffWv (j, ζ).2 ^ 2) * Ψ (j, ζ).1 ((2 * Real.pi) • (j, ζ).2)) ^ 2
        ≤ (ENNReal.ofReal (phaseCutoffWv ζ ^ 2) *
            ENNReal.ofReal (M' * bk j * bracket ((2 * Real.pi) • ζ) ^ (-6 : ℝ))) ^ 2 := by
          gcongr
      _ = ENNReal.ofReal ((phaseCutoffWv ζ ^ 2 * (M' * bk j *
            bracket ((2 * Real.pi) • ζ) ^ (-6 : ℝ))) ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [bracket_rpow_neg_six_eq_inv, ← phaseCutoff_wv_eq]
          have := phaseCutoff_wv_pos ζ
          field_simp
  calc ∑' j, ∫⁻ ζ, phaseCutoffGb Ψ (j, ζ) ^ 2
      ≤ ∑' j, ENNReal.ofReal (M' ^ 2 * bk j ^ 2) * ∫⁻ ζ, ENNReal.ofReal ((phaseCutoffWv ζ ^ 2)⁻¹) := by
        refine tsum_le_tsum fun j => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono fun ζ => hpt j ζ
    _ = (∑' j, ENNReal.ofReal (M' ^ 2 * bk j ^ 2)) *
          ∫⁻ ζ, ENNReal.ofReal ((phaseCutoffWv ζ ^ 2)⁻¹) := ENNReal.tsum_mul_right
    _ < ⊤ := by
        refine ENNReal.mul_lt_top ?_ phaseCutoff_wv_inv_sq_lintegral
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
          (lattice_sums_sobolev.2.mul_left _)]
        exact ENNReal.ofReal_lt_top

private theorem phaseCutoff_Kb_lt_top {C : ℝ} (hC : 0 ≤ C) : ∫⁻ q, phaseCutoffKb C q ∂phaseCutoffν < ⊤ := by
  have h : ∀ q : Lattice × Vel, phaseCutoffKb C q =
      ENNReal.ofReal (4 * 3 ^ 6 * C) * ENNReal.ofReal ((phaseCutoffW q.1 q.2 ^ 4)⁻¹) := by
    intro q
    unfold phaseCutoffKb
    rw [← ENNReal.ofReal_mul (by positivity)]
  simp_rw [h]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top phaseCutoff_w_inv_lintegral

private theorem phaseCutoff_H_sq_lt_top {C M : ℝ} (hC : 0 ≤ C) {Ψ : Lattice → Vel → ℝ≥0∞}
    (hΨ : MajorantBounds M Ψ) : ∫⁻ p, phaseCutoffH C Ψ p ^ 2 ∂phaseCutoffν < ⊤ :=
  lt_of_le_of_lt (phaseCutoff_young (phaseCutoff_measurable_Kb C) (phaseCutoff_measurable_Gb hΨ.measurable))
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top (phaseCutoff_Kb_lt_top hC)) (phaseCutoff_Gb_sq_lt_top hΨ))

/-- The tail bound `phaseCutoffT N` is finite. -/
theorem phaseCutoff_T_lt_top {R C A M : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) {Ψ : Lattice → Vel → ℝ≥0∞}
    (hΨ : MajorantBounds M Ψ) (N : ℝ) : phaseCutoffT R C A Ψ N < ⊤ := by
  unfold phaseCutoffT
  refine ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · refine ENNReal.mul_lt_top measure_closedBall_lt_top
      (lt_of_le_of_lt (tsum_le_tsum fun k => ?_) (phaseCutoff_F_sq_lt_top hC hA))
    split_ifs <;> simp
  · refine lt_of_le_of_lt (lintegral_mono fun p => ?_) (phaseCutoff_H_sq_lt_top hC hΨ)
    split_ifs <;> simp

/-- The tail bound `phaseCutoffT N` tends to zero as `N → ∞`. -/
theorem phaseCutoff_T_tendsto {R C A M : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) {Ψ : Lattice → Vel → ℝ≥0∞}
    (hΨ : MajorantBounds M Ψ) : Tendsto (phaseCutoffT R C A Ψ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℝ => ∑' k, (if N / 5 < phaseCutoffWk k then phaseCutoffF C A k ^ 2 else 0))
      atTop (𝓝 0) := by
    refine endpoint_tsum_tendsto_zero _ (fun k => phaseCutoffF C A k ^ 2) (phaseCutoff_F_sq_lt_top hC hA).ne
      (Eventually.of_forall fun N k => by split_ifs <;> simp) fun k => ?_
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop (5 * phaseCutoffWk k)] with N hN
    simp [show ¬ (N / 5 < phaseCutoffWk k) by linarith]
  have h2 : Tendsto (fun N : ℝ => ∫⁻ p, (if N / 5 < phaseCutoffWv p.2 then phaseCutoffH C Ψ p ^ 2 else 0)
      ∂phaseCutoffν) atTop (𝓝 0) := by
    have := tendsto_lintegral_filter_of_dominated_convergence (μ := phaseCutoffν) (l := atTop)
      (F := fun (N : ℝ) p => if N / 5 < phaseCutoffWv p.2 then phaseCutoffH C Ψ p ^ 2 else 0)
      (f := fun _ => 0) (fun p => phaseCutoffH C Ψ p ^ 2)
      (Eventually.of_forall fun N => Measurable.ite
        (measurableSet_lt measurable_const (phaseCutoff_measurable_wv.comp measurable_snd))
        ((phaseCutoff_measurable_H C hΨ.measurable).pow_const 2) measurable_const)
      (Eventually.of_forall fun N => ae_of_all _ fun p => by split_ifs <;> simp)
      (phaseCutoff_H_sq_lt_top hC hΨ).ne
      (ae_of_all _ fun p => by
        refine tendsto_nhds_of_eventually_eq ?_
        filter_upwards [eventually_ge_atTop (5 * phaseCutoffWv p.2)] with N hN
        simp [show ¬ (N / 5 < phaseCutoffWv p.2) by linarith])
    simpa using this
  have h3 := (ENNReal.Tendsto.const_mul h1 (Or.inr measure_closedBall_lt_top.ne :
    (0 : ℝ≥0∞) ≠ 0 ∨ volume (Metric.closedBall (0 : Vel) R) ≠ ⊤)).add h2
  have h4 := ENNReal.Tendsto.const_mul h3 (Or.inr (by norm_num : (5 : ℝ≥0∞) ^ 4 ≠ ⊤))
  have h5 : (5 : ℝ≥0∞) ^ 4 * (volume (Metric.closedBall (0 : Vel) R) * 0 + 0) = 0 := by simp
  rw [h5] at h4
  exact h4

/-! ### The pointwise estimates -/

variable {χ : Vel → Vel → ℝ} {R Cχ : ℝ}

/-- `χ u` is again bounded by the weight. -/
theorem phaseCutoff_slice_mul (hχ : PhaseCutoffChi χ R Cχ) {B t : ℝ} {u : Vel → Vel → ℝ}
    (hu : SliceBound B t u) : SliceBound (Cχ * B) t (fun x v => χ x v * u x v) where
  measurable := hχ.cont.measurable.mul hu.measurable
  bound x v := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul (hχ.bound x v) (hu.bound x v) (abs_nonneg _) (phaseCutoff_C_nonneg hχ)

/-- **(E1)** `w_k² |(χu)_k(v)| ≤ 1_{|v| ≤ R} F_k`. -/
private theorem phaseCutoff_E1 (hχ : PhaseCutoffChi χ R Cχ) {A B t : ℝ} {u : Vel → Vel → ℝ}
    (hu : SliceBound B t u) (hco : ∀ j v, ‖xCoeff u j v‖ ≤ A * dk j) (k : Lattice) (v : Vel) :
    ENNReal.ofReal (phaseCutoffWk k ^ 2) * ‖xCoeff (fun x v => χ x v * u x v) k v‖ₑ ≤
      (Metric.closedBall (0 : Vel) R).indicator (fun _ => phaseCutoffF Cχ A k) v := by
  have hC := phaseCutoff_C_nonneg hχ
  by_cases hv : v ∈ Metric.closedBall (0 : Vel) R
  swap
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hv
    have : xCoeff (fun x v => χ x v * u x v) k v = 0 := by
      simp [xCoeff, hχ.zero _ v hv]
    simp [this]
  rw [indicator_of_mem hv]
  refine (mul_le_mul' le_rfl (phaseCutoff_xCoeff_mul_le hχ hu k v)).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun m => ?_
  unfold phaseCutoffCA phaseCutoffEA
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by
      have := phaseCutoff_wk_pos m; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := hχ.xdecay m v
  have h2 := hco (k - m) v
  have hP := phaseCutoff_wk_sub_le k m
  have hm := phaseCutoff_wk_pos m
  have hkm := phaseCutoff_wk_pos (k - m)
  have hk := phaseCutoff_wk_pos k
  have hd := dk_pos (k - m)
  have hP2 : phaseCutoffWk k ^ 2 ≤ 4 * phaseCutoffWk m ^ 2 * phaseCutoffWk (k - m) ^ 2 := by
    calc phaseCutoffWk k ^ 2 ≤ (2 * phaseCutoffWk m * phaseCutoffWk (k - m)) ^ 2 := by gcongr
      _ = _ := by ring
  calc phaseCutoffWk k ^ 2 * (‖xCoeff χ m v‖ * ‖xCoeff u (k - m) v‖)
      ≤ (4 * phaseCutoffWk m ^ 2 * phaseCutoffWk (k - m) ^ 2) *
          ((Cχ * (phaseCutoffWk m ^ 6)⁻¹) * (A * dk (k - m))) := by
        gcongr
    _ = 4 * Cχ * (phaseCutoffWk m ^ 4)⁻¹ * (A * (phaseCutoffWk (k - m) ^ 2 * dk (k - m))) := by
        field_simp

private theorem phaseCutoff_abs_tau_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) : |τ t| ≤ 1 := by
  unfold τ; rw [abs_le]; constructor <;> linarith [ht.1, ht.2]

/-- **(E2)** `w(ζ)² |(χu)^(k, ζ + τk)| ≤ H(k,ζ)`. -/
private theorem phaseCutoff_E2 (hχ : PhaseCutoffChi χ R Cχ) {M : ℝ} {Ψ : Lattice → Vel → ℝ≥0∞}
    (hΨ : MajorantBounds M Ψ) {B t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) {u : Vel → Vel → ℝ}
    (hu : SliceBound B t u)
    (hfr : ∀ j η, ‖phaseCoeff u j η‖ₑ ≤ Ψ j ((2 * Real.pi) • η - τ t • Kf j))
    (k : Lattice) (ζ : Vel) :
    ENNReal.ofReal (phaseCutoffWv ζ ^ 2) * ‖phaseCoeff (fun x v => χ x v * u x v) k (ζ + τ t • lat k)‖ₑ
      ≤ phaseCutoffH Cχ Ψ (k, ζ) := by
  have hC := phaseCutoff_C_nonneg hχ
  have hτ := phaseCutoff_abs_tau_le ht
  have hmeas : Measurable (fun q : Lattice × Vel => phaseCutoffKb Cχ q * phaseCutoffGb Ψ ((k, ζ) - q)) :=
    (phaseCutoff_measurable_Kb Cχ).mul ((phaseCutoff_measurable_Gb hΨ.measurable).comp
      (measurable_const.sub measurable_id))
  unfold phaseCutoffH
  rw [phaseCutoff_lintegral_ν hmeas]
  refine (mul_le_mul' le_rfl (phaseCutoff_phaseCoeff_mul_le hχ hu k _)).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun m => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_right_eq_self _ (τ t • lat m)]
  refine lintegral_mono fun μ => ?_
  -- the pointwise bound
  have hφ : ‖phaseCoeff u (k - m) (ζ + τ t • lat k - (μ + τ t • lat m))‖ₑ ≤
      Ψ (k - m) ((2 * Real.pi) • (ζ - μ)) := by
    refine (hfr _ _).trans (le_of_eq ?_)
    congr 1
    simp only [Kf, phaseCutoff_lat_sub, smul_sub, smul_add, smul_smul]
    rw [mul_comm (τ t) (2 * Real.pi)]
    abel
  have hχ' : ‖phaseCoeff χ m (μ + τ t • lat m)‖ₑ ≤
      ENNReal.ofReal (3 ^ 6 * Cχ * (phaseCutoffW m μ ^ 6)⁻¹) := by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((hχ.pdecay m _).trans ?_)
    have h1 := phaseCutoff_w_shift_le hτ m μ
    have h2 := phaseCutoff_w_pos m μ
    have h3 := phaseCutoff_w_pos m (μ + τ t • lat m)
    rw [mul_assoc, mul_comm (3 ^ 6 : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), ← div_eq_inv_mul,
      div_le_iff₀ (by positivity)]
    calc phaseCutoffW m μ ^ 6 ≤ (3 * phaseCutoffW m (μ + τ t • lat m)) ^ 6 := by gcongr
      _ = _ := by ring
  have hw : phaseCutoffWv ζ ^ 2 * (3 ^ 6 * Cχ * (phaseCutoffW m μ ^ 6)⁻¹) ≤
      4 * 3 ^ 6 * Cχ * (phaseCutoffW m μ ^ 4)⁻¹ * phaseCutoffWv (ζ - μ) ^ 2 := by
    have hP := phaseCutoff_wv_sub_le ζ μ
    have h1 := phaseCutoff_wv_le_w m μ
    have h2 := phaseCutoff_wv_pos μ
    have h3 := phaseCutoff_wv_pos (ζ - μ)
    have h4 := phaseCutoff_w_pos m μ
    have h5 := phaseCutoff_wv_pos ζ
    have hP2 : phaseCutoffWv ζ ^ 2 ≤ 4 * phaseCutoffW m μ ^ 2 * phaseCutoffWv (ζ - μ) ^ 2 := by
      calc phaseCutoffWv ζ ^ 2 ≤ (2 * phaseCutoffWv μ * phaseCutoffWv (ζ - μ)) ^ 2 := by gcongr
        _ ≤ (2 * phaseCutoffW m μ * phaseCutoffWv (ζ - μ)) ^ 2 := by gcongr
        _ = _ := by ring
    calc phaseCutoffWv ζ ^ 2 * (3 ^ 6 * Cχ * (phaseCutoffW m μ ^ 6)⁻¹)
        ≤ (4 * phaseCutoffW m μ ^ 2 * phaseCutoffWv (ζ - μ) ^ 2) * (3 ^ 6 * Cχ * (phaseCutoffW m μ ^ 6)⁻¹) := by
          gcongr
      _ = _ := by field_simp
  calc ENNReal.ofReal (phaseCutoffWv ζ ^ 2) * (‖phaseCoeff χ m (μ + τ t • lat m)‖ₑ *
        ‖phaseCoeff u (k - m) (ζ + τ t • lat k - (μ + τ t • lat m))‖ₑ)
      ≤ ENNReal.ofReal (phaseCutoffWv ζ ^ 2) * (ENNReal.ofReal (3 ^ 6 * Cχ * (phaseCutoffW m μ ^ 6)⁻¹) *
          Ψ (k - m) ((2 * Real.pi) • (ζ - μ))) := by gcongr
    _ = ENNReal.ofReal (phaseCutoffWv ζ ^ 2 * (3 ^ 6 * Cχ * (phaseCutoffW m μ ^ 6)⁻¹)) *
          Ψ (k - m) ((2 * Real.pi) • (ζ - μ)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by have := phaseCutoff_wv_pos ζ; positivity)]
    _ ≤ ENNReal.ofReal (4 * 3 ^ 6 * Cχ * (phaseCutoffW m μ ^ 4)⁻¹ * phaseCutoffWv (ζ - μ) ^ 2) *
          Ψ (k - m) ((2 * Real.pi) • (ζ - μ)) := by gcongr
    _ = phaseCutoffKb Cχ (m, μ) * phaseCutoffGb Ψ ((k, ζ) - (m, μ)) := by
        unfold phaseCutoffKb phaseCutoffGb
        simp only [Prod.mk_sub_mk]
        rw [ENNReal.ofReal_mul (by have := phaseCutoff_w_pos m μ; positivity), mul_assoc]

/-! ### Plancherel and the tail bound -/

/-- Plancherel in velocity for the coefficients of a slice bounded by the weight. -/
private theorem phaseCutoff_plancherel {B t : ℝ} {u : Vel → Vel → ℝ} (hu : SliceBound B t u) (k : Lattice) :
    ∫⁻ η, ‖phaseCoeff u k η‖ₑ ^ 2 = ∫⁻ v, ‖xCoeff u k v‖ₑ ^ 2 := by
  obtain ⟨Wm, hWm, hW⟩ := W_bounded
  have hB : 0 ≤ B := by
    have h1 := (abs_nonneg _).trans (hu.bound 0 0)
    have h2 := W_pos t 0 0
    by_contra hB; push Not at hB; nlinarith
  set f : Vel → ℂ := fun v => xCoeff u k v
  have hf : Integrable f :=
    Integrable.mono' ((W_cell_integrable t).2.const_mul B)
      (xCoeff_measurable hu.measurable k).aestronglyMeasurable
      (Eventually.of_forall fun v => hu.xCoeff_norm_le k v)
  have hfin : IsFiniteMeasure (volume.restrict cell) :=
    isFiniteMeasure_restrict.mpr (by rw [loss_volume_cell]; exact ENNReal.one_ne_top)
  have hbd : ∀ v, ‖f v‖ ≤ B * Wm := by
    intro v
    refine (hu.xCoeff_norm_le k v).trans (mul_le_mul_of_nonneg_left ?_ hB)
    calc ∫ x in cell, W t x v ≤ ∫ x in cell, Wm :=
          integral_mono ((W_cell_integrable t).1 v) (integrable_const _) fun x => hW t x v
      _ = Wm := by simp [Measure.real, loss_volume_cell]
  have h2 : Integrable (fun v => ‖f v‖ ^ 2) := by
    refine (hf.norm.const_mul (B * Wm)).mono' (hf.aestronglyMeasurable.norm.pow 2) ?_
    · refine Eventually.of_forall fun v => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
      exact mul_le_mul_of_nonneg_right (hbd v) (norm_nonneg _)
  obtain ⟨hi, he⟩ := slice_plancherel hf h2
  have hF : ∀ η, 𝓕 f η = phaseCoeff u k η := fun η => (phaseCutoff_phaseCoeff_eq_fourier u k η).symm
  simp only [hF] at hi he
  have e1 : ∀ η, ‖phaseCoeff u k η‖ₑ ^ 2 = ENNReal.ofReal (‖phaseCoeff u k η‖ ^ 2) := fun η => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have e2 : ∀ v, ‖xCoeff u k v‖ₑ ^ 2 = ENNReal.ofReal (‖f v‖ ^ 2) := fun v => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [e1, e2]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun η => by positivity),
    ← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun v => by positivity), he]

private theorem phaseCutoff_pt_aux {w a c : ℝ} (hw0 : 0 ≤ w) (ha : w ≤ 5 * a) (hc : 0 ≤ c) :
    ENNReal.ofReal (w ^ 4 * c) ≤ 5 ^ 4 * (ENNReal.ofReal (a ^ 4) * ENNReal.ofReal c) := by
  have ha0 : 0 ≤ a := by linarith
  rw [← ENNReal.ofReal_mul (by positivity), show (5 : ℝ≥0∞) ^ 4 = ENNReal.ofReal (5 ^ 4) by
    norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc w ^ 4 * c ≤ (5 * a) ^ 4 * c := by gcongr
    _ = _ := by ring

/-- **(E3)** The part of `‖χ u‖²_{H⁴}` where the weight exceeds `N` is at most `phaseCutoffT N`. -/
theorem phaseCutoff_E3 (hχ : PhaseCutoffChi χ R Cχ) {A M : ℝ} {Ψ : Lattice → Vel → ℝ≥0∞}
    (hΨ : MajorantBounds M Ψ) {B t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) {u : Vel → Vel → ℝ}
    (hu : SliceBound B t u) (hco : ∀ j v, ‖xCoeff u j v‖ ≤ A * dk j)
    (hfr : ∀ j η, ‖phaseCoeff u j η‖ₑ ≤ Ψ j ((2 * Real.pi) • η - τ t • Kf j)) (N : ℝ) :
    ∑' k, ∫⁻ η, (if N < phaseCutoffW k η then ENNReal.ofReal (phaseCutoffW k η ^ 4 *
      ‖phaseCoeff (fun x v => χ x v * u x v) k η‖ ^ 2) else 0) ≤ phaseCutoffT R Cχ A Ψ N := by
  set h : Vel → Vel → ℝ := fun x v => χ x v * u x v with hh_def
  have hh : SliceBound (Cχ * B) t h := phaseCutoff_slice_mul hχ hu
  have hτ := phaseCutoff_abs_tau_le ht
  have hcont : ∀ k, Continuous (fun η => phaseCoeff h k η) := endpoint_phaseCoeff_continuous hh
  have hm2 : ∀ k, Measurable (fun η => ‖phaseCoeff h k η‖ₑ ^ 2) := fun k =>
    (hcont k).measurable.eNorm.pow_const 2
  set f1 : Lattice → Vel → ℝ≥0∞ := fun k η =>
    if N / 5 < phaseCutoffWk k then ENNReal.ofReal (phaseCutoffWk k ^ 4) * ‖phaseCoeff h k η‖ₑ ^ 2 else 0
  set f2 : Lattice → Vel → ℝ≥0∞ := fun k η =>
    if N / 5 < phaseCutoffWv (η - τ t • lat k) then
      ENNReal.ofReal (phaseCutoffWv (η - τ t • lat k) ^ 4) * ‖phaseCoeff h k η‖ₑ ^ 2 else 0
  have hf1 : ∀ k, Measurable (f1 k) := by
    intro k
    simp only [f1]
    split_ifs
    · exact measurable_const.mul (hm2 k)
    · exact measurable_const
  have hpt : ∀ k η, (if N < phaseCutoffW k η then ENNReal.ofReal (phaseCutoffW k η ^ 4 *
      ‖phaseCoeff h k η‖ ^ 2) else 0) ≤ 5 ^ 4 * (f1 k η + f2 k η) := by
    intro k η
    by_cases hN : N < phaseCutoffW k η
    swap
    · simp only [hN, ↓reduceIte]; exact zero_le
    simp only [hN, ↓reduceIte]
    have hs := phaseCutoff_w_split hτ k η
    have hw0 := (phaseCutoff_w_pos k η).le
    have hc : ENNReal.ofReal (‖phaseCoeff h k η‖ ^ 2) = ‖phaseCoeff h k η‖ₑ ^ 2 := by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rcases le_total (phaseCutoffWk k) (phaseCutoffWv (η - τ t • lat k)) with hab | hab
    · rw [max_eq_right hab] at hs
      have hN' : N / 5 < phaseCutoffWv (η - τ t • lat k) := by linarith
      refine (phaseCutoff_pt_aux hw0 hs (by positivity)).trans ?_
      rw [hc]
      refine mul_le_mul' le_rfl ?_
      simp only [f2, hN', ↓reduceIte]
      exact le_add_self
    · rw [max_eq_left hab] at hs
      have hN' : N / 5 < phaseCutoffWk k := by linarith
      refine (phaseCutoff_pt_aux hw0 hs (by positivity)).trans ?_
      rw [hc]
      refine mul_le_mul' le_rfl ?_
      simp only [f1, hN', ↓reduceIte]
      exact le_self_add
  -- the spatial part
  have hI1 : ∀ k, ∫⁻ η, f1 k η ≤ volume (Metric.closedBall (0 : Vel) R) *
      (if N / 5 < phaseCutoffWk k then phaseCutoffF Cχ A k ^ 2 else 0) := by
    intro k
    simp only [f1]
    split_ifs
    swap
    · simp
    rw [lintegral_const_mul _ (hm2 k), phaseCutoff_plancherel hh k,
      ← lintegral_const_mul _ ((xCoeff_measurable hh.measurable k).measurable.eNorm.pow_const 2)]
    calc ∫⁻ v, ENNReal.ofReal (phaseCutoffWk k ^ 4) * ‖xCoeff h k v‖ₑ ^ 2
        ≤ ∫⁻ v, (Metric.closedBall (0 : Vel) R).indicator (fun _ => phaseCutoffF Cχ A k ^ 2) v := by
          refine lintegral_mono fun v => ?_
          have hE := phaseCutoff_E1 hχ hu hco k v
          have : ENNReal.ofReal (phaseCutoffWk k ^ 4) * ‖xCoeff h k v‖ₑ ^ 2 =
              (ENNReal.ofReal (phaseCutoffWk k ^ 2) * ‖xCoeff h k v‖ₑ) ^ 2 := by
            rw [mul_pow, ← ENNReal.ofReal_pow (by have := phaseCutoff_wk_pos k; positivity)]
            ring_nf
          rw [this]
          by_cases hv : v ∈ Metric.closedBall (0 : Vel) R
          · rw [indicator_of_mem hv] at hE ⊢
            exact pow_le_pow_left' hE 2
          · rw [indicator_of_notMem hv] at hE ⊢
            rw [nonpos_iff_eq_zero.mp hE]; simp
      _ = _ := by
          rw [lintegral_indicator_const measurableSet_closedBall, mul_comm]
  -- the moving-frame part
  have hI2 : ∀ k, ∫⁻ η, f2 k η ≤
      ∫⁻ ζ, (if N / 5 < phaseCutoffWv ζ then phaseCutoffH Cχ Ψ (k, ζ) ^ 2 else 0) := by
    intro k
    rw [← lintegral_add_right_eq_self (f2 k) (τ t • lat k)]
    refine lintegral_mono fun ζ => ?_
    simp only [f2, add_sub_cancel_right]
    split_ifs
    · have hE := phaseCutoff_E2 hχ hΨ ht hu hfr k ζ
      have : ENNReal.ofReal (phaseCutoffWv ζ ^ 4) * ‖phaseCoeff h k (ζ + τ t • lat k)‖ₑ ^ 2 =
          (ENNReal.ofReal (phaseCutoffWv ζ ^ 2) * ‖phaseCoeff h k (ζ + τ t • lat k)‖ₑ) ^ 2 := by
        rw [mul_pow, ← ENNReal.ofReal_pow (by have := phaseCutoff_wv_pos ζ; positivity)]
        ring_nf
      rw [this]
      exact pow_le_pow_left' hE 2
    · exact le_rfl
  have hHm : Measurable (fun p : Lattice × Vel =>
      if N / 5 < phaseCutoffWv p.2 then phaseCutoffH Cχ Ψ p ^ 2 else 0) :=
    Measurable.ite (measurableSet_lt measurable_const (phaseCutoff_measurable_wv.comp measurable_snd))
      ((phaseCutoff_measurable_H Cχ hΨ.measurable).pow_const 2) measurable_const
  calc ∑' k, ∫⁻ η, (if N < phaseCutoffW k η then ENNReal.ofReal (phaseCutoffW k η ^ 4 *
        ‖phaseCoeff h k η‖ ^ 2) else 0)
      ≤ ∑' k, ∫⁻ η, 5 ^ 4 * (f1 k η + f2 k η) :=
        tsum_le_tsum fun k => lintegral_mono fun η => hpt k η
    _ = 5 ^ 4 * ((∑' k, ∫⁻ η, f1 k η) + ∑' k, ∫⁻ η, f2 k η) := by
        rw [← tsum_add, ← ENNReal.tsum_mul_left]
        congr 1; funext k
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left (hf1 k)]
    _ ≤ phaseCutoffT R Cχ A Ψ N := by
        unfold phaseCutoffT
        refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
        · rw [← ENNReal.tsum_mul_left]
          exact tsum_le_tsum hI1
        · rw [phaseCutoff_lintegral_ν hHm]
          exact tsum_le_tsum hI2

end BoltzmannBlowup.Torus
