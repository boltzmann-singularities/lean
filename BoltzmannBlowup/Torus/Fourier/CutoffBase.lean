module

public import BoltzmannBlowup.Torus.Fourier.SobolevContinuity
public import BoltzmannBlowup.Torus.Losses.FourierSeries
public import BoltzmannBlowup.Torus.Fourier.LinesSequence
public import BoltzmannBlowup.Torus.Fourier.LatticeSums

/-!
# Weights, Cauchy–Schwarz and Young's inequality on `ℤ³ × ℝ³` (§4.4, `sec:trace`)

Tools for the local `H⁴` endpoint (`Torus/Fourier/LocalEndpoint.lean`):

* the Sobolev weights `phaseCutoffWk k = 1 + 4π²|k|²`, `phaseCutoffWv ζ = 1 + 4π²|ζ|²` and
  `phaseCutoffW k η = 1 + 4π²(|k|² + |η|²)` with their Peetre inequalities;
* the measure `phaseCutoffν = count × Lebesgue` on `ℤ³ × ℝ³`, so that lattice sums of
  velocity integrals are single integrals;
* Cauchy–Schwarz and Young's inequality `‖K * F‖₂ ≤ ‖K‖₁ ‖F‖₂` in `ℝ≥0∞`;
* the lattice sums `∑ w_k^{-p}`, `∑ w_k⁴ d_k²` and the integral `∑∫ w^{-4}`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-! ### Weights -/

/-- The spatial Sobolev weight `1 + 4π²|k|²`. -/
def phaseCutoffWk (k : Lattice) : ℝ := 1 + 4 * Real.pi ^ 2 * ‖lat k‖ ^ 2

/-- The velocity Sobolev weight `1 + 4π²|ζ|²`. -/
def phaseCutoffWv (ζ : Vel) : ℝ := 1 + 4 * Real.pi ^ 2 * ‖ζ‖ ^ 2

/-- The phase Sobolev weight `1 + 4π²(|k|² + |η|²)` of `phaseSobolevSq`. -/
def phaseCutoffW (k : Lattice) (η : Vel) : ℝ := 1 + 4 * Real.pi ^ 2 * (‖lat k‖ ^ 2 + ‖η‖ ^ 2)

private theorem phaseCutoff_one_le_wk (k : Lattice) : 1 ≤ phaseCutoffWk k := by
  unfold phaseCutoffWk; have : 0 ≤ 4 * Real.pi ^ 2 * ‖lat k‖ ^ 2 := by positivity
  linarith

/-- The velocity weight is at least one. -/
theorem phaseCutoff_one_le_wv (ζ : Vel) : 1 ≤ phaseCutoffWv ζ := by
  unfold phaseCutoffWv; have : 0 ≤ 4 * Real.pi ^ 2 * ‖ζ‖ ^ 2 := by positivity
  linarith

private theorem phaseCutoff_one_le_w (k : Lattice) (η : Vel) : 1 ≤ phaseCutoffW k η := by
  unfold phaseCutoffW; have : 0 ≤ 4 * Real.pi ^ 2 * (‖lat k‖ ^ 2 + ‖η‖ ^ 2) := by positivity
  linarith

/-- The spatial weight is positive. -/
theorem phaseCutoff_wk_pos (k : Lattice) : 0 < phaseCutoffWk k := lt_of_lt_of_le one_pos (phaseCutoff_one_le_wk k)

/-- The velocity weight is positive. -/
theorem phaseCutoff_wv_pos (ζ : Vel) : 0 < phaseCutoffWv ζ := lt_of_lt_of_le one_pos (phaseCutoff_one_le_wv ζ)

/-- The phase weight is positive. -/
theorem phaseCutoff_w_pos (k : Lattice) (η : Vel) : 0 < phaseCutoffW k η :=
  lt_of_lt_of_le one_pos (phaseCutoff_one_le_w k η)

private theorem phaseCutoff_wk_le_w (k : Lattice) (η : Vel) : phaseCutoffWk k ≤ phaseCutoffW k η := by
  unfold phaseCutoffWk phaseCutoffW; have : 0 ≤ 4 * Real.pi ^ 2 * ‖η‖ ^ 2 := by positivity
  nlinarith

/-- The velocity weight is dominated by the phase weight. -/
theorem phaseCutoff_wv_le_w (k : Lattice) (η : Vel) : phaseCutoffWv η ≤ phaseCutoffW k η := by
  unfold phaseCutoffWv phaseCutoffW; have : 0 ≤ 4 * Real.pi ^ 2 * ‖lat k‖ ^ 2 := by positivity
  nlinarith

/-- The embedding `lat : ℤ³ → ℝ³` is additive on differences. -/
theorem phaseCutoff_lat_sub (k m : Lattice) : lat (k - m) = lat k - lat m := by
  ext i; simp [lat]

private theorem phaseCutoff_norm_add_sq_le (a b : Vel) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_le a b
  have h0 := norm_nonneg (a + b)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Peetre's inequality for the spatial weight. -/
theorem phaseCutoff_wk_sub_le (k m : Lattice) : phaseCutoffWk k ≤ 2 * phaseCutoffWk m * phaseCutoffWk (k - m) := by
  have h := phaseCutoff_norm_add_sq_le (lat m) (lat (k - m))
  rw [phaseCutoff_lat_sub, add_sub_cancel] at h
  unfold phaseCutoffWk
  rw [phaseCutoff_lat_sub]
  have hc : 0 ≤ 4 * Real.pi ^ 2 := by positivity
  have := mul_nonneg (mul_nonneg hc (sq_nonneg ‖lat m‖)) (mul_nonneg hc (sq_nonneg ‖lat k - lat m‖))
  nlinarith

/-- Peetre's inequality for the velocity weight. -/
theorem phaseCutoff_wv_sub_le (ζ μ : Vel) : phaseCutoffWv ζ ≤ 2 * phaseCutoffWv μ * phaseCutoffWv (ζ - μ) := by
  have h := phaseCutoff_norm_add_sq_le μ (ζ - μ)
  rw [add_sub_cancel] at h
  unfold phaseCutoffWv
  have hc : 0 ≤ 4 * Real.pi ^ 2 := by positivity
  have := mul_nonneg (mul_nonneg hc (sq_nonneg ‖μ‖)) (mul_nonneg hc (sq_nonneg ‖ζ - μ‖))
  nlinarith

/-- A shift of the velocity frequency by `τ k` with `|τ| ≤ 1` costs a factor three. -/
theorem phaseCutoff_w_shift_le {τ' : ℝ} (hτ : |τ'| ≤ 1) (m : Lattice) (μ : Vel) :
    phaseCutoffW m μ ≤ 3 * phaseCutoffW m (μ + τ' • lat m) := by
  have h := phaseCutoff_norm_add_sq_le (μ + τ' • lat m) (-(τ' • lat m))
  rw [add_neg_cancel_right, norm_neg, norm_smul, Real.norm_eq_abs] at h
  have h1 : (|τ'| * ‖lat m‖) ^ 2 ≤ ‖lat m‖ ^ 2 := by
    rw [mul_pow]
    have : |τ'| ^ 2 ≤ 1 := by
      have := abs_nonneg τ'
      nlinarith
    nlinarith [sq_nonneg ‖lat m‖]
  unfold phaseCutoffW
  have hc : 0 ≤ 4 * Real.pi ^ 2 := by positivity
  nlinarith [mul_nonneg hc (sq_nonneg ‖lat m‖), mul_nonneg hc (sq_nonneg ‖μ + τ' • lat m‖)]

/-- The phase weight is controlled by the spatial weight and the velocity weight in a
frame moving with `τ k`, `|τ| ≤ 1`. -/
theorem phaseCutoff_w_split {τ' : ℝ} (hτ : |τ'| ≤ 1) (k : Lattice) (η : Vel) :
    phaseCutoffW k η ≤ 5 * max (phaseCutoffWk k) (phaseCutoffWv (η - τ' • lat k)) := by
  have h := phaseCutoff_norm_add_sq_le (η - τ' • lat k) (τ' • lat k)
  rw [sub_add_cancel, norm_smul, Real.norm_eq_abs] at h
  have h1 : (|τ'| * ‖lat k‖) ^ 2 ≤ ‖lat k‖ ^ 2 := by
    rw [mul_pow]
    have : |τ'| ^ 2 ≤ 1 := by
      have := abs_nonneg τ'
      nlinarith
    nlinarith [sq_nonneg ‖lat k‖]
  have hm1 := le_max_left (phaseCutoffWk k) (phaseCutoffWv (η - τ' • lat k))
  have hm2 := le_max_right (phaseCutoffWk k) (phaseCutoffWv (η - τ' • lat k))
  unfold phaseCutoffW phaseCutoffWk phaseCutoffWv
  unfold phaseCutoffWk phaseCutoffWv at hm1 hm2
  have hc : 0 ≤ 4 * Real.pi ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left h hc
  have h3 := mul_le_mul_of_nonneg_left h1 hc
  nlinarith [mul_nonneg hc (sq_nonneg ‖lat k‖), mul_nonneg hc (sq_nonneg ‖η - τ' • lat k‖)]

private theorem phaseCutoff_wk_le_bracket (k : Lattice) : phaseCutoffWk k ≤ 4 * Real.pi ^ 2 * nk k ^ 2 := by
  unfold phaseCutoffWk nk
  rw [bracket_sq]
  have : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  nlinarith [sq_nonneg ‖lat k‖]

/-- The velocity weight in terms of the frequency `2πζ`: `w(ζ) = 1 + |2πζ|²`. -/
theorem phaseCutoff_wv_eq (ζ : Vel) : phaseCutoffWv ζ = 1 + ‖(2 * Real.pi) • ζ‖ ^ 2 := by
  unfold phaseCutoffWv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  ring

/-! ### The measure `count × Lebesgue` on `ℤ³ × ℝ³` -/

/-- Counting measure on the lattice times Lebesgue measure on velocities. -/
abbrev phaseCutoffν : Measure (Lattice × Vel) := Measure.count.prod volume

/-- A function on `ℤ³ × ℝ³` with measurable velocity slices is measurable. -/
theorem phaseCutoff_measurable_of_slices {γ : Type*} [MeasurableSpace γ] {f : Lattice × Vel → γ}
    (h : ∀ k, Measurable fun η => f (k, η)) : Measurable f := by
  have : Measurable (fun p : Vel × Lattice => f (p.2, p.1)) :=
    measurable_from_prod_countable_left fun k => h k
  exact this.comp measurable_swap

/-- Integrals for `phaseCutoffν` are lattice sums of velocity integrals. -/
theorem phaseCutoff_lintegral_ν {f : Lattice × Vel → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂phaseCutoffν = ∑' k, ∫⁻ η, f (k, η) := by
  rw [lintegral_prod _ hf.aemeasurable, lintegral_count]

/-! ### Cauchy–Schwarz and Young -/

/-- Cauchy–Schwarz in the form `(∫ a b)² ≤ (∫ a)(∫ a b²)`. -/
private theorem phaseCutoff_cs {α : Type*} [MeasurableSpace α] (μ : Measure α) {a b : α → ℝ≥0∞}
    (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) :
    (∫⁻ x, a x * b x ∂μ) ^ 2 ≤ (∫⁻ x, a x ∂μ) * ∫⁻ x, a x * b x ^ 2 ∂μ := by
  set f : α → ℝ≥0∞ := fun x => a x ^ (1 / 2 : ℝ)
  set g : α → ℝ≥0∞ := fun x => a x ^ (1 / 2 : ℝ) * b x
  have hf : AEMeasurable f μ := ha.pow_const _
  have hg : AEMeasurable g μ := (ha.pow_const _).mul hb
  have hsq : ∀ x, a x ^ (1 / 2 : ℝ) * a x ^ (1 / 2 : ℝ) = a x := by
    intro x
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have hfg : ∀ x, (f * g) x = a x * b x := by
    intro x; simp only [Pi.mul_apply, f, g]; rw [← mul_assoc, hsq]
  have hf2 : ∀ x, f x ^ (2 : ℝ) = a x := by
    intro x; simp only [f]
    rw [← ENNReal.rpow_mul]; norm_num
  have hg2 : ∀ x, g x ^ (2 : ℝ) = a x * b x ^ 2 := by
    intro x; simp only [g]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  simp only [hfg, hf2, hg2] at h
  calc (∫⁻ x, a x * b x ∂μ) ^ 2
      ≤ ((∫⁻ x, a x ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, a x * b x ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left' h 2
    _ = _ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

/-- Young's inequality `‖K * F‖₂ ≤ ‖K‖₁ ‖F‖₂` (squared) in `ℝ≥0∞`. -/
theorem phaseCutoff_young {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]
    [MeasurableSub₂ G] {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]
    {K F : G → ℝ≥0∞} (hK : Measurable K) (hF : Measurable F) :
    ∫⁻ p, (∫⁻ q, K q * F (p - q) ∂μ) ^ 2 ∂μ ≤ (∫⁻ q, K q ∂μ) ^ 2 * ∫⁻ p, F p ^ 2 ∂μ := by
  have hpt : ∀ p, (∫⁻ q, K q * F (p - q) ∂μ) ^ 2 ≤
      (∫⁻ q, K q ∂μ) * ∫⁻ q, K q * F (p - q) ^ 2 ∂μ := fun p =>
    phaseCutoff_cs μ hK.aemeasurable (hF.comp (measurable_const.sub measurable_id)).aemeasurable
  have hm : Measurable (fun z : G × G => K z.2 * F (z.1 - z.2) ^ 2) :=
    (hK.comp measurable_snd).mul ((hF.comp (measurable_fst.sub measurable_snd)).pow_const 2)
  calc ∫⁻ p, (∫⁻ q, K q * F (p - q) ∂μ) ^ 2 ∂μ
      ≤ ∫⁻ p, (∫⁻ q, K q ∂μ) * ∫⁻ q, K q * F (p - q) ^ 2 ∂μ ∂μ := lintegral_mono hpt
    _ = (∫⁻ q, K q ∂μ) * ∫⁻ p, ∫⁻ q, K q * F (p - q) ^ 2 ∂μ ∂μ := by
        rw [lintegral_const_mul]
        exact hm.lintegral_prod_right'
    _ = (∫⁻ q, K q ∂μ) * ∫⁻ q, ∫⁻ p, K q * F (p - q) ^ 2 ∂μ ∂μ := by
        rw [lintegral_lintegral_swap hm.aemeasurable]
    _ = (∫⁻ q, K q ∂μ) * ∫⁻ q, K q * ∫⁻ p, F p ^ 2 ∂μ ∂μ := by
        congr 1
        refine lintegral_congr fun q => ?_
        rw [lintegral_const_mul (K q) (f := fun p => F (p - q) ^ 2)
          ((hF.comp (measurable_id.sub_const q)).pow_const 2)]
        congr 1
        exact lintegral_sub_right_eq_self (fun p => F p ^ 2) q
    _ = _ := by
        rw [lintegral_mul_const _ hK, ← mul_assoc, sq]

/-! ### Lattice sums and integrals -/

/-- The lattice sum `∑_k w_k^{-p}` converges for `p ≥ 2`. -/
theorem phaseCutoff_wk_inv_summable {p : ℕ} (hp : 2 ≤ p) :
    Summable (fun k : Lattice => (phaseCutoffWk k ^ p)⁻¹) := by
  have hs := loss_summable (p := (p : ℝ)) (by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith)
  refine hs.of_nonneg_of_le (fun k => by have := phaseCutoff_wk_pos k; positivity) fun k => ?_
  have h1 : 1 + ‖lat k‖ ^ 2 ≤ phaseCutoffWk k := by
    unfold phaseCutoffWk
    have : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith [sq_nonneg ‖lat k‖]
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 p)

/-- `∑_k w_k⁴ d_k² < ∞` (the logarithmic exponent `-67/40`). -/
theorem phaseCutoff_wk_dk_summable : Summable (fun k : Lattice => phaseCutoffWk k ^ 4 * dk k ^ 2) := by
  refine ((fourierSigned_summable_critical (b := 67 / 40) (by norm_num)).mul_left
    ((4 * Real.pi ^ 2) ^ 4)).of_nonneg_of_le
    (fun k => by have := phaseCutoff_wk_pos k; positivity) fun k => ?_
  have hn := nk_pos k
  have hL := Lk_pos k
  have h1 : phaseCutoffWk k ^ 4 ≤ (4 * Real.pi ^ 2 * nk k ^ 2) ^ 4 :=
    pow_le_pow_left₀ (phaseCutoff_wk_pos k).le (phaseCutoff_wk_le_bracket k) 4
  have h2 : nk k ^ 8 * dk k ^ 2 = (nk k ^ 3 * Lk k ^ (67 / 40 : ℝ))⁻¹ := by
    rw [freqLines_dk_eq]
    refine Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
      (Set.mem_Ioi.mpr (by positivity)) ?_
    simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_pow, Real.log_inv]
    push_cast
    ring
  calc phaseCutoffWk k ^ 4 * dk k ^ 2 ≤ (4 * Real.pi ^ 2 * nk k ^ 2) ^ 4 * dk k ^ 2 := by
        gcongr
    _ = (4 * Real.pi ^ 2) ^ 4 * (nk k ^ 8 * dk k ^ 2) := by ring
    _ = _ := by rw [h2]

/-- The integral `∫ w(ζ)^{-2} dζ` over `ℝ³` is finite. -/
theorem phaseCutoff_wv_inv_sq_lintegral : ∫⁻ ζ : Vel, ENNReal.ofReal ((phaseCutoffWv ζ ^ 2)⁻¹) < ⊤ := by
  have hI : Integrable (fun ζ : Vel => (1 + ‖ζ‖ ^ 2) ^ (-(4 : ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by simp; norm_num)
  have hle : ∀ ζ : Vel, ENNReal.ofReal ((phaseCutoffWv ζ ^ 2)⁻¹) ≤
      ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (-(4 : ℝ) / 2)) := by
    intro ζ
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show (-(4 : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)
    unfold phaseCutoffWv
    have : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith [sq_nonneg ‖ζ‖]
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun ζ => by positivity)]
  exact ENNReal.ofReal_lt_top

/-- The velocity weight is measurable. -/
theorem phaseCutoff_measurable_wv : Measurable phaseCutoffWv := by
  unfold phaseCutoffWv; fun_prop

/-- `∑_k ∫ w(k,η)^{-4} dη < ∞`. -/
theorem phaseCutoff_w_inv_lintegral :
    ∫⁻ p, ENNReal.ofReal ((phaseCutoffW p.1 p.2 ^ 4)⁻¹) ∂phaseCutoffν < ⊤ := by
  have hm : Measurable (fun p : Lattice × Vel => ENNReal.ofReal ((phaseCutoffW p.1 p.2 ^ 4)⁻¹)) := by
    refine phaseCutoff_measurable_of_slices fun k => ?_
    unfold phaseCutoffW; fun_prop
  rw [phaseCutoff_lintegral_ν hm]
  have hle : ∀ k η, ENNReal.ofReal ((phaseCutoffW k η ^ 4)⁻¹) ≤
      ENNReal.ofReal ((phaseCutoffWk k ^ 2)⁻¹) * ENNReal.ofReal ((phaseCutoffWv η ^ 2)⁻¹) := by
    intro k η
    rw [← ENNReal.ofReal_mul (by have := phaseCutoff_wk_pos k; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_inv]
    refine inv_anti₀ (by have := phaseCutoff_wk_pos k; have := phaseCutoff_wv_pos η; positivity) ?_
    have h1 := phaseCutoff_wk_le_w k η
    have h2 := phaseCutoff_wv_le_w k η
    have h3 := phaseCutoff_wk_pos k
    have h4 := phaseCutoff_wv_pos η
    calc phaseCutoffWk k ^ 2 * phaseCutoffWv η ^ 2 ≤ phaseCutoffW k η ^ 2 * phaseCutoffW k η ^ 2 := by gcongr
      _ = _ := by ring
  calc ∑' k, ∫⁻ η, ENNReal.ofReal ((phaseCutoffW (k, η).1 (k, η).2 ^ 4)⁻¹)
      ≤ ∑' k, ENNReal.ofReal ((phaseCutoffWk k ^ 2)⁻¹) *
          ∫⁻ η, ENNReal.ofReal ((phaseCutoffWv η ^ 2)⁻¹) := by
        refine tsum_le_tsum fun k => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono fun η => hle k η
    _ = (∑' k, ENNReal.ofReal ((phaseCutoffWk k ^ 2)⁻¹)) *
          ∫⁻ η, ENNReal.ofReal ((phaseCutoffWv η ^ 2)⁻¹) := ENNReal.tsum_mul_right
    _ < ⊤ := by
        refine ENNReal.mul_lt_top ?_ phaseCutoff_wv_inv_sq_lintegral
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by have := phaseCutoff_wk_pos k; positivity)
          (phaseCutoff_wk_inv_summable le_rfl)]
        exact ENNReal.ofReal_lt_top

/-! ### The Fourier facts about a cutoff -/

/-- The Fourier facts about a smooth phase cutoff `χ` used for the local `H⁴` endpoint:
continuity, support in `|v| ≤ R`, the bound `|χ| ≤ C`, rapid decay of the spatial and
phase coefficients, and Fourier inversion in position and in velocity. -/
structure PhaseCutoffChi (χ : Vel → Vel → ℝ) (R C : ℝ) : Prop where
  /-- Joint continuity. -/
  cont : Continuous (fun p : Vel × Vel => χ p.1 p.2)
  /-- Support in `|v| ≤ R`. -/
  zero : ∀ x v, R < ‖v‖ → χ x v = 0
  /-- Boundedness. -/
  bound : ∀ x v, |χ x v| ≤ C
  /-- Decay of the spatial coefficients. -/
  xdecay : ∀ m v, ‖xCoeff χ m v‖ ≤ C * (phaseCutoffWk m ^ 6)⁻¹
  /-- Decay of the phase coefficients. -/
  pdecay : ∀ m μ, ‖phaseCoeff χ m μ‖ ≤ C * (phaseCutoffW m μ ^ 6)⁻¹
  /-- Fourier inversion in position. -/
  xinv : ∀ x v, HasSum (fun m => xCoeff χ m v * lossChar m x) ((χ x v : ℝ) : ℂ)
  /-- Fourier inversion in velocity. -/
  vinv : ∀ m v, xCoeff χ m v =
    ∫ μ, Complex.exp (((2 * Real.pi * ⟪μ, v⟫ : ℝ) : ℂ) * Complex.I) * phaseCoeff χ m μ

end BoltzmannBlowup.Torus
