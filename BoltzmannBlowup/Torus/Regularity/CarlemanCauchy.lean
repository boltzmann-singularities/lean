module

public import BoltzmannBlowup.Torus.Regularity.CarlemanPiece
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The Cauchy estimate for the truncated gain derivatives (§3.2, eq:dergain)

Dyadic assembly: for large `n` the difference `T_m - T_n` near the ball of radius `r`
is the sum over dyadic pieces `f_k`, each `C⁸` with derivatives bounded by
`C M² (2^k)^{-1/6}`, vanishing for `2^{k+3} ≤ n+1`; for small `n` the individual
truncations are bounded directly.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-- The statement of `carleman_fk_smooth` (proved in `Regularity.CarlemanPiece`): one dyadic piece
of the gain difference is `C⁸`, differentiable under the integral sign. -/
def carlemanFkSmooth : Prop :=
  ∀ (S : ℝ) (_ : S < 1) (r₁ lam0 : ℝ) (_ : 0 ≤ r₁)
    (_ : 8 * (r₁ * ((1 - S)⁻¹ + 1)) + 4 ≤ lam0) (η : Vel × Vel → ℝ)
    (_ : ContDiff ℝ 8 η) (Cη : ℝ) (_ : 0 ≤ Cη) (_ : ∀ z, carlemanJet η z Cη 1)
    (_ : ∀ z, r₁ < ‖z‖ → η z = 0) (g : Gas) (t M : ℝ) (_ : t ∈ Icc 0 S)
    (_ : jetNorm g t ≤ ENNReal.ofReal M) (_ : 0 ≤ M)
    (_ : ContDiff ℝ 8 (fun z : Vel × Vel => g t z.1 z.2)) (n m : ℕ) (_ : n ≤ m) (k : ℕ),
    ContDiff ℝ 8 (fun z => ∫ ω, (carlemanPiece k).indicator
        (fun ω => carlemanPhi g t n m η lam0 z ω) ω) ∧
      ∀ j ≤ 8, ∀ z, iteratedFDeriv ℝ j (fun z => ∫ ω, (carlemanPiece k).indicator
          (fun ω => carlemanPhi g t n m η lam0 z ω) ω) z =
        ∫ ω, (carlemanPiece k).indicator
          (fun ω => iteratedFDeriv ℝ j (fun z => carlemanPhi g t n m η lam0 z ω) z) ω

/-- `carlemanFkSmooth` holds, by `carleman_fk_smooth`. -/
private theorem carlemanFkSmooth_holds : carlemanFkSmooth :=
  fun _ hS _ _ hr₁ hlam0 _ hη _ hCη hηj hη0 _ _ _ ht hM hM0 hc _ _ hnm k =>
    carleman_fk_smooth hS hr₁ hlam0 hη hCη hηj hη0 ht hM hM0 hc hnm k

/-- The dyadic coefficient `(2^k)^{-1/6}`, cut off when `2^{k+3} ≤ n+1`. -/
def carlemanCoef (n k : ℕ) : ℝ :=
  if (2 : ℝ) ^ (k + 3) ≤ (n : ℝ) + 1 then 0 else ((2 : ℝ) ^ k) ^ (-(1 / 6 : ℝ))

/-- The dyadic coefficients are nonnegative. -/
private theorem carlemanCoef_nonneg (n k : ℕ) : 0 ≤ carlemanCoef n k := by
  unfold carlemanCoef; split_ifs <;> positivity

/-- The ratio `2^{-1/12}` of the geometric majorant. -/
def carlemanQ : ℝ := (2 : ℝ) ^ (-(1 / 12 : ℝ))

/-- The geometric ratio is nonnegative. -/
private theorem carlemanQ_nonneg : 0 ≤ carlemanQ := by unfold carlemanQ; positivity

/-- The geometric ratio is less than one. -/
private theorem carlemanQ_lt_one : carlemanQ < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

/-- `(2^k)^s = (2^s)^k`. -/
private theorem carleman_two_pow_rpow (k : ℕ) (s : ℝ) : ((2 : ℝ) ^ k) ^ s = ((2 : ℝ) ^ s) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
    Real.rpow_mul_natCast (by norm_num)]

/-- Geometric majorant of the dyadic coefficients. -/
private theorem carlemanCoef_le (n k : ℕ) :
    carlemanCoef n k ≤ ((((n : ℝ) + 1) / 8) ^ (-(1 / 12 : ℝ))) * carlemanQ ^ k := by
  unfold carlemanCoef
  split_ifs with h
  · unfold carlemanQ; positivity
  · push Not at h
    have hx : 0 < ((n : ℝ) + 1) / 8 := by positivity
    have hxk : ((n : ℝ) + 1) / 8 ≤ (2 : ℝ) ^ k := by
      rw [pow_add] at h; norm_num at h; linarith
    have e : ((2 : ℝ) ^ k) ^ (-(1 / 6 : ℝ)) =
        ((2 : ℝ) ^ k) ^ (-(1 / 12 : ℝ)) * ((2 : ℝ) ^ k) ^ (-(1 / 12 : ℝ)) := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    rw [e, carleman_two_pow_rpow k (-(1 / 12 : ℝ))]
    unfold carlemanQ
    gcongr
    · rw [← carleman_two_pow_rpow]
      exact Real.rpow_le_rpow_of_nonpos hx hxk (by norm_num)

/-- The dyadic coefficients are summable. -/
private theorem carlemanCoef_summable (n : ℕ) : Summable (carlemanCoef n) :=
  Summable.of_nonneg_of_le (carlemanCoef_nonneg n) (carlemanCoef_le n)
    ((summable_geometric_of_lt_one carlemanQ_nonneg carlemanQ_lt_one).mul_left _)

/-- The sum of the dyadic coefficients is `O(((n+1)/8)^{-1/12})`. -/
private theorem carlemanCoef_tsum_le (n : ℕ) :
    ∑' k, carlemanCoef n k ≤ (1 - carlemanQ)⁻¹ * (((n : ℝ) + 1) / 8) ^ (-(1 / 12 : ℝ)) := by
  calc ∑' k, carlemanCoef n k
      ≤ ∑' k, ((((n : ℝ) + 1) / 8) ^ (-(1 / 12 : ℝ))) * carlemanQ ^ k :=
        Summable.tsum_le_tsum (carlemanCoef_le n) (carlemanCoef_summable n)
          ((summable_geometric_of_lt_one carlemanQ_nonneg carlemanQ_lt_one).mul_left _)
    _ = _ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one carlemanQ_nonneg carlemanQ_lt_one, mul_comm]

/-- Derivatives of one dyadic piece are bounded by `B M² carlemanCoef n k`. -/
private theorem carleman_fk_deriv_bound (hFk : carlemanFkSmooth) {S : ℝ} (hS : S < 1) {r₁ lam0 : ℝ} (hr₁ : 0 ≤ r₁)
    (hlam0 : 8 * (r₁ * ((1 - S)⁻¹ + 1)) + 4 ≤ lam0) {η : Vel × Vel → ℝ}
    (hη : ContDiff ℝ 8 η) {Cη : ℝ} (hCη : 0 ≤ Cη) (hηj : ∀ z, carlemanJet η z Cη 1)
    (hη0 : ∀ z, r₁ < ‖z‖ → η z = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : Gas) (t M : ℝ) (n m : ℕ), n ≤ m → t ∈ Icc 0 S →
      jetNorm g t ≤ ENNReal.ofReal M → 0 ≤ M →
      ContDiff ℝ 8 (fun z : Vel × Vel => g t z.1 z.2) → ∀ (k j : ℕ), j ≤ 8 → ∀ z,
      ‖iteratedFDeriv ℝ j (fun z => ∫ ω, (carlemanPiece k).indicator
          (fun ω => carlemanPhi g t n m η lam0 z ω) ω) z‖ ≤ B * M ^ 2 * carlemanCoef n k := by
  obtain ⟨A, hA, hAb⟩ := carleman_phi_bound hS hr₁ (show 8 * (r₁ * ((1 - S)⁻¹ + 1)) + 1 ≤ lam0 by linarith) hη hCη hηj hη0
  obtain ⟨Cp, hCp, hCpb⟩ := carleman_piece_bound hS hr₁ hlam0
  refine ⟨A * Cp, by positivity, ?_⟩
  intro g t M n m hnm ht hM hM0 hc k j hj z
  rw [(hFk S hS r₁ lam0 hr₁ hlam0 η hη Cη hCη hηj hη0 g t M ht hM hM0 hc n m hnm k).2 j hj z]
  unfold carlemanCoef
  split_ifs with hk
  · rw [mul_zero]
    have hz : (fun ω => (carlemanPiece k).indicator (fun ω =>
        iteratedFDeriv ℝ j (fun z => carlemanPhi g t n m η lam0 z ω) z) ω) = fun _ => 0 := by
      funext ω
      by_cases hω : ω ∈ carlemanPiece k
      · rw [Set.indicator_of_mem hω]
        have h1 := hAb g t M n m hnm ht hM hM0 hc ω z j hj
        rw [carlemanBnd_piece_zero hS ht hr₁ hlam0 z ω hω hk, mul_zero] at h1
        exact norm_le_zero_iff.mp h1
      · exact Set.indicator_of_notMem hω _
    rw [hz, integral_zero, norm_zero]
  · refine (norm_integral_le_lintegral_norm _).trans ?_
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    calc ∫⁻ ω, ENNReal.ofReal ‖(carlemanPiece k).indicator (fun ω =>
            iteratedFDeriv ℝ j (fun z => carlemanPhi g t n m η lam0 z ω) z) ω‖
        = ∫⁻ ω in carlemanPiece k, ENNReal.ofReal
            ‖iteratedFDeriv ℝ j (fun z => carlemanPhi g t n m η lam0 z ω) z‖ := by
          rw [← lintegral_indicator (carlemanPiece_measurable k)]
          congr 1; funext ω
          by_cases hω : ω ∈ carlemanPiece k <;> simp [hω]
      _ ≤ ∫⁻ ω in carlemanPiece k, ENNReal.ofReal (A * M ^ 2) *
            ENNReal.ofReal (carlemanBnd t n r₁ lam0 z ω) := by
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hAb g t M n m hnm ht hM hM0 hc ω z j hj)
      _ = ENNReal.ofReal (A * M ^ 2) *
            ∫⁻ ω in carlemanPiece k, ENNReal.ofReal (carlemanBnd t n r₁ lam0 z ω) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (A * M ^ 2) *
            ENNReal.ofReal (Cp * ((2 : ℝ) ^ k) ^ (-(1 / 6 : ℝ))) := by
          gcongr; exact hCpb t ht n z k
      _ = ENNReal.ofReal (A * Cp * M ^ 2 * ((2 : ℝ) ^ k) ^ (-(1 / 6 : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf

/-- The dyadic pieces are pairwise disjoint. -/
private theorem carlemanPiece_disjoint : Pairwise (Function.onFun Disjoint carlemanPiece) := by
  have key : ∀ k l : ℕ, k < l → ∀ ω, ω ∈ carlemanPiece k → ω ∉ carlemanPiece l := by
    intro k l hkl ω h1 h2
    have : (2 : ℝ) ^ (k + 1) ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hkl
    exact absurd (h2.1.trans_lt h1.2) (not_lt.mpr this)
  intro k l hkl
  rw [Function.onFun, Set.disjoint_left]
  intro ω h1 h2
  rcases lt_or_gt_of_ne hkl with h | h
  · exact key k l h ω h1 h2
  · exact key l k h ω h2 h1

/-- The dyadic pieces cover `{|ũ| ≥ 1}`. -/
private theorem carlemanPiece_iUnion : (⋃ k, carlemanPiece k) = {ω : Vel × carlemanE0 | 1 ≤ ‖ω.1‖} := by
  ext ω
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk⟩
    exact (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hk.1
  · intro h
    obtain ⟨k, hk⟩ := exists_nat_pow_near h (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk⟩

/-- For large `n` the truncation difference is the sum of the dyadic pieces. -/
private theorem carleman_trunc_tsum {S : ℝ} (hS : S < 1) {r₁ lam0 : ℝ}
    (hlam0 : 8 * (r₁ * ((1 - S)⁻¹ + 1)) + 4 ≤ lam0) {g : Gas} {t : ℝ} (ht : t ∈ Icc 0 S)
    {z : Vel × Vel} (hf : Continuous (fun u => g t z.1 u))
    {n m : ℕ} (hnm : n ≤ m) (hN : 2 * (lam0 + r₁ * ((1 - S)⁻¹ + 1)) < (n : ℝ) + 1)
    {η : Vel × Vel → ℝ} (hz : ‖z‖ ≤ r₁) (hηz : η z = 1) :
    carlemanTrunc g m t z - carlemanTrunc g n t z =
      ∑' k, ∫ ω, (carlemanPiece k).indicator (fun ω => carlemanPhi g t n m η lam0 z ω) ω := by
  rw [carleman_trunc_rep hS hlam0 ht hf hnm hN hz hηz]
  have hint := carlemanPhi_integrable hS hlam0 ht hf hnm hN hz hηz
  have hr₁ : 0 ≤ r₁ := (norm_nonneg z).trans hz
  have hS1 : 0 < (1 - S)⁻¹ := inv_pos.mpr (by linarith)
  have hl4 : 4 ≤ lam0 := by nlinarith
  have hzero : ∀ ω, ω ∉ ⋃ k, carlemanPiece k → carlemanPhi g t n m η lam0 z ω = 0 := by
    intro ω hω
    rw [carlemanPiece_iUnion] at hω
    simp only [mem_ofPred_eq, not_le] at hω
    unfold carlemanPhi
    rw [ite_eq_right]
    intro hc
    have := hc.1
    linarith
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← (hasSum_integral_iUnion carlemanPiece_measurable carlemanPiece_disjoint hint.integrableOn).tsum_eq]
  congr 1
  funext k
  rw [integral_indicator (carlemanPiece_measurable k)]

/-- A uniformly summable bound on the derivatives of a series bounds the derivatives of
its sum. -/
private theorem carleman_tsum_deriv_bound {f : ℕ → Vel × Vel → ℝ} (hf : ∀ k, ContDiff ℝ 8 (f k))
    {a : ℕ → ℝ} (ha : Summable a)
    (hb : ∀ k j z, j ≤ 8 → ‖iteratedFDeriv ℝ j (f k) z‖ ≤ a k) {j : ℕ} (hj : j ≤ 8)
    (z : Vel × Vel) : ‖iteratedFDeriv ℝ j (fun y => ∑' k, f k y) z‖ ≤ ∑' k, a k := by
  rw [iteratedFDeriv_tsum_apply (N := 8) hf (v := fun _ => a) (fun _ _ => ha)
    (fun i k x hi => hb k i x (by exact_mod_cast hi)) (by exact_mod_cast hj) z]
  have hs : Summable (fun k => ‖iteratedFDeriv ℝ j (f k) z‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hb k j z hj) ha
  exact (norm_tsum_le_tsum_norm hs).trans (Summable.tsum_le_tsum (fun k => hb k j z hj) hs ha)

/-- The Cauchy estimate for large `n`. -/
private theorem carleman_large {S : ℝ} (hS : S < 1) (r : ℝ) : ∃ B : ℝ, ∃ N0 : ℕ, 0 ≤ B ∧
    ∀ (g : Gas) (t M : ℝ) (n m : ℕ), ContDiff ℝ 8 (fun z : Vel × Vel => g t z.1 z.2) →
      t ∈ Icc 0 S → jetNorm g t ≤ ENNReal.ofReal M → 0 ≤ M → N0 ≤ n → n ≤ m →
      ∀ z : Vel × Vel, ‖z‖ ≤ r → ∀ j ≤ 8,
        ‖iteratedFDeriv ℝ j (carlemanTrunc g m t) z - iteratedFDeriv ℝ j (carlemanTrunc g n t) z‖ ≤
          B * M ^ 2 * (((n : ℝ) + 1) / 8) ^ (-(1 / 12 : ℝ)) := by
  set r' := max r 0 with hr'
  have hr'0 : 0 ≤ r' := le_max_right _ _
  set R := r' + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  set r₁ := 2 * R with hr₁
  have hr₁0 : 0 ≤ r₁ := by positivity
  set ρ₀ := r₁ * ((1 - S)⁻¹ + 1) with hρ₀
  have hS1 : 0 < (1 - S)⁻¹ := inv_pos.mpr (by linarith)
  set lam0 := 8 * ρ₀ + 4 with hlam0
  obtain ⟨Cη, hCη, hηj⟩ := carlemanEta_jet hR0
  have hη0 : ∀ z, r₁ < ‖z‖ → carlemanEta R z = 0 := fun z hz => carlemanEta_zero hR0 hz
  obtain ⟨B0, hB0, hB⟩ := carleman_fk_deriv_bound carlemanFkSmooth_holds hS hr₁0 le_rfl
    (carlemanEta_contDiff R) hCη hηj hη0
  refine ⟨B0 * (1 - carlemanQ)⁻¹, ⌈2 * (lam0 + ρ₀)⌉₊, ?_, ?_⟩
  · have := carlemanQ_lt_one
    have : 0 < 1 - carlemanQ := by linarith
    positivity
  intro g t M n m hc ht hM hM0 hn hnm z hz j hj
  have hN : 2 * (lam0 + ρ₀) < (n : ℝ) + 1 := by
    have h1 := Nat.le_ceil (2 * (lam0 + ρ₀))
    have h2 : ((⌈2 * (lam0 + ρ₀)⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set fk : ℕ → Vel × Vel → ℝ := fun k z => ∫ ω, (carlemanPiece k).indicator
    (fun ω => carlemanPhi g t n m (carlemanEta R) lam0 z ω) ω with hfk_def
  have hfk : ∀ k, ContDiff ℝ 8 (fk k) := fun k =>
    (carleman_fk_smooth hS hr₁0 le_rfl (carlemanEta_contDiff R) hCη hηj hη0 ht hM hM0 hc hnm k).1
  have hbk : ∀ k j z, j ≤ 8 → ‖iteratedFDeriv ℝ j (fk k) z‖ ≤ B0 * M ^ 2 * carlemanCoef n k :=
    fun k j z hj => hB g t M n m hnm ht hM hM0 hc k j hj z
  have hsum : Summable (fun k => B0 * M ^ 2 * carlemanCoef n k) :=
    (carlemanCoef_summable n).mul_left _
  have hzr : ‖z‖ < r' + 1 / 2 := by
    have : r ≤ r' := le_max_left _ _
    linarith
  have hev : (fun y => carlemanTrunc g m t y - carlemanTrunc g n t y) =ᶠ[𝓝 z]
      fun y => ∑' k, fk k y := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hzr] with y hy
    have hy' : ‖y‖ < r' + 1 / 2 := hy
    have hy1 : ‖y‖ ≤ r₁ := by linarith
    have hy2 : carlemanEta R y = 1 := by
      refine carlemanEta_one ?_
      have := carleman_q_le y
      have : ‖y‖ ^ 2 ≤ (r' + 1 / 2) ^ 2 := by
        have := norm_nonneg y
        nlinarith
      nlinarith
    have hf : Continuous (fun u => g t y.1 u) :=
      hc.continuous.comp (continuous_const.prodMk continuous_id)
    exact carleman_trunc_tsum hS le_rfl ht hf hnm hN hy1 hy2
  have hTm := carlemanTrunc_contDiff hS ht hM hM0 hc m
  have hTn := carlemanTrunc_contDiff hS ht hM hM0 hc n
  have hj' : ((j : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hj
  rw [← iteratedFDeriv_sub_apply (hTm.of_le hj').contDiffAt (hTn.of_le hj').contDiffAt]
  have e : iteratedFDeriv ℝ j (carlemanTrunc g m t - carlemanTrunc g n t) z =
      iteratedFDeriv ℝ j (fun y => ∑' k, fk k y) z := (hev.iteratedFDeriv ℝ j).eq_of_nhds
  rw [e]
  refine (carleman_tsum_deriv_bound hfk hsum hbk hj z).trans ?_
  rw [tsum_mul_left]
  calc B0 * M ^ 2 * ∑' k, carlemanCoef n k
      ≤ B0 * M ^ 2 * ((1 - carlemanQ)⁻¹ * (((n : ℝ) + 1) / 8) ^ (-(1 / 12 : ℝ))) := by
        gcongr; exact carlemanCoef_tsum_le n
    _ = _ := by ring

/-- The analytic core of (3.2) for `carlemanTrunc`: the phase derivatives of order `≤ 8`
of the truncations are uniformly Cauchy on `[0,S] × B_r`. -/
theorem carleman_core : ∀ S < 1, ∀ r : ℝ, ∃ C : ℝ, ∃ ℓ : ℕ → ℝ, 0 ≤ C ∧
    Tendsto ℓ atTop (𝓝 0) ∧ ∀ g : Gas,
      (∀ t ∈ Icc 0 S, ContDiff ℝ 8 (fun z : Vel × Vel => g t z.1 z.2)) → ∀ M : ℝ, 0 ≤ M →
      (∀ t ∈ Icc 0 S, jetNorm g t ≤ ENNReal.ofReal M) → ∀ n m : ℕ, n ≤ m →
      ∀ t ∈ Icc 0 S, ∀ z : Vel × Vel, ‖z‖ ≤ r → ∀ j ≤ 8,
        ‖iteratedFDeriv ℝ j (carlemanTrunc g m t) z - iteratedFDeriv ℝ j (carlemanTrunc g n t) z‖ ≤
          C * M ^ 2 * ℓ n := by
  intro S hS r
  obtain ⟨B, N0, hB, hlarge⟩ := carleman_large hS r
  set R := max r 0 + 1 with hR
  choose Ck hCk hprops using fun k => carlemanTrunc_props hS R k
  set Cs := ∑ k ∈ Finset.range (N0 + 1), Ck k with hCs
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun k _ => hCk k
  set ℓL : ℕ → ℝ := fun n => (((n : ℝ) + 1) / 8) ^ (-(1 / 12 : ℝ)) with hℓL
  have hℓL0 : ∀ n, 0 ≤ ℓL n := fun n => by simp only [hℓL]; positivity
  refine ⟨B * (1 + ℓL N0) + 2 * Cs, fun n => if n < N0 then 1 else ℓL n, ?_, ?_, ?_⟩
  · have := hℓL0 N0
    positivity
  · have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / 8) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num)
    have h2 : Tendsto ℓL atTop (𝓝 0) := (tendsto_rpow_neg_atTop (by norm_num)).comp h1
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop N0] with n hn
    simp [not_lt.mpr hn]
  intro g hc M hM0 hMt n m hnm t ht z hz j hj
  have hzR : z ∈ Metric.ball (0 : Vel × Vel) R := by
    rw [mem_ball_zero_iff]
    have : r ≤ max r 0 := le_max_left _ _
    linarith
  have hsmall : ∀ k ≤ N0, ‖iteratedFDeriv ℝ j (carlemanTrunc g k t) z‖ ≤ Cs * M ^ 2 := by
    intro k hk
    refine ((hprops k g t M ht (hMt t ht) hM0 (hc t ht)).2 z hzR j hj).trans ?_
    gcongr
    exact Finset.single_le_sum (f := Ck) (fun i _ => hCk i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hM2 : 0 ≤ M ^ 2 := by positivity
  by_cases hn : n < N0
  · simp only [hn, ite_true, mul_one]
    by_cases hm : m ≤ N0
    · calc _ ≤ ‖iteratedFDeriv ℝ j (carlemanTrunc g m t) z‖ +
            ‖iteratedFDeriv ℝ j (carlemanTrunc g n t) z‖ := norm_sub_le _ _
        _ ≤ Cs * M ^ 2 + Cs * M ^ 2 := add_le_add (hsmall m hm) (hsmall n hn.le)
        _ ≤ _ := by
          have := hℓL0 N0
          have : 0 ≤ B * (1 + ℓL N0) * M ^ 2 := by positivity
          linarith
    · push Not at hm
      have hL := hlarge g t M N0 m (hc t ht) ht (hMt t ht) hM0 le_rfl hm.le z hz j hj
      have e : iteratedFDeriv ℝ j (carlemanTrunc g m t) z - iteratedFDeriv ℝ j (carlemanTrunc g n t) z =
          (iteratedFDeriv ℝ j (carlemanTrunc g m t) z - iteratedFDeriv ℝ j (carlemanTrunc g N0 t) z) +
            (iteratedFDeriv ℝ j (carlemanTrunc g N0 t) z -
              iteratedFDeriv ℝ j (carlemanTrunc g n t) z) := by abel
      rw [e]
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ B * M ^ 2 * ℓL N0 + (Cs * M ^ 2 + Cs * M ^ 2) :=
          add_le_add hL ((norm_sub_le _ _).trans (add_le_add (hsmall N0 le_rfl)
            (hsmall n hn.le)))
        _ ≤ _ := by have := hℓL0 N0; nlinarith
  · simp only [hn, ite_false]
    push Not at hn
    refine (hlarge g t M n m (hc t ht) ht (hMt t ht) hM0 hn hnm z hz j hj).trans ?_
    have := hℓL0 n
    have := hℓL0 N0
    have : B ≤ B * (1 + ℓL N0) + 2 * Cs := by nlinarith
    calc B * M ^ 2 * ℓL n ≤ (B * (1 + ℓL N0) + 2 * Cs) * M ^ 2 * ℓL n := by gcongr

end BoltzmannBlowup.Torus
