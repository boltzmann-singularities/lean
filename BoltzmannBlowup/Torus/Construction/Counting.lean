module

public import BoltzmannBlowup.Torus.Construction.Lattice
public import BoltzmannBlowup.Torus.Construction.Scalar
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Counting translates

The counting estimate `eq:count` (2.3) and the plane, density and potential
bounds `eq:plane` (2.4) of §2.2. Plane integrals are integrals over a
two-dimensional subspace `S` of `Vel` with its own Lebesgue (Haar) measure,
translated by an offset `p`. `shell R` is the paper's `Σ_R`, `R ≤ ⟨u⟩ < 2R`.

The counting of lattice translates near a plane is done with Gaussian
weights instead of unit balls: the ball of radius `2R` is dominated by the
Gaussian `e · exp(-|u|²/(4R²))`, the product of two Gaussians on a linear
subspace is bounded by a Gaussian in the distance of their centres, and the
resulting lattice sum `∑ₖ exp(-β|x-k|²)` with small `β` is compared with the
integral over `ℝ³` by tiling with unit cells (`gaussSum_le_small`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- The shell Σ_R. -/
def shell (R : ℝ) : Set Vel := {u | R ≤ bracket u ∧ bracket u < 2 * R}

/-! ### Gaussian integrals on subspaces -/

section Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian integral `∫ exp(-b|z-w|²) = (π/b)^{n/2}` as a lower integral. -/
theorem counting_lintegral_gauss {b : ℝ} (hb : 0 < b) (w : E) :
    ∫⁻ z : E, ENNReal.ofReal (Real.exp (-(b * ‖z - w‖ ^ 2))) =
      ENNReal.ofReal ((π / b) ^ ((Module.finrank ℝ E : ℝ) / 2)) := by
  rw [lintegral_sub_right_eq_self (fun z => ENNReal.ofReal (Real.exp (-(b * ‖z‖ ^ 2)))) w]
  have hI := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) hb
  simp_rw [neg_mul] at hI
  have hint : Integrable (fun z : E => Real.exp (-(b * ‖z‖ ^ 2))) := by
    apply Integrable.of_integral_ne_zero
    rw [hI]; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le), hI]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Nearest point of a linear isometric image: some `z` satisfies
`‖y - z‖ ≤ ‖ι y - Z‖` for all `y`. -/
private theorem counting_exists_near (ι : E →ₗᵢ[ℝ] Vel) (Z : Vel) :
    ∃ z : E, ∀ y : E, ‖y - z‖ ≤ ‖ι y - Z‖ := by
  let K : Submodule ℝ Vel := LinearMap.range ι.toLinearMap
  obtain ⟨z, hz⟩ : K.starProjection Z ∈ K := K.starProjection_apply_mem Z
  refine ⟨z, fun y => ?_⟩
  have hy : ι y ∈ K := ⟨y, rfl⟩
  have h1 : K.starProjection (ι y - Z) = ι y - ι z := by
    rw [map_sub, K.starProjection_eq_self_iff.mpr hy]
    simp only [LinearIsometry.coe_toLinearMap] at hz
    rw [hz]
  calc ‖y - z‖ = ‖ι y - ι z‖ := by rw [← map_sub, LinearIsometry.norm_map]
    _ = ‖K.starProjection (ι y - Z)‖ := by rw [h1]
    _ ≤ ‖ι y - Z‖ := K.norm_starProjection_apply_le _

/-- A Gaussian centred off a subspace integrates to at most the centred value. -/
private theorem counting_lintegral_gauss_le (ι : E →ₗᵢ[ℝ] Vel) {b : ℝ} (hb : 0 < b) (Z : Vel) :
    ∫⁻ y : E, ENNReal.ofReal (Real.exp (-(b * ‖ι y - Z‖ ^ 2))) ≤
      ENNReal.ofReal ((π / b) ^ ((Module.finrank ℝ E : ℝ) / 2)) := by
  obtain ⟨z, hz⟩ := counting_exists_near ι Z
  rw [← counting_lintegral_gauss hb z]
  refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have h := hz y
  have : ‖y - z‖ ^ 2 ≤ ‖ι y - Z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith

/-- Product of two Gaussians on a subspace. -/
theorem counting_lintegral_two_gauss (ι : E →ₗᵢ[ℝ] Vel) {b₁ b₂ m : ℝ} (hb₂ : 0 < b₂)
    (hm : 0 ≤ m) (h₁ : m ≤ b₁) (h₂ : m ≤ b₂) (Z₁ Z₂ : Vel) :
    ∫⁻ y : E, ENNReal.ofReal (Real.exp (-(b₁ * ‖ι y - Z₁‖ ^ 2)) *
        Real.exp (-(b₂ * ‖ι y - Z₂‖ ^ 2))) ≤
      ENNReal.ofReal (Real.exp (-(m / 4 * ‖Z₁ - Z₂‖ ^ 2))) *
        ENNReal.ofReal ((2 * π / b₂) ^ ((Module.finrank ℝ E : ℝ) / 2)) := by
  calc _ ≤ ∫⁻ y : E, ENNReal.ofReal (Real.exp (-(m / 4 * ‖Z₁ - Z₂‖ ^ 2))) *
        ENNReal.ofReal (Real.exp (-(b₂ / 2 * ‖ι y - Z₂‖ ^ 2))) := by
        refine lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        set A := ‖ι y - Z₁‖
        set Bn := ‖ι y - Z₂‖
        have htri : ‖Z₁ - Z₂‖ ≤ A + Bn := by
          calc ‖Z₁ - Z₂‖ = ‖(ι y - Z₂) - (ι y - Z₁)‖ := by congr 1; abel
            _ ≤ Bn + A := norm_sub_le _ _
            _ = A + Bn := add_comm _ _
        have hD : ‖Z₁ - Z₂‖ ^ 2 ≤ 2 * A ^ 2 + 2 * Bn ^ 2 := by
          have := mul_self_le_mul_self (norm_nonneg _) htri
          nlinarith [sq_nonneg (A - Bn)]
        nlinarith [mul_le_mul_of_nonneg_left hD hm, mul_le_mul_of_nonneg_right h₁ (sq_nonneg A),
          mul_le_mul_of_nonneg_right h₂ (sq_nonneg Bn), sq_nonneg Bn]
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        calc _ ≤ ENNReal.ofReal ((π / (b₂ / 2)) ^ ((Module.finrank ℝ E : ℝ) / 2)) :=
              counting_lintegral_gauss_le ι (by positivity) Z₂
          _ = _ := by congr 2; field_simp

end Gaussian

/-! ### Lattice Gaussian sums in `ℝ≥0∞` -/

/-- The lattice Gaussian sum `∑ₖ exp(-c|y-k|²)` in `ℝ≥0∞`. -/
def gaussSum (c : ℝ) (y : Vel) : ℝ≥0∞ :=
  ∑' k : Lattice, ENNReal.ofReal (Real.exp (-(c * ‖y - lat k‖ ^ 2)))

/-- `gaussSum` is the `ℝ≥0∞` version of `theta`. -/
theorem ofReal_theta {c : ℝ} (hc : 0 < c) (y : Vel) :
    ENNReal.ofReal (theta c y) = gaussSum c y :=
  ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) (theta_summable hc y)

/-- `gaussSum` is non-increasing in `c`. -/
theorem gaussSum_anti {c₁ c₂ : ℝ} (h : c₁ ≤ c₂) (y : Vel) : gaussSum c₂ y ≤ gaussSum c₁ y :=
  tsum_le_tsum fun _ => ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h (sq_nonneg _))))

/-- Measurability of `gaussSum` in the point. -/
theorem gaussSum_measurable (c : ℝ) : Measurable (gaussSum c) :=
  Measurable.tsum fun _ => ENNReal.measurable_ofReal.comp (by fun_prop)

private theorem cell_measurable : MeasurableSet cell := by
  have : cell = ⋂ i : Fin 3, (fun x : Vel => x i) ⁻¹' Ico 0 1 := by ext x; simp [cell]
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (by fun_prop)

private theorem volume_cell : volume cell = 1 := by
  have hc : cell = (WithLp.ofLp : Vel → (Fin 3 → ℝ)) ⁻¹' (Set.pi univ fun _ => Ico (0 : ℝ) 1) := by
    ext x; simp [cell]
  rw [hc, (PiLp.volume_preserving_ofLp (ι := Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp

private theorem tile_sum (z : Vel) :
    ∑' k : Lattice, cell.indicator (fun _ => (1 : ℝ≥0∞)) (z - lat k) = 1 := by
  have key : ∀ k : Lattice, z - lat k ∈ cell ↔ k = fun i => ⌊z i⌋ := by
    intro k
    simp only [cell, mem_ofPred_eq, mem_Ico, PiLp.sub_apply, lat_apply]
    constructor
    · intro h; funext i; rw [eq_comm, Int.floor_eq_iff]
      constructor <;> linarith [h i]
    · rintro rfl i
      exact ⟨by linarith [Int.floor_le (z i)], by linarith [Int.lt_floor_add_one (z i)]⟩
  rw [tsum_eq_single (fun i => ⌊z i⌋)]
  · simp [indicator, key]
  · intro k hk; simp [indicator, key, hk]

/-- Small-parameter bound by tiling with unit cells:
`∑ₖ exp(-β|y-k|²) ≤ e³ (2π/β)^{3/2}` for `0 < β ≤ 1`. -/
theorem gaussSum_le_small {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (y : Vel) :
    gaussSum β y ≤ ENNReal.ofReal (Real.exp 3 * (2 * π / β) ^ ((3 : ℝ) / 2)) := by
  have hpt : ∀ (k : Lattice) (z : Vel), z - lat k ∈ cell →
      Real.exp (-(β * ‖y - lat k‖ ^ 2)) ≤ Real.exp 3 * Real.exp (-(β / 2 * ‖z - y‖ ^ 2)) := by
    intro k z hz
    have h3 : ‖z - lat k‖ ^ 2 ≤ 3 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have h0 := hz 0; have h1 := hz 1; have h2 := hz 2
      simp only [mem_Ico] at h0 h1 h2
      nlinarith
    have htri : ‖z - y‖ ≤ ‖y - lat k‖ + ‖z - lat k‖ := by
      calc ‖z - y‖ = ‖(z - lat k) - (y - lat k)‖ := by congr 1; abel
        _ ≤ ‖z - lat k‖ + ‖y - lat k‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    have hC : ‖z - y‖ ^ 2 ≤ 2 * ‖y - lat k‖ ^ 2 + 6 := by
      have := mul_self_le_mul_self (norm_nonneg _) htri
      nlinarith [sq_nonneg (‖y - lat k‖ - ‖z - lat k‖)]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [mul_le_mul_of_nonneg_left hC hβ.le]
  have hind : ∀ k : Lattice, ∫⁻ z : Vel, cell.indicator (fun _ => (1 : ℝ≥0∞)) (z - lat k) = 1 := by
    intro k
    rw [lintegral_sub_right_eq_self (fun z => cell.indicator (fun _ => (1 : ℝ≥0∞)) z) (lat k),
      lintegral_indicator_const cell_measurable, one_mul, volume_cell]
  have hmeas : ∀ k : Lattice, AEMeasurable (fun z : Vel => cell.indicator (fun _ => (1 : ℝ≥0∞))
      (z - lat k) * ENNReal.ofReal (Real.exp 3 * Real.exp (-(β / 2 * ‖z - y‖ ^ 2)))) := by
    intro k
    refine (Measurable.mul ?_ ?_).aemeasurable
    · exact (measurable_const.indicator cell_measurable).comp (measurable_id.sub_const _)
    · exact ENNReal.measurable_ofReal.comp (by fun_prop)
  calc gaussSum β y = ∑' k : Lattice, ∫⁻ z : Vel, cell.indicator (fun _ => (1 : ℝ≥0∞))
        (z - lat k) * ENNReal.ofReal (Real.exp (-(β * ‖y - lat k‖ ^ 2))) := by
        unfold gaussSum
        congr 1; funext k
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hind, one_mul]
    _ ≤ ∑' k : Lattice, ∫⁻ z : Vel, cell.indicator (fun _ => (1 : ℝ≥0∞)) (z - lat k) *
        ENNReal.ofReal (Real.exp 3 * Real.exp (-(β / 2 * ‖z - y‖ ^ 2))) := by
        refine tsum_le_tsum fun k => lintegral_mono fun z => ?_
        by_cases hz : z - lat k ∈ cell
        · simp only [indicator_of_mem hz, one_mul]
          exact ENNReal.ofReal_le_ofReal (hpt k z hz)
        · simp [indicator_of_notMem hz]
    _ = ∫⁻ z : Vel, ∑' k : Lattice, cell.indicator (fun _ => (1 : ℝ≥0∞)) (z - lat k) *
        ENNReal.ofReal (Real.exp 3 * Real.exp (-(β / 2 * ‖z - y‖ ^ 2))) :=
        (lintegral_tsum hmeas).symm
    _ = ∫⁻ z : Vel, ENNReal.ofReal (Real.exp 3) *
        ENNReal.ofReal (Real.exp (-(β / 2 * ‖z - y‖ ^ 2))) := by
        congr 1; funext z
        rw [ENNReal.tsum_mul_right, tile_sum, one_mul, ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, counting_lintegral_gauss (by positivity),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, finrank_euclideanSpace, Fintype.card_fin]
        congr 3
        · field_simp

/-- Uniform bound for `c ≥ 1/4`. -/
private theorem gaussSum_le_quarter {c : ℝ} (hc : 1 / 4 ≤ c) (y : Vel) :
    gaussSum c y ≤ ENNReal.ofReal (Real.exp 3 * (8 * π) ^ ((3 : ℝ) / 2)) := by
  refine (gaussSum_anti hc y).trans ((gaussSum_le_small (by norm_num) (by norm_num) y).trans_eq ?_)
  congr 3; ring

/-! ### Balls on subspaces -/

section Ball

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem one_le_gauss_weight {R : ℝ} (hR : 0 < R) {u : Vel} (hu : ‖u‖ < 2 * R) :
    1 ≤ Real.exp 1 * Real.exp (-(1 / (4 * R ^ 2) * ‖u‖ ^ 2)) := by
  rw [← Real.exp_add]
  have h1 : ‖u‖ ^ 2 < (2 * R) ^ 2 := pow_lt_pow_left₀ hu (norm_nonneg _) two_ne_zero
  have h2 : 1 / (4 * R ^ 2) * ‖u‖ ^ 2 ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; nlinarith
  exact Real.one_le_exp_iff.mpr (by linarith)

/-- Area (volume) of a ball cut by an affine subspace. -/
theorem counting_lintegral_ball_le (ι : E →ₗᵢ[ℝ] Vel) (p : Vel) {R : ℝ} (hR : 0 < R) :
    ∫⁻ y : E, (Metric.ball (0 : Vel) (2 * R)).indicator (fun _ => (1 : ℝ≥0∞)) (p + ι y) ≤
      ENNReal.ofReal (Real.exp 1 * (4 * π * R ^ 2) ^ ((Module.finrank ℝ E : ℝ) / 2)) := by
  calc _ ≤ ∫⁻ y : E, ENNReal.ofReal (Real.exp 1) *
        ENNReal.ofReal (Real.exp (-(1 / (4 * R ^ 2) * ‖ι y - (-p)‖ ^ 2))) := by
        refine lintegral_mono fun y => ?_
        by_cases hy : p + ι y ∈ Metric.ball (0 : Vel) (2 * R)
        · rw [indicator_of_mem hy, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mem_ball_zero_iff] at hy
          rw [sub_neg_eq_add, add_comm]
          exact one_le_gauss_weight hR hy
        · simp [indicator_of_notMem hy]
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        calc _ ≤ ENNReal.ofReal (Real.exp 1) *
              ENNReal.ofReal ((π / (1 / (4 * R ^ 2))) ^ ((Module.finrank ℝ E : ℝ) / 2)) := by
              gcongr; exact counting_lintegral_gauss_le ι (by positivity) _
          _ = _ := by
              rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
              congr 3; field_simp

/-- Lattice Gaussians integrated over a ball cut by an affine subspace. -/
theorem counting_lintegral_ball_gaussSum (ι : E →ₗᵢ[ℝ] Vel) (p x : Vel) {R c s m : ℝ}
    (hR : 0 < R) (hc : 0 < c) (hs : s ≠ 0) (hm : 0 < m) (hm₁ : m ≤ 1 / (4 * R ^ 2))
    (hm₂ : m ≤ c * s ^ 2) :
    ∫⁻ y : E, (Metric.ball (0 : Vel) (2 * R)).indicator (fun u => gaussSum c (x + s • u))
        (p + ι y) ≤
      ENNReal.ofReal (Real.exp 1 * (2 * π / (c * s ^ 2)) ^ ((Module.finrank ℝ E : ℝ) / 2)) *
        gaussSum (m / (4 * s ^ 2)) x := by
  set Z₂ : Lattice → Vel := fun k => s⁻¹ • (lat k - x - s • p)
  have hvec : ∀ (k : Lattice) (y : E), x + s • (p + ι y) - lat k = s • (ι y - Z₂ k) := by
    intro k y
    simp only [Z₂, smul_sub, smul_inv_smul₀ hs, smul_add]
    abel
  have hnorm : ∀ (k : Lattice) (y : E),
      c * ‖x + s • (p + ι y) - lat k‖ ^ 2 = c * s ^ 2 * ‖ι y - Z₂ k‖ ^ 2 := by
    intro k y
    rw [hvec, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  have hdist : ∀ k : Lattice, m / 4 * ‖-p - Z₂ k‖ ^ 2 = m / (4 * s ^ 2) * ‖x - lat k‖ ^ 2 := by
    intro k
    have : -p - Z₂ k = s⁻¹ • (x - lat k) := by
      simp only [Z₂, smul_sub, smul_smul, inv_mul_cancel₀ hs, one_smul]
      abel
    rw [this, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow]
    field_simp
  set F : Lattice → E → ℝ≥0∞ := fun k y => ENNReal.ofReal
    (Real.exp (-(1 / (4 * R ^ 2) * ‖ι y - (-p)‖ ^ 2)) * Real.exp (-(c * s ^ 2 * ‖ι y - Z₂ k‖ ^ 2)))
  have hF : ∀ k, AEMeasurable (F k) := fun k =>
    (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable
  calc _ ≤ ∫⁻ y : E, ENNReal.ofReal (Real.exp 1) * ∑' k : Lattice, F k y := by
        refine lintegral_mono fun y => ?_
        by_cases hy : p + ι y ∈ Metric.ball (0 : Vel) (2 * R)
        · rw [indicator_of_mem hy]
          rw [mem_ball_zero_iff] at hy
          have h1 := one_le_gauss_weight hR hy
          calc gaussSum c (x + s • (p + ι y))
              ≤ ENNReal.ofReal (Real.exp 1 * Real.exp (-(1 / (4 * R ^ 2) * ‖p + ι y‖ ^ 2))) *
                  gaussSum c (x + s • (p + ι y)) := by
                conv_lhs => rw [← one_mul (gaussSum c _)]
                gcongr
                rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1
            _ = _ := by
                rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc, gaussSum,
                  ← ENNReal.tsum_mul_left]
                congr 2; funext k
                simp only [F]
                rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hnorm, sub_neg_eq_add, add_comm (ι y)]
        · simp [indicator_of_notMem hy]
    _ = ENNReal.ofReal (Real.exp 1) * ∑' k : Lattice, ∫⁻ y : E, F k y := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum hF]
    _ ≤ ENNReal.ofReal (Real.exp 1) * ∑' k : Lattice,
        ENNReal.ofReal (Real.exp (-(m / (4 * s ^ 2) * ‖x - lat k‖ ^ 2))) *
          ENNReal.ofReal ((2 * π / (c * s ^ 2)) ^ ((Module.finrank ℝ E : ℝ) / 2)) := by
        gcongr with k
        rw [← hdist]
        exact counting_lintegral_two_gauss ι (by positivity) hm.le hm₁ hm₂ _ _
    _ = _ := by
        rw [ENNReal.tsum_mul_right, ENNReal.ofReal_mul (Real.exp_pos _).le, gaussSum]
        ring

end Ball

/-! ### Pointwise bounds on shells -/

private theorem one_le_br (u : Vel) : 1 ≤ bracket u :=
  Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖u‖])

private theorem norm_le_br (u : Vel) : ‖u‖ ≤ bracket u :=
  Real.le_sqrt_of_sq_le (by linarith)

private theorem one_le_log_br (u : Vel) : 1 ≤ Real.log (Real.exp 1 + bracket u) := by
  have := one_le_br u
  rw [Real.le_log_iff_exp_le (by positivity)]
  linarith

private theorem B_le_br (u : Vel) : B u ≤ 1 / bracket u ^ 3 := by
  have hb := one_le_br u
  have hdeg : degree κ = ((3 : ℕ) : ℝ) := by simp [degree, κ, Kernel.constant]
  unfold B profile
  rw [hdeg, Real.rpow_natCast]
  apply one_div_le_one_div_of_le (by positivity)
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (one_le_log_br u) (by norm_num))

private theorem br_le_D (u : Vel) : bracket u ^ ((2 : ℝ) / 3) ≤ D u := by
  have hw : widthExponent κ = 2 / 3 := by simp [widthExponent, κ, Kernel.constant]
  unfold D width
  rw [hw]
  exact le_mul_of_one_le_right (by have := one_le_br u; positivity)
    (Real.one_le_rpow (one_le_log_br u) (by norm_num))

private theorem shell_pos {R : ℝ} (hR : 0 < R) {u : Vel} (hu : u ∈ shell R) : 0 < bracket u :=
  hR.trans_le hu.1

/-- On the shell, `‖u‖ < 2R`. -/
theorem shell_subset_ball (R : ℝ) : shell R ⊆ Metric.ball (0 : Vel) (2 * R) := fun u hu => by
  rw [mem_ball_zero_iff]; exact (norm_le_br u).trans_lt hu.2

/-- The shell is measurable. -/
theorem shell_measurable (R : ℝ) : MeasurableSet (shell R) := by
  have hc : Continuous bracket := by unfold bracket; fun_prop
  exact (measurableSet_le measurable_const hc.measurable).inter
    (measurableSet_lt hc.measurable measurable_const)

private theorem shell_B {R : ℝ} (hR : 0 < R) {u : Vel} (hu : u ∈ shell R) : B u ≤ 1 / R ^ 3 :=
  (B_le_br u).trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ hR.le hu.1 3))

private theorem shell_D {R : ℝ} (hR : 0 < R) {u : Vel} (hu : u ∈ shell R) :
    R ^ ((4 : ℝ) / 3) / 4 ≤ D u ^ 2 / 4 := by
  have h1 : R ^ ((2 : ℝ) / 3) ≤ D u :=
    (Real.rpow_le_rpow hR.le hu.1 (by norm_num)).trans (br_le_D u)
  have h2 : R ^ ((4 : ℝ) / 3) = (R ^ ((2 : ℝ) / 3)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]; norm_num
  rw [h2]
  gcongr

private theorem shell_P {R : ℝ} (hR : 0 < R) {u : Vel} (hu : u ∈ shell R) :
    P u ≤ R ^ (-(3 + δ)) :=
  Real.rpow_le_rpow_of_nonpos hR hu.1 (by norm_num [δ])

private theorem shell_H {R : ℝ} (hR : 0 < R) (t : ℝ) (x : Vel) {u : Vel} (hu : u ∈ shell R) :
    ENNReal.ofReal (H t x u) ≤
      ENNReal.ofReal (1 / R ^ 3) * gaussSum (R ^ ((4 : ℝ) / 3) / 4) (x + τ t • u) := by
  rw [H_eq_theta, ENNReal.ofReal_mul (B_pos u).le, ofReal_theta (D_sq_div_pos u)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (shell_B hR hu)) (gaussSum_anti (shell_D hR hu) _)

private theorem shell_W {R : ℝ} (hR : 0 < R) (t : ℝ) (x : Vel) {u : Vel} (hu : u ∈ shell R) :
    ENNReal.ofReal (W t x u) ≤
      ENNReal.ofReal (1 / R ^ 3) * gaussSum (R ^ ((4 : ℝ) / 3) / 4) (x + τ t • u) +
        ENNReal.ofReal (R ^ (-(3 + δ))) := by
  rw [W, ENNReal.ofReal_add (H_pos t x u).le (P_pos u).le]
  exact add_le_add (shell_H hR t x hu) (ENNReal.ofReal_le_ofReal (shell_P hR hu))

/-! ### Time factors -/

private theorem tau_abs {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (h1 : t ≠ 1) :
    0 < |τ t| ∧ |τ t| ≤ 1 := by
  refine ⟨abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h1)), abs_le.mpr ⟨?_, ?_⟩⟩ <;>
    simp only [τ] <;> linarith [ht.1, ht.2]

private theorem K_eq_tau (t : ℝ) : K t = |τ t| ^ (-(1 / 3 : ℝ)) := rfl

/-- If `|τ| ≤ R^{-e}` then `R^{e/3} ≤ K`. -/
private theorem rpow_le_K {t R e : ℝ} (hR : 0 < R) (ht : t ∈ Icc (0 : ℝ) 2) (h1 : t ≠ 1)
    (ha : |τ t| ≤ R ^ (-e)) : R ^ (e / 3) ≤ K t := by
  rw [K_eq_tau]
  calc R ^ (e / 3) = (R ^ (-e)) ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_mul hR.le]; ring_nf
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos (tau_abs ht h1).1 ha (by norm_num)

/-! ### The plane estimate -/

private theorem plane_big_arith {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hR : 1 ≤ R) :
    1 / R ^ 3 * ((Real.exp 1 * (2 * π / (R ^ ((4 : ℝ) / 3) / 4 * a ^ 2))) *
      (Real.exp 3 * (2 * π / (1 / (4 * R ^ 2) / (4 * a ^ 2))) ^ ((3 : ℝ) / 2))) ≤
      (8 * π * Real.exp 1 * (Real.exp 3 * (32 * π) ^ ((3 : ℝ) / 2))) * R ^ (-(1 + δ)) := by
  have hR0 : 0 < R := by linarith
  have h43 : 0 < R ^ ((4 : ℝ) / 3) := by positivity
  have h1 : 2 * π / (1 / (4 * R ^ 2) / (4 * a ^ 2)) = 32 * π * (a * R) ^ 2 := by
    field_simp; ring
  have h2 : (32 * π * (a * R) ^ 2) ^ ((3 : ℝ) / 2) = (32 * π) ^ ((3 : ℝ) / 2) * (a * R) ^ 3 := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  set C₁ := 8 * π * Real.exp 1 * (Real.exp 3 * (32 * π) ^ ((3 : ℝ) / 2))
  have hC₁ : 0 < C₁ := by positivity
  have heq : 1 / R ^ 3 * ((Real.exp 1 * (2 * π / (R ^ ((4 : ℝ) / 3) / 4 * a ^ 2))) *
      (Real.exp 3 * (2 * π / (1 / (4 * R ^ 2) / (4 * a ^ 2))) ^ ((3 : ℝ) / 2))) =
      C₁ * a * (R ^ ((4 : ℝ) / 3))⁻¹ := by
    rw [h1, h2]; simp only [C₁]; field_simp; ring
  rw [heq, ← Real.rpow_neg hR0.le]
  calc C₁ * a * R ^ (-(4 / 3 : ℝ)) ≤ C₁ * 1 * R ^ (-(4 / 3 : ℝ)) := by gcongr
    _ ≤ C₁ * R ^ (-(1 + δ)) := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hR (by norm_num [δ])) hC₁.le

/-- `eq:plane` (2.4), plane estimate for `d = 2`. -/
theorem plane_estimate : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 2, t ≠ 1 → ∀ (x p : Vel) (R : ℝ), 1 ≤ R →
    ∀ S : Submodule ℝ Vel, Module.finrank ℝ S = 2 →
      ∫⁻ y : S, (shell R).indicator (fun u => ENNReal.ofReal (W t x u)) (p + y) ≤
        ENNReal.ofReal (C * K t * R ^ (-(1 + δ))) := by
  set Cθ := Real.exp 3 * (8 * π) ^ ((3 : ℝ) / 2)
  set C₁ := 8 * π * Real.exp 1 * (Real.exp 3 * (32 * π) ^ ((3 : ℝ) / 2))
  have hCθ : 0 < Cθ := by positivity
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨4 * π * Real.exp 1 * (Cθ + 1) + C₁, by positivity, ?_⟩
  intro t ht h1 x p R hR S hS
  have hR0 : 0 < R := by linarith
  obtain ⟨ha0, ha1⟩ := tau_abs ht h1
  have hK1 : 1 ≤ K t := one_le_K ht h1
  set s := τ t with hs_def
  set a := |s| with ha_def
  have hs0 : s ≠ 0 := abs_pos.mp ha0
  set ι := S.subtypeₗᵢ
  set c := R ^ ((4 : ℝ) / 3) / 4 with hc_def
  have hR43 : 1 ≤ R ^ ((4 : ℝ) / 3) := Real.one_le_rpow hR (by norm_num)
  have hc4 : 1 / 4 ≤ c := by rw [hc_def]; linarith
  set G : Vel → ℝ≥0∞ := fun u => gaussSum c (x + s • u)
  have hG : Measurable G := (gaussSum_measurable c).comp (by fun_prop)
  set bl := Metric.ball (0 : Vel) (2 * R)
  have hdim : ((Module.finrank ℝ S : ℕ) : ℝ) / 2 = 1 := by rw [hS]; norm_num
  have hRp : 0 < R ^ (-(1 + δ)) := by positivity
  -- reduction to a ball
  have hstep : ∫⁻ y : S, (shell R).indicator (fun u => ENNReal.ofReal (W t x u)) (p + y) ≤
      ENNReal.ofReal (1 / R ^ 3) * (∫⁻ y : S, bl.indicator G (p + ι y)) +
      ENNReal.ofReal (R ^ (-(3 + δ))) *
        (∫⁻ y : S, bl.indicator (fun _ => (1 : ℝ≥0∞)) (p + ι y)) := by
    calc _ ≤ ∫⁻ y : S, (ENNReal.ofReal (1 / R ^ 3) * bl.indicator G (p + ι y) +
          ENNReal.ofReal (R ^ (-(3 + δ))) * bl.indicator (fun _ => (1 : ℝ≥0∞)) (p + ι y)) := by
          refine lintegral_mono fun y => ?_
          by_cases hy : p + (y : Vel) ∈ shell R
          · have hb : p + ι y ∈ bl := shell_subset_ball R hy
            rw [indicator_of_mem hy, indicator_of_mem hb, indicator_of_mem hb, mul_one]
            exact shell_W hR0 t x hy
          · rw [indicator_of_notMem hy]; exact bot_le
      _ = _ := by
          have hm : Measurable fun y : S => ENNReal.ofReal (1 / R ^ 3) * bl.indicator G (p + ι y) :=
            measurable_const.mul ((hG.indicator measurableSet_ball).comp (by fun_prop))
          rw [lintegral_add_left hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- the radial part
  have hP : ENNReal.ofReal (R ^ (-(3 + δ))) *
      (∫⁻ y : S, bl.indicator (fun _ => (1 : ℝ≥0∞)) (p + ι y)) ≤
      ENNReal.ofReal (4 * π * Real.exp 1 * K t * R ^ (-(1 + δ))) := by
    calc _ ≤ ENNReal.ofReal (R ^ (-(3 + δ))) *
          ENNReal.ofReal (Real.exp 1 * (4 * π * R ^ 2) ^ ((Module.finrank ℝ S : ℝ) / 2)) := by
          gcongr; exact counting_lintegral_ball_le ι p hR0
      _ = ENNReal.ofReal (4 * π * Real.exp 1 * R ^ (-(1 + δ))) := by
          rw [← ENNReal.ofReal_mul (by positivity), hdim, Real.rpow_one]
          congr 1
          have : R ^ (-(1 + δ)) = R ^ (-(3 + δ)) * R ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hR0]; congr 1; push_cast; ring
          rw [this]; ring
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have := mul_le_mul_of_nonneg_left hK1 (by positivity : (0 : ℝ) ≤ 4 * π * Real.exp 1)
          nlinarith
  -- the lattice part
  have hH : ENNReal.ofReal (1 / R ^ 3) * (∫⁻ y : S, bl.indicator G (p + ι y)) ≤
      ENNReal.ofReal ((4 * π * Real.exp 1 * Cθ + C₁) * K t * R ^ (-(1 + δ))) := by
    rcases le_or_gt a (R ^ (-(1 / 2 : ℝ))) with hsmall | hbig
    · -- small `|τ|`: trivial bound
      have hKR : R ^ ((1 / 2 : ℝ) / 3) ≤ K t := rpow_le_K hR0 ht h1 hsmall
      calc _ ≤ ENNReal.ofReal (1 / R ^ 3) * ∫⁻ y : S, (ENNReal.ofReal Cθ *
            bl.indicator (fun _ => (1 : ℝ≥0∞)) (p + ι y)) := by
            gcongr with y
            by_cases hy : p + ι y ∈ bl
            · rw [indicator_of_mem hy, indicator_of_mem hy, mul_one]
              exact gaussSum_le_quarter hc4 _
            · simp [indicator_of_notMem hy]
        _ ≤ ENNReal.ofReal (1 / R ^ 3) * (ENNReal.ofReal Cθ *
            ENNReal.ofReal (Real.exp 1 * (4 * π * R ^ 2) ^ ((Module.finrank ℝ S : ℝ) / 2))) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            gcongr; exact counting_lintegral_ball_le ι p hR0
        _ = ENNReal.ofReal (4 * π * Real.exp 1 * Cθ * R ^ (-(1 : ℝ))) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hdim,
              Real.rpow_one, Real.rpow_neg_one]
            congr 1; field_simp
        _ ≤ _ := by
            apply ENNReal.ofReal_le_ofReal
            have hR1 : R ^ (-(1 : ℝ)) ≤ K t * R ^ (-(1 + δ)) := by
              calc R ^ (-(1 : ℝ)) = R ^ ((1 / 2 : ℝ) / 3) * R ^ (-(1 + δ)) := by
                    rw [← Real.rpow_add hR0]; norm_num [δ]
                _ ≤ K t * R ^ (-(1 + δ)) := by gcongr
            have h0 : 0 ≤ K t * R ^ (-(1 + δ)) := by positivity
            have := mul_le_mul_of_nonneg_left hR1
              (by positivity : (0 : ℝ) ≤ 4 * π * Real.exp 1 * Cθ)
            nlinarith [mul_nonneg hC₁.le h0]
    · -- large `|τ|`: counting near the plane
      have ha2 : R ^ (-(1 : ℝ)) < a ^ 2 := by
        have : R ^ (-(1 : ℝ)) = (R ^ (-(1 / 2 : ℝ))) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]; norm_num
        rw [this]; exact pow_lt_pow_left₀ hbig (by positivity) two_ne_zero
      have hs2 : s ^ 2 = a ^ 2 := (sq_abs s).symm
      have hm₂ : 1 / (4 * R ^ 2) ≤ c * s ^ 2 := by
        rw [hs2, hc_def]
        have h13 : R ^ ((4 : ℝ) / 3) * R ^ (-(1 : ℝ)) ≥ 1 := by
          rw [← Real.rpow_add hR0]; exact Real.one_le_rpow hR (by norm_num)
        have hRR : 1 / (4 * R ^ 2) ≤ 1 / 4 := by
          apply one_div_le_one_div_of_le (by norm_num); nlinarith
        have : R ^ ((4 : ℝ) / 3) * R ^ (-(1 : ℝ)) ≤ R ^ ((4 : ℝ) / 3) * a ^ 2 :=
          mul_le_mul_of_nonneg_left ha2.le (by positivity)
        nlinarith
      have hβ : 1 / (4 * R ^ 2) / (4 * s ^ 2) ≤ 1 := by
        rw [hs2, div_div, div_le_one (by positivity)]
        have : R ^ (-(1 : ℝ)) * R ^ 2 = R := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hR0]; norm_num
        have := mul_le_mul_of_nonneg_right ha2.le (by positivity : (0 : ℝ) ≤ R ^ 2)
        nlinarith
      calc _ ≤ ENNReal.ofReal (1 / R ^ 3) *
            (ENNReal.ofReal (Real.exp 1 * (2 * π / (c * s ^ 2)) ^ ((Module.finrank ℝ S : ℝ) / 2)) *
              gaussSum (1 / (4 * R ^ 2) / (4 * s ^ 2)) x) := by
            gcongr
            exact counting_lintegral_ball_gaussSum ι p x hR0 (by positivity) hs0 (by positivity)
              le_rfl hm₂
        _ ≤ ENNReal.ofReal (1 / R ^ 3) *
            (ENNReal.ofReal (Real.exp 1 * (2 * π / (c * s ^ 2)) ^ ((Module.finrank ℝ S : ℝ) / 2)) *
              ENNReal.ofReal (Real.exp 3 * (2 * π / (1 / (4 * R ^ 2) / (4 * s ^ 2))) ^
                ((3 : ℝ) / 2))) := by
            gcongr; exact gaussSum_le_small (by positivity) hβ x
        _ ≤ _ := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hdim,
              Real.rpow_one, hs2]
            apply ENNReal.ofReal_le_ofReal
            refine (plane_big_arith ha0 ha1 hR).trans ?_
            have h0 : 0 ≤ R ^ (-(1 + δ)) := hRp.le
            have := mul_le_mul_of_nonneg_left hK1 (mul_nonneg hC₁.le h0)
            nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * π * Real.exp 1 * Cθ)
              (by linarith : (0 : ℝ) ≤ K t)) h0]
  calc _ ≤ _ := hstep
    _ ≤ _ := add_le_add hH hP
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-! ### The density bound -/

private theorem space_big_arith {a R : ℝ} (ha : 0 < a) (hR : 1 ≤ R) :
    1 / R ^ 3 * ((Real.exp 1 * (2 * π / (R ^ ((4 : ℝ) / 3) / 4 * a ^ 2)) ^ ((3 : ℝ) / 2)) *
      (Real.exp 3 * (2 * π / (1 / (4 * R ^ 2) / (4 * a ^ 2))) ^ ((3 : ℝ) / 2))) =
      Real.exp 1 * Real.exp 3 * (256 * π ^ 2) ^ ((3 : ℝ) / 2) * R ^ (-(2 : ℝ)) := by
  have hR0 : 0 < R := by linarith
  have h43 : 0 < R ^ ((4 : ℝ) / 3) := by positivity
  have hprod : 2 * π / (R ^ ((4 : ℝ) / 3) / 4 * a ^ 2) * (2 * π / (1 / (4 * R ^ 2) / (4 * a ^ 2)))
      = 256 * π ^ 2 * R ^ ((2 : ℝ) / 3) := by
    have : R ^ ((2 : ℝ) / 3) * R ^ ((4 : ℝ) / 3) = R ^ 2 := by
      rw [← Real.rpow_add hR0, ← Real.rpow_natCast]; norm_num
    field_simp
    rw [← this]; ring
  have hR23 : (R ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) = R := by
    rw [← Real.rpow_mul hR0.le]; norm_num
  have hR2 : R ^ (-(2 : ℝ)) = 1 / R ^ 2 := by
    rw [Real.rpow_neg hR0.le, one_div]; norm_cast
  calc _ = 1 / R ^ 3 * (Real.exp 1 * Real.exp 3 *
        ((2 * π / (R ^ ((4 : ℝ) / 3) / 4 * a ^ 2)) *
          (2 * π / (1 / (4 * R ^ 2) / (4 * a ^ 2)))) ^ ((3 : ℝ) / 2)) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]; ring
    _ = _ := by
        rw [hprod, Real.mul_rpow (by positivity) (by positivity), hR23, hR2]
        field_simp

/-- Integral of `H` over one shell. -/
private theorem shell_lintegral (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) (h1 : t ≠ 1) (x : Vel) {R : ℝ}
    (hR : 1 ≤ R) :
    ∫⁻ w : Vel, (shell R).indicator
        (fun u => ENNReal.ofReal (1 / R ^ 3) * gaussSum (R ^ ((4 : ℝ) / 3) / 4) (x + τ t • u)) w ≤
      ENNReal.ofReal ((Real.exp 1 * (4 * π) ^ ((3 : ℝ) / 2) * (Real.exp 3 * (8 * π) ^ ((3 : ℝ) / 2)) +
        Real.exp 1 * Real.exp 3 * (256 * π ^ 2) ^ ((3 : ℝ) / 2)) * K t * R ^ (-(1 / 3 : ℝ))) := by
  set Cθ := Real.exp 3 * (8 * π) ^ ((3 : ℝ) / 2)
  set C₀ := Real.exp 1 * (4 * π) ^ ((3 : ℝ) / 2) * Cθ
  set C₂ := Real.exp 1 * Real.exp 3 * (256 * π ^ 2) ^ ((3 : ℝ) / 2)
  have hC₀ : 0 < C₀ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  have hR0 : 0 < R := by linarith
  obtain ⟨ha0, _⟩ := tau_abs ht h1
  have hK1 : 1 ≤ K t := one_le_K ht h1
  set s := τ t
  set a := |s|
  have hs0 : s ≠ 0 := abs_pos.mp ha0
  set c := R ^ ((4 : ℝ) / 3) / 4 with hc_def
  have hR43 : 1 ≤ R ^ ((4 : ℝ) / 3) := Real.one_le_rpow hR (by norm_num)
  have hc4 : 1 / 4 ≤ c := by rw [hc_def]; linarith
  set G : Vel → ℝ≥0∞ := fun u => gaussSum c (x + s • u)
  set bl := Metric.ball (0 : Vel) (2 * R)
  have hdim : ((Module.finrank ℝ Vel : ℕ) : ℝ) / 2 = 3 / 2 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num
  have hι : ∀ w : Vel, (0 : Vel) + (LinearIsometry.id : Vel →ₗᵢ[ℝ] Vel) w = w := fun w => by simp
  have hRp : 0 < R ^ (-(1 / 3 : ℝ)) := by positivity
  have hstep : ∫⁻ w : Vel, (shell R).indicator (fun u => ENNReal.ofReal (1 / R ^ 3) * G u) w ≤
      ENNReal.ofReal (1 / R ^ 3) * ∫⁻ w : Vel, bl.indicator G
        ((0 : Vel) + (LinearIsometry.id : Vel →ₗᵢ[ℝ] Vel) w) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w => ?_
    rw [hι]
    by_cases hw : w ∈ shell R
    · rw [indicator_of_mem hw, indicator_of_mem (shell_subset_ball R hw)]
    · rw [indicator_of_notMem hw]; exact bot_le
  refine hstep.trans ?_
  rcases le_or_gt a (R ^ (-(1 : ℝ))) with hsmall | hbig
  · have hKR : R ^ ((1 : ℝ) / 3) ≤ K t := rpow_le_K hR0 ht h1 hsmall
    calc _ ≤ ENNReal.ofReal (1 / R ^ 3) * ∫⁻ w : Vel, (ENNReal.ofReal Cθ *
          bl.indicator (fun _ => (1 : ℝ≥0∞))
            ((0 : Vel) + (LinearIsometry.id : Vel →ₗᵢ[ℝ] Vel) w)) := by
          gcongr with w
          by_cases hy : (0 : Vel) + (LinearIsometry.id : Vel →ₗᵢ[ℝ] Vel) w ∈ bl
          · rw [indicator_of_mem hy, indicator_of_mem hy, mul_one]
            exact gaussSum_le_quarter hc4 _
          · rw [indicator_of_notMem hy, indicator_of_notMem hy]; simp
      _ ≤ ENNReal.ofReal (1 / R ^ 3) * (ENNReal.ofReal Cθ *
          ENNReal.ofReal (Real.exp 1 * (4 * π * R ^ 2) ^ ((Module.finrank ℝ Vel : ℝ) / 2))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr; exact counting_lintegral_ball_le _ 0 hR0
      _ = ENNReal.ofReal C₀ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hdim]
          congr 1
          have : (4 * π * R ^ 2) ^ ((3 : ℝ) / 2) = (4 * π) ^ ((3 : ℝ) / 2) * R ^ 3 := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]; norm_num
          rw [this]; simp only [C₀]; field_simp
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have h3 : 1 ≤ K t * R ^ (-(1 / 3 : ℝ)) := by
            calc (1 : ℝ) = R ^ ((1 : ℝ) / 3) * R ^ (-(1 / 3 : ℝ)) := by
                  rw [← Real.rpow_add hR0]; norm_num
              _ ≤ _ := by gcongr
          have h0 : 0 ≤ K t * R ^ (-(1 / 3 : ℝ)) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left h3 hC₀.le, mul_nonneg hC₂.le h0]
  · have haR : 1 < a * R := by
      have := mul_lt_mul_of_pos_right hbig hR0
      rwa [Real.rpow_neg_one, inv_mul_cancel₀ hR0.ne'] at this
    have hs2 : s ^ 2 = a ^ 2 := (sq_abs s).symm
    have hm₂ : 1 / (4 * R ^ 2) ≤ c * s ^ 2 := by
      rw [hs2, hc_def, div_le_iff₀ (by positivity)]
      have : 1 ≤ (a * R) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hR43 (by positivity : (0 : ℝ) ≤ (a * R) ^ 2)]
    have hβ : 1 / (4 * R ^ 2) / (4 * s ^ 2) ≤ 1 := by
      rw [hs2, div_div, div_le_one (by positivity)]
      nlinarith
    calc _ ≤ ENNReal.ofReal (1 / R ^ 3) *
          (ENNReal.ofReal (Real.exp 1 * (2 * π / (c * s ^ 2)) ^ ((Module.finrank ℝ Vel : ℝ) / 2)) *
            gaussSum (1 / (4 * R ^ 2) / (4 * s ^ 2)) x) := by
          gcongr
          exact counting_lintegral_ball_gaussSum _ 0 x hR0 (by positivity) hs0 (by positivity)
            le_rfl hm₂
      _ ≤ ENNReal.ofReal (1 / R ^ 3) *
          (ENNReal.ofReal (Real.exp 1 * (2 * π / (c * s ^ 2)) ^ ((Module.finrank ℝ Vel : ℝ) / 2)) *
            ENNReal.ofReal (Real.exp 3 * (2 * π / (1 / (4 * R ^ 2) / (4 * s ^ 2))) ^
              ((3 : ℝ) / 2))) := by
          gcongr; exact gaussSum_le_small (by positivity) hβ x
      _ = ENNReal.ofReal (C₂ * R ^ (-(2 : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hdim,
            hs2]
          congr 1
          rw [← space_big_arith ha0 hR]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have h3 : R ^ (-(2 : ℝ)) ≤ K t * R ^ (-(1 / 3 : ℝ)) :=
            (Real.rpow_le_rpow_of_exponent_le hR (by norm_num)).trans
              (le_mul_of_one_le_left hRp.le hK1)
          have h0 : 0 ≤ K t * R ^ (-(1 / 3 : ℝ)) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left h3 hC₂.le, mul_nonneg hC₀.le h0]

private theorem P_integrable : Integrable P := by
  have hi : Integrable (fun w : Vel => (1 + ‖w‖ ^ 2) ^ (-(3 + δ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by norm_num [δ, Vel])
  refine hi.congr (ae_of_all _ fun w => ?_)
  change (1 + ‖w‖ ^ 2) ^ (-(3 + δ) / 2) = Real.sqrt (1 + ‖w‖ ^ 2) ^ (-(3 + δ))
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  ring_nf

/-- `eq:plane` (2.4), the density bound `ρ_W ≲ K`. -/
theorem density_estimate : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 2, t ≠ 1 → ∀ x : Vel,
    ∫⁻ w, ENNReal.ofReal (W t x w) ≤ ENNReal.ofReal (C * K t) := by
  set C₃ := Real.exp 1 * (4 * π) ^ ((3 : ℝ) / 2) * (Real.exp 3 * (8 * π) ^ ((3 : ℝ) / 2)) +
    Real.exp 1 * Real.exp 3 * (256 * π ^ 2) ^ ((3 : ℝ) / 2)
  have hC₃ : 0 < C₃ := by positivity
  set q : ℝ := (2 : ℝ) ^ (-(1 / 3 : ℝ))
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  set IP := ∫ w, P w
  have hIP : 0 ≤ IP := integral_nonneg fun w => (P_pos w).le
  refine ⟨C₃ * (1 - q)⁻¹ + IP + 1, by have := inv_pos.mpr (sub_pos.mpr hq1); positivity, ?_⟩
  intro t ht h1 x
  have hK1 : 1 ≤ K t := one_le_K ht h1
  set F : ℕ → Vel → ℝ≥0∞ := fun j => (shell ((2 : ℝ) ^ j)).indicator (fun u =>
    ENNReal.ofReal (1 / ((2 : ℝ) ^ j) ^ 3) *
      gaussSum (((2 : ℝ) ^ j) ^ ((4 : ℝ) / 3) / 4) (x + τ t • u))
  have hF : ∀ j, Measurable (F j) := fun j =>
    (measurable_const.mul ((gaussSum_measurable _).comp (by fun_prop))).indicator
      (shell_measurable _)
  have hPm : Measurable fun w => ENNReal.ofReal (P w) :=
    ENNReal.measurable_ofReal.comp P_continuous.measurable
  have hpt : ∀ w, ENNReal.ofReal (W t x w) ≤ (∑' j, F j w) + ENNReal.ofReal (P w) := by
    intro w
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (one_le_br w) (one_lt_two : (1 : ℝ) < 2)
    have hw : w ∈ shell ((2 : ℝ) ^ j) := ⟨hj1, by rw [pow_succ] at hj2; linarith⟩
    rw [W, ENNReal.ofReal_add (H_pos t x w).le (P_pos w).le]
    gcongr
    refine le_trans ?_ (le_tsum (f := fun j => F j w) j)
    simp only [F, indicator_of_mem hw]
    exact shell_H (by positivity) t x hw
  have hq : ∀ j : ℕ, ((2 : ℝ) ^ j) ^ (-(1 / 3 : ℝ)) = q ^ j := fun j => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_natCast]
  calc ∫⁻ w, ENNReal.ofReal (W t x w) ≤ ∫⁻ w, ((∑' j, F j w) + ENNReal.ofReal (P w)) :=
        lintegral_mono hpt
    _ = (∑' j, ∫⁻ w, F j w) + ENNReal.ofReal IP := by
        rw [lintegral_add_right _ hPm, lintegral_tsum fun j => (hF j).aemeasurable,
          ofReal_integral_eq_lintegral_ofReal P_integrable (ae_of_all _ fun w => (P_pos w).le)]
    _ ≤ (∑' j : ℕ, ENNReal.ofReal (C₃ * K t * q ^ j)) + ENNReal.ofReal IP := by
        gcongr with j
        rw [← hq j]
        exact shell_lintegral t ht h1 x (one_le_pow₀ one_le_two)
    _ = ENNReal.ofReal (C₃ * K t * (1 - q)⁻¹) + ENNReal.ofReal IP := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by have := K_nonneg t; positivity)
          ((summable_geometric_of_lt_one hq0 hq1).mul_left _), tsum_mul_left,
          tsum_geometric_of_lt_one hq0 hq1]
    _ ≤ _ := by
        have hinv : 0 < (1 - q)⁻¹ := inv_pos.mpr (sub_pos.mpr hq1)
        rw [← ENNReal.ofReal_add (by have := K_nonneg t; positivity) hIP]
        apply ENNReal.ofReal_le_ofReal
        nlinarith [mul_le_mul_of_nonneg_left hK1 hIP]

/-! ### The potential bound -/

private theorem inv_sq_measurable :
    Measurable fun z : Vel => ENNReal.ofReal (1 / ‖z‖ ^ 2) :=
  ENNReal.measurable_ofReal.comp (by fun_prop)

/-- Scaling of `∫_{|z|<r} |z|⁻² dz`. -/
private theorem lintegral_ball_inv_sq {r : ℝ} (hr : 0 < r) :
    ∫⁻ z : Vel, (Metric.ball (0 : Vel) r).indicator (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)) z =
      ENNReal.ofReal r *
        ∫⁻ z : Vel, (Metric.ball (0 : Vel) 1).indicator (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)) z := by
  set f : Vel → ℝ≥0∞ := (Metric.ball (0 : Vel) 1).indicator fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)
  have hf : Measurable f := inv_sq_measurable.indicator measurableSet_ball
  have hpt : ∀ z : Vel, (Metric.ball (0 : Vel) r).indicator
      (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)) z = ENNReal.ofReal (r⁻¹ ^ 2) * f (r⁻¹ • z) := by
    intro z
    have hn : ‖r⁻¹ • z‖ = r⁻¹ * ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    have hiff : z ∈ Metric.ball (0 : Vel) r ↔ r⁻¹ • z ∈ Metric.ball (0 : Vel) 1 := by
      rw [mem_ball_zero_iff, mem_ball_zero_iff, hn, inv_mul_lt_one₀ hr]
    by_cases hz : z ∈ Metric.ball (0 : Vel) r
    · simp only [f]
      rw [indicator_of_mem hz, indicator_of_mem (hiff.mp hz), ← ENNReal.ofReal_mul (by positivity),
        hn]
      congr 1
      rw [mul_pow, one_div, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity),
        one_mul]
    · simp only [f]
      rw [indicator_of_notMem hz, indicator_of_notMem (fun h => hz (hiff.mpr h)), mul_zero]
  have hmap := Measure.map_addHaar_smul (volume : Measure Vel) (inv_ne_zero hr.ne')
  have hscale : ∫⁻ z : Vel, f (r⁻¹ • z) = ENNReal.ofReal |((r⁻¹) ^ 3)⁻¹| * ∫⁻ z, f z := by
    rw [← lintegral_map hf (measurable_const_smul _), hmap, lintegral_smul_measure,
      finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hscale, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  simp only [inv_pow, inv_inv]
  rw [abs_of_pos (by positivity)]
  field_simp

private theorem lintegral_ball_one_inv_sq_lt_top :
    ∫⁻ z : Vel, (Metric.ball (0 : Vel) 1).indicator (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)) z
      < ∞ := by
  have hint : IntegrableOn (fun z : Vel => 1 / ‖z‖ ^ 2) (Metric.ball (0 : Vel) 1) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := 2)
      (by rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num)
      (by rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num)
      (ae_of_all _ fun z => le_of_eq ?_)
      (by fun_prop : Measurable fun z : Vel => 1 / ‖z‖ ^ 2).aestronglyMeasurable
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul, Real.rpow_neg (norm_nonneg _),
      one_div]
    norm_cast
  rw [lintegral_indicator measurableSet_ball]
  exact hint.lintegral_lt_top

private theorem bracket_add_ge {v z : Vel} (hz : ‖z‖ < bracket v / 2) :
    bracket v / 4 ≤ bracket (v + z) := by
  have hb := bracket_sq v
  have hb' := bracket_sq (v + z)
  have hpos : 0 ≤ bracket (v + z) := Real.sqrt_nonneg _
  have hv0 : 0 ≤ bracket v := Real.sqrt_nonneg _
  have hle : bracket v ≤ 1 + ‖v‖ := by
    have : bracket v ^ 2 ≤ (1 + ‖v‖) ^ 2 := by nlinarith [norm_nonneg v]
    nlinarith [norm_nonneg v]
  have htri : ‖v‖ - ‖z‖ ≤ ‖v + z‖ := by
    have := norm_sub_le (v + z) z
    simp only [add_sub_cancel_right] at this
    linarith
  apply le_of_pow_le_pow_left₀ two_ne_zero hpos
  rw [hb']
  rcases le_or_gt ‖v‖ 3 with hv | hv
  · nlinarith [norm_nonneg v, sq_nonneg ‖v + z‖]
  · have h1 : ‖v‖ / 3 ≤ ‖v + z‖ := by nlinarith
    have h2 : (‖v‖ / 3) ^ 2 ≤ ‖v + z‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith [norm_nonneg v]

/-- Near bound: `W(v+z) ≲ V⁻³` on `|z| < V/2`. -/
private theorem W_near : ∃ C : ℝ, 0 < C ∧ ∀ t x (v z : Vel), ‖z‖ < bracket v / 2 →
    W t x (v + z) ≤ C / bracket v ^ 3 := by
  obtain ⟨CH, hCH, hH⟩ := H_le
  refine ⟨64 * (CH + 1), by positivity, fun t x v z hz => ?_⟩
  have hge := bracket_add_ge hz
  set b := bracket (v + z)
  have hb1 : 1 ≤ b := one_le_br _
  have hV : 0 < bracket v := lt_of_lt_of_le one_pos (one_le_br v)
  have hP : P (v + z) ≤ 1 / b ^ 3 := by
    unfold P
    calc bracket (v + z) ^ (-(3 + δ)) ≤ bracket (v + z) ^ (-(3 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num [δ])
      _ = 1 / b ^ 3 := by rw [Real.rpow_neg (by positivity), one_div]; norm_cast
  have hW : W t x (v + z) ≤ (CH + 1) / b ^ 3 := by
    have := hH t x (v + z)
    have hB := B_le_br (v + z)
    unfold W
    calc H t x (v + z) + P (v + z) ≤ CH * (1 / b ^ 3) + 1 / b ^ 3 := by
          gcongr; exact this.trans (mul_le_mul_of_nonneg_left hB hCH.le)
      _ = _ := by ring
  refine hW.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : bracket v ^ 3 ≤ 64 * b ^ 3 := by
    have := pow_le_pow_left₀ (by positivity) hge 3
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ CH + 1)]

/-- `eq:plane` (2.4), the potential bound `∫ W(v+z)|z|⁻² dz ≲ K V⁻²`. -/
theorem potential_estimate : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 2, t ≠ 1 → ∀ x v : Vel,
    ∫⁻ z, ENNReal.ofReal (W t x (v + z) / ‖z‖ ^ 2) ≤
      ENNReal.ofReal (C * K t / bracket v ^ 2) := by
  obtain ⟨Cd, hCd, hd⟩ := density_estimate
  obtain ⟨Cw, hCw, hw⟩ := W_near
  set I₁ := (∫⁻ z : Vel, (Metric.ball (0 : Vel) 1).indicator
    (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)) z).toReal
  have hI₁ : 0 ≤ I₁ := ENNReal.toReal_nonneg
  have hI₁' : ENNReal.ofReal I₁ = ∫⁻ z : Vel, (Metric.ball (0 : Vel) 1).indicator
      (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)) z :=
    ENNReal.ofReal_toReal lintegral_ball_one_inv_sq_lt_top.ne
  refine ⟨4 * Cd + Cw * I₁ + 1, by positivity, ?_⟩
  intro t ht h1 x v
  have hK1 : 1 ≤ K t := one_le_K ht h1
  set V := bracket v
  have hV : 0 < V := lt_of_lt_of_le one_pos (one_le_br v)
  set bl := Metric.ball (0 : Vel) (V / 2)
  have hWc : Continuous fun z : Vel => W t x (v + z) :=
    W_continuous.comp (f := fun z : Vel => (t, x, v + z)) (by fun_prop)
  have hpt : ∀ z : Vel, ENNReal.ofReal (W t x (v + z) / ‖z‖ ^ 2) ≤
      ENNReal.ofReal (4 / V ^ 2) * ENNReal.ofReal (W t x (v + z)) +
        ENNReal.ofReal (Cw / V ^ 3) * bl.indicator (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)) z := by
    intro z
    have hW0 : 0 ≤ W t x (v + z) := (W_pos t x (v + z)).le
    by_cases hz : z ∈ bl
    · rw [indicator_of_mem hz]
      refine le_add_left ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mem_ball_zero_iff] at hz
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (hw t x v z hz) (by positivity)
    · rw [indicator_of_notMem hz, mul_zero, add_zero, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mem_ball_zero_iff, not_lt] at hz
      have hz2 : V ^ 2 / 4 ≤ ‖z‖ ^ 2 := by nlinarith
      have hz0 : 0 < ‖z‖ ^ 2 := by nlinarith
      rw [div_mul_eq_mul_div, mul_comm, div_le_div_iff₀ hz0 (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hz2 hW0]
  calc ∫⁻ z, ENNReal.ofReal (W t x (v + z) / ‖z‖ ^ 2)
      ≤ ∫⁻ z, (ENNReal.ofReal (4 / V ^ 2) * ENNReal.ofReal (W t x (v + z)) +
        ENNReal.ofReal (Cw / V ^ 3) * bl.indicator (fun z => ENNReal.ofReal (1 / ‖z‖ ^ 2)) z) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (4 / V ^ 2) * (∫⁻ w, ENNReal.ofReal (W t x w)) +
        ENNReal.ofReal (Cw / V ^ 3) * (ENNReal.ofReal (V / 2) * ENNReal.ofReal I₁) := by
        have hm : Measurable fun z : Vel =>
            ENNReal.ofReal (4 / V ^ 2) * ENNReal.ofReal (W t x (v + z)) :=
          measurable_const.mul (ENNReal.measurable_ofReal.comp hWc.measurable)
        rw [lintegral_add_left hm,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_ball_inv_sq (by positivity), hI₁',
          lintegral_add_left_eq_self (fun w => ENNReal.ofReal (W t x w)) v]
    _ ≤ ENNReal.ofReal (4 / V ^ 2) * ENNReal.ofReal (Cd * K t) +
        ENNReal.ofReal (Cw / V ^ 3) * (ENNReal.ofReal (V / 2) * ENNReal.ofReal I₁) := by
        gcongr; exact hd t ht h1 x
    _ = ENNReal.ofReal (4 * Cd * K t / V ^ 2 + Cw * I₁ / 2 / V ^ 2) := by
        have hK0 := K_nonneg t
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
        congr 1; field_simp
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hK0 := K_nonneg t
        rw [← add_div, div_le_div_iff_of_pos_right (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hK1 (by positivity : (0 : ℝ) ≤ Cw * I₁ + 1),
          mul_nonneg hCw.le hI₁]

end BoltzmannBlowup.Torus
