module

public import BoltzmannBlowup.Torus.Construction.Counting
public import BoltzmannBlowup.Collision.RadialFrame

/-!
# The plane estimate after time two

For `t ≥ 2` we have `|τ| ≥ 1`, and the plane estimate `eq:plane` (2.4) holds
with `K` replaced by a constant (`localPlane_plane_late`), as used in §5.1
(`sec:global`). After the substitution `y ↦ x + τ y` the shell meets the plane
in a disc of radius `≈ R|τ|`, and only the lattice points within distance
`O(1)` of the image plane contribute, as in the counting `eq:count` (2.3). We
count them with an anisotropic Gaussian: a lattice Gaussian sum
`∑ₖ exp(-(β|y-k|² + ⟨n,y-k⟩²/8))` with a unit normal `n` is compared with the
integral over `ℝ³` (`localPlane_aniso_sum`), computed in cylindrical
coordinates around `n` (`localPlane_lintegral_aniso`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-! ### An anisotropic Gaussian integral -/

/-- `∫ exp(-(b|z|² + g⟨n,z⟩²)) dz ≤ (π/b) (π/g)^{1/2}` for a unit vector `n`. -/
private theorem localPlane_lintegral_aniso {n : Vel} (hn : ‖n‖ = 1) {b g : ℝ} (hb : 0 < b) (hg : 0 < g) :
    ∫⁻ z : Vel, ENNReal.ofReal (Real.exp (-(b * ‖z‖ ^ 2 + g * ⟪n, z⟫ ^ 2))) ≤
      ENNReal.ofReal (π * (1 / b) * (π / g) ^ ((1 : ℝ) / 2)) := by
  have hm : Measurable (Function.uncurry fun (x q : ℝ) =>
      ENNReal.ofReal (Real.exp (-(b * q + g * x ^ 2)))) :=
    ENNReal.measurable_ofReal.comp
      (by fun_prop : Measurable fun p : ℝ × ℝ => Real.exp (-(b * p.2 + g * p.1 ^ 2)))
  have hax := lintegral_axial hn hm
  rw [hax]
  set c₁ := ENNReal.ofReal ((π / g) ^ ((1 : ℝ) / 2))
  have hgauss : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(g * x ^ 2))) = c₁ := by
    have := counting_lintegral_gauss (E := ℝ) hg 0
    simp only [sub_zero, Real.norm_eq_abs, sq_abs, Module.finrank_self, Nat.cast_one] at this
    exact this
  have hinner : ∀ q : ℝ, ∫⁻ x in Ioo (-Real.sqrt q) (Real.sqrt q),
      ENNReal.ofReal (Real.exp (-(b * q + g * x ^ 2))) ≤
      (Ioi (0 : ℝ)).indicator (fun q => ENNReal.ofReal (Real.exp ((-b) * q)) * c₁) q := by
    intro q
    by_cases hq : 0 < q
    · rw [indicator_of_mem (show q ∈ Ioi (0 : ℝ) from hq)]
      calc _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(b * q + g * x ^ 2))) :=
            setLIntegral_le_lintegral _ _
        _ = ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp ((-b) * q)) *
              ENNReal.ofReal (Real.exp (-(g * x ^ 2))) := by
            congr 1; funext x
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            ring_nf
        _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hgauss]
    · have hs : Real.sqrt q = 0 := Real.sqrt_eq_zero'.mpr (not_lt.mp hq)
      rw [hs, neg_zero, Ioo_self, Measure.restrict_empty, lintegral_zero_measure]
      exact bot_le
  have hexp : ∫⁻ q in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp ((-b) * q)) =
      ENNReal.ofReal (1 / b) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by linarith) 0)
      (ae_of_all _ fun _ => (Real.exp_pos _).le), integral_exp_mul_Ioi (by linarith)]
    congr 1
    simp only [mul_zero, Real.exp_zero]
    field_simp
  calc _ ≤ ENNReal.ofReal π * ∫⁻ q : ℝ,
        (Ioi (0 : ℝ)).indicator (fun q => ENNReal.ofReal (Real.exp ((-b) * q)) * c₁) q := by
        gcongr with q; exact hinner q
    _ = ENNReal.ofReal π * (ENNReal.ofReal (1 / b) * c₁) := by
        rw [lintegral_indicator measurableSet_Ioi, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          hexp]
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_assoc]

/-! ### Tiling by unit cells -/

private theorem cell_measurable' : MeasurableSet cell := by
  have : cell = ⋂ i : Fin 3, (fun x : Vel => x i) ⁻¹' Ico 0 1 := by ext x; simp [cell]
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (by fun_prop)

private theorem volume_cell' : volume cell = 1 := by
  have hc : cell = (WithLp.ofLp : Vel → (Fin 3 → ℝ)) ⁻¹' (Set.pi univ fun _ => Ico (0 : ℝ) 1) := by
    ext x; simp [cell]
  rw [hc, (PiLp.volume_preserving_ofLp (ι := Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp

private theorem tile_sum' (z : Vel) :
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

/-- Tiling: a lattice sum is bounded by the integral of a majorant on the unit cells. -/
private theorem localPlane_tile {F : Lattice → ℝ≥0∞} {G : Vel → ℝ≥0∞} (hG : Measurable G)
    (h : ∀ (k : Lattice) (z : Vel), z - lat k ∈ cell → F k ≤ G z) :
    ∑' k : Lattice, F k ≤ ∫⁻ z : Vel, G z := by
  have hind : ∀ k : Lattice, ∫⁻ z : Vel, cell.indicator (fun _ => (1 : ℝ≥0∞)) (z - lat k) = 1 := by
    intro k
    rw [lintegral_sub_right_eq_self (fun z => cell.indicator (fun _ => (1 : ℝ≥0∞)) z) (lat k),
      lintegral_indicator_const cell_measurable', one_mul, volume_cell']
  have hmeas : ∀ k : Lattice, AEMeasurable (fun z : Vel => cell.indicator (fun _ => (1 : ℝ≥0∞))
      (z - lat k) * G z) := fun k =>
    (((measurable_const.indicator cell_measurable').comp (measurable_id.sub_const _)).mul
      hG).aemeasurable
  calc ∑' k : Lattice, F k = ∑' k : Lattice, ∫⁻ z : Vel, cell.indicator (fun _ => (1 : ℝ≥0∞))
        (z - lat k) * F k := by
        congr 1; funext k
        have hmI : Measurable fun z : Vel => cell.indicator (fun _ => (1 : ℝ≥0∞)) (z - lat k) :=
          (measurable_const.indicator cell_measurable').comp (measurable_id.sub_const _)
        rw [lintegral_mul_const _ hmI, hind, one_mul]
    _ ≤ ∑' k : Lattice, ∫⁻ z : Vel, cell.indicator (fun _ => (1 : ℝ≥0∞)) (z - lat k) * G z := by
        refine tsum_le_tsum fun k => lintegral_mono fun z => ?_
        by_cases hz : z - lat k ∈ cell
        · simp only [indicator_of_mem hz, one_mul]
          exact h k z hz
        · simp [indicator_of_notMem hz]
    _ = ∫⁻ z : Vel, ∑' k : Lattice, cell.indicator (fun _ => (1 : ℝ≥0∞)) (z - lat k) * G z :=
        (lintegral_tsum hmeas).symm
    _ = ∫⁻ z : Vel, G z := by
        congr 1; funext z
        rw [ENNReal.tsum_mul_right, tile_sum', one_mul]

private theorem inner_sq_le {n : Vel} (hn : ‖n‖ = 1) (v : Vel) : ⟪n, v⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
  have h := abs_real_inner_le_norm n v
  rw [hn, one_mul] at h
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- Anisotropic lattice Gaussian sums: for `0 < β ≤ 1/8` and a unit vector `n`,
`∑ₖ exp(-(β|y-k|² + ⟨n,y-k⟩²/8)) ≤ e³ π (2/β) (16π)^{1/2}`. -/
theorem localPlane_aniso_sum {n : Vel} (hn : ‖n‖ = 1) {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1 / 8)
    (y : Vel) :
    ∑' k : Lattice, ENNReal.ofReal
        (Real.exp (-(β * ‖y - lat k‖ ^ 2 + 1 / 8 * ⟪n, y - lat k⟫ ^ 2))) ≤
      ENNReal.ofReal (Real.exp 3 * (π * (2 / β) * (16 * π) ^ ((1 : ℝ) / 2))) := by
  set G : Vel → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp 3) *
    ENNReal.ofReal (Real.exp (-(β / 2 * ‖z - y‖ ^ 2 + 1 / 16 * ⟪n, z - y⟫ ^ 2)))
  have hG : Measurable G :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp (by fun_prop))
  have hpt : ∀ (k : Lattice) (z : Vel), z - lat k ∈ cell →
      ENNReal.ofReal (Real.exp (-(β * ‖y - lat k‖ ^ 2 + 1 / 8 * ⟪n, y - lat k⟫ ^ 2))) ≤ G z := by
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
    have hin : ⟪n, z - y⟫ = ⟪n, z - lat k⟫ - ⟪n, y - lat k⟫ := by
      rw [← inner_sub_right]; congr 1; abel
    have hn3 : ⟪n, z - lat k⟫ ^ 2 ≤ 3 := (inner_sq_le hn _).trans h3
    have hD : ⟪n, z - y⟫ ^ 2 ≤ 2 * ⟪n, y - lat k⟫ ^ 2 + 6 := by
      rw [hin]; nlinarith [sq_nonneg (⟪n, z - lat k⟫ + ⟪n, y - lat k⟫)]
    simp only [G]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    nlinarith [mul_le_mul_of_nonneg_left hC hβ.le]
  refine (localPlane_tile hG hpt).trans ?_
  simp only [G]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_sub_right_eq_self (fun z => ENNReal.ofReal
      (Real.exp (-(β / 2 * ‖z‖ ^ 2 + 1 / 16 * ⟪n, z⟫ ^ 2)))) y]
  calc _ ≤ ENNReal.ofReal (Real.exp 3) *
        ENNReal.ofReal (π * (1 / (β / 2)) * (π / (1 / 16)) ^ ((1 : ℝ) / 2)) := by
        gcongr; exact localPlane_lintegral_aniso hn (by positivity) (by norm_num)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 3
        · field_simp
        · congr 1; field_simp

/-- Pythagoras across a unit normal: `|v + λn|² - ⟨n, v + λn⟩² = |v|² - ⟨n,v⟩²`. -/
private theorem tangential_shift {n : Vel} (hn : ‖n‖ = 1) (v : Vel) (l : ℝ) :
    ‖v + l • n‖ ^ 2 - ⟪n, v + l • n⟫ ^ 2 = ‖v‖ ^ 2 - ⟪n, v⟫ ^ 2 := by
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  rw [norm_add_sq_real, inner_add_right, inner_smul_right, inner_smul_right, hnn, norm_smul,
    Real.norm_eq_abs, hn, real_inner_comm v n, mul_one, mul_one, sq_abs]
  ring

/-- Product of two Gaussians on a plane with unit normal `n`, keeping the normal decay
of the narrow one. -/
theorem localPlane_two_gauss (S : Submodule ℝ Vel) (hS : Module.finrank ℝ S = 2) {n : Vel}
    (hn : ‖n‖ = 1) (hnS : ∀ y ∈ S, ⟪n, y⟫ = 0) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (A B : Vel) :
    ∫⁻ y : S, ENNReal.ofReal (Real.exp (-(a * ‖(y : Vel) - A‖ ^ 2)) *
        Real.exp (-(b * ‖(y : Vel) - B‖ ^ 2))) ≤
      ENNReal.ofReal (2 * π / b *
        Real.exp (-(a / 4 * (‖A - B‖ ^ 2 - ⟪n, A - B⟫ ^ 2) + b * ⟪n, B⟫ ^ 2))) := by
  have hb : 0 < b := ha.trans_le hab
  set B' := B - ⟪n, B⟫ • n with hB'
  have hpt : ∀ y : S, ‖(y : Vel) - B‖ ^ 2 = ‖(y : Vel) - B'‖ ^ 2 + ⟪n, B⟫ ^ 2 := by
    intro y
    have h0 := hnS y y.2
    have := tangential_shift hn ((y : Vel) - B) (⟪n, B⟫)
    have he : (y : Vel) - B + ⟪n, B⟫ • n = (y : Vel) - B' := by rw [hB']; abel
    rw [he] at this
    have hi : ⟪n, (y : Vel) - B'⟫ = 0 := by
      rw [hB', inner_sub_right, inner_sub_right, inner_smul_right, h0,
        real_inner_self_eq_norm_sq, hn]; ring
    rw [hi, inner_sub_right, h0] at this
    linarith
  set ι := S.subtypeₗᵢ
  have hdim : ((Module.finrank ℝ S : ℕ) : ℝ) / 2 = 1 := by rw [hS]; norm_num
  calc _ = ∫⁻ y : S, ENNReal.ofReal (Real.exp (-(b * ⟪n, B⟫ ^ 2))) *
        ENNReal.ofReal (Real.exp (-(a * ‖ι y - A‖ ^ 2)) * Real.exp (-(b * ‖ι y - B'‖ ^ 2))) := by
        congr 1; funext y
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        change _ = _ * (Real.exp (-(a * ‖(y : Vel) - A‖ ^ 2)) *
          Real.exp (-(b * ‖(y : Vel) - B'‖ ^ 2)))
        rw [hpt y, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
    _ ≤ ENNReal.ofReal (Real.exp (-(b * ⟪n, B⟫ ^ 2))) *
        (ENNReal.ofReal (Real.exp (-(a / 4 * ‖A - B'‖ ^ 2))) *
          ENNReal.ofReal ((2 * π / b) ^ ((Module.finrank ℝ S : ℝ) / 2))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact counting_lintegral_two_gauss ι hb ha.le le_rfl hab A B'
    _ ≤ _ := by
        rw [hdim, Real.rpow_one, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsh : ‖A - B'‖ ^ 2 - ⟪n, A - B'⟫ ^ 2 = ‖A - B‖ ^ 2 - ⟪n, A - B⟫ ^ 2 := by
          have := tangential_shift hn (A - B) (⟪n, B⟫)
          rwa [show A - B + ⟪n, B⟫ • n = A - B' by rw [hB']; abel] at this
        have hle : Real.exp (-(a / 4 * ‖A - B'‖ ^ 2)) ≤
            Real.exp (-(a / 4 * (‖A - B‖ ^ 2 - ⟪n, A - B⟫ ^ 2))) := by
          refine Real.exp_le_exp.mpr ?_
          rw [← hsh]
          nlinarith [sq_nonneg ⟪n, A - B'⟫]
        rw [show -(a / 4 * (‖A - B‖ ^ 2 - ⟪n, A - B⟫ ^ 2) + b * ⟪n, B⟫ ^ 2) =
          -(b * ⟪n, B⟫ ^ 2) + -(a / 4 * (‖A - B‖ ^ 2 - ⟪n, A - B⟫ ^ 2)) by ring, Real.exp_add]
        have h1 := Real.exp_pos (-(b * ⟪n, B⟫ ^ 2))
        have h2 : 0 < 2 * π / b := by positivity
        calc Real.exp (-(b * ⟪n, B⟫ ^ 2)) * (Real.exp (-(a / 4 * ‖A - B'‖ ^ 2)) * (2 * π / b))
            ≤ Real.exp (-(b * ⟪n, B⟫ ^ 2)) *
              (Real.exp (-(a / 4 * (‖A - B‖ ^ 2 - ⟪n, A - B⟫ ^ 2))) * (2 * π / b)) := by gcongr
          _ = _ := by ring

/-! ### Pointwise bounds on shells -/

private theorem one_le_br_p (u : Vel) : 1 ≤ bracket u :=
  Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖u‖])

private theorem one_le_log_br_p (u : Vel) : 1 ≤ Real.log (Real.exp 1 + bracket u) := by
  have := one_le_br_p u
  rw [Real.le_log_iff_exp_le (by positivity)]
  linarith

private theorem B_le_br_p (u : Vel) : B u ≤ 1 / bracket u ^ 3 := by
  have hb := one_le_br_p u
  have hdeg : degree κ = ((3 : ℕ) : ℝ) := by simp [degree, κ, Kernel.constant]
  unfold B profile
  rw [hdeg, Real.rpow_natCast]
  apply one_div_le_one_div_of_le (by positivity)
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (one_le_log_br_p u) (by norm_num))

private theorem br_le_D_p (u : Vel) : bracket u ^ ((2 : ℝ) / 3) ≤ D u := by
  have hw : widthExponent κ = 2 / 3 := by simp [widthExponent, κ, Kernel.constant]
  unfold D width
  rw [hw]
  exact le_mul_of_one_le_right (by have := one_le_br_p u; positivity)
    (Real.one_le_rpow (one_le_log_br_p u) (by norm_num))

private theorem shell_W_p {R : ℝ} (hR : 0 < R) (t : ℝ) (x : Vel) {u : Vel} (hu : u ∈ shell R) :
    ENNReal.ofReal (W t x u) ≤
      ENNReal.ofReal (1 / R ^ 3) * gaussSum (R ^ ((4 : ℝ) / 3) / 4) (x + τ t • u) +
        ENNReal.ofReal (R ^ (-(3 + δ))) := by
  have hB : B u ≤ 1 / R ^ 3 := (B_le_br_p u).trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ hR.le hu.1 3))
  have hD : R ^ ((4 : ℝ) / 3) / 4 ≤ D u ^ 2 / 4 := by
    have h1 : R ^ ((2 : ℝ) / 3) ≤ D u :=
      (Real.rpow_le_rpow hR.le hu.1 (by norm_num)).trans (br_le_D_p u)
    have h2 : R ^ ((4 : ℝ) / 3) = (R ^ ((2 : ℝ) / 3)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]; norm_num
    rw [h2]
    gcongr
  have hP : P u ≤ R ^ (-(3 + δ)) := Real.rpow_le_rpow_of_nonpos hR hu.1 (by norm_num [δ])
  rw [W, ENNReal.ofReal_add (H_pos t x u).le (P_pos u).le]
  refine add_le_add ?_ (ENNReal.ofReal_le_ofReal hP)
  rw [H_eq_theta, ENNReal.ofReal_mul (B_pos u).le, ofReal_theta (D_sq_div_pos u)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hB) (gaussSum_anti hD _)

/-! ### The plane estimate after time two -/

private theorem late_arith {s R : ℝ} (hs : 1 ≤ s ^ 2) (hR : 1 ≤ R) :
    1 / R ^ 3 * (Real.exp 1 * (2 * π / (R ^ ((4 : ℝ) / 3) / 4 * s ^ 2) *
      (Real.exp 3 * (π * (2 / (1 / (4 * R ^ 2) / (4 * s ^ 2))) * (16 * π) ^ ((1 : ℝ) / 2))))) ≤
      256 * π ^ 2 * Real.exp 1 * Real.exp 3 * (16 * π) ^ ((1 : ℝ) / 2) * R ^ (-(1 + δ)) := by
  have hR0 : 0 < R := by linarith
  have hs0 : 0 < s ^ 2 := by linarith
  have hsne : s ≠ 0 := by rintro rfl; norm_num at hs0
  have h43 : 0 < R ^ ((4 : ℝ) / 3) := by positivity
  set CL := 256 * π ^ 2 * Real.exp 1 * Real.exp 3 * (16 * π) ^ ((1 : ℝ) / 2)
  have hCL : 0 < CL := by positivity
  have heq : 1 / R ^ 3 * (Real.exp 1 * (2 * π / (R ^ ((4 : ℝ) / 3) / 4 * s ^ 2) *
      (Real.exp 3 * (π * (2 / (1 / (4 * R ^ 2) / (4 * s ^ 2))) * (16 * π) ^ ((1 : ℝ) / 2))))) =
      CL * (R ^ (-(4 / 3 : ℝ)) * R ^ (-(1 : ℝ))) := by
    rw [Real.rpow_neg hR0.le, Real.rpow_neg hR0.le, Real.rpow_one]
    simp only [CL]
    field_simp
    ring
  rw [heq]
  refine mul_le_mul_of_nonneg_left ?_ hCL.le
  rw [← Real.rpow_add hR0]
  exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num [δ])

/-- (2.4) for `t ≥ 2`, with `K` replaced by a constant. -/
theorem localPlane_plane_late : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t → ∀ (x p : Vel) (R : ℝ), 1 ≤ R →
    ∀ S : Submodule ℝ Vel, Module.finrank ℝ S = 2 →
      ∫⁻ y : S, (shell R).indicator (fun u => ENNReal.ofReal (W t x u)) (p + y) ≤
        ENNReal.ofReal (C * R ^ (-(1 + δ))) := by
  set CL := 256 * π ^ 2 * Real.exp 1 * Real.exp 3 * (16 * π) ^ ((1 : ℝ) / 2)
  have hCL : 0 < CL := by positivity
  refine ⟨CL + 4 * π * Real.exp 1, by positivity, ?_⟩
  intro t ht x p R hR S hS
  have hR0 : 0 < R := by linarith
  set s := τ t with hs_def
  have hs1 : 1 ≤ s ^ 2 := by
    have : s ≤ -1 := by simp only [hs_def, τ]; linarith
    nlinarith
  have hs0 : s ≠ 0 := by rintro h; rw [h] at hs1; norm_num at hs1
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
            exact shell_W_p hR0 t x hy
          · rw [indicator_of_notMem hy]; exact bot_le
      _ = _ := by
          have hm : Measurable fun y : S => ENNReal.ofReal (1 / R ^ 3) * bl.indicator G (p + ι y) :=
            measurable_const.mul ((hG.indicator measurableSet_ball).comp (by fun_prop))
          rw [lintegral_add_left hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- the radial part
  have hP : ENNReal.ofReal (R ^ (-(3 + δ))) *
      (∫⁻ y : S, bl.indicator (fun _ => (1 : ℝ≥0∞)) (p + ι y)) ≤
      ENNReal.ofReal (4 * π * Real.exp 1 * R ^ (-(1 + δ))) := by
    calc _ ≤ ENNReal.ofReal (R ^ (-(3 + δ))) *
          ENNReal.ofReal (Real.exp 1 * (4 * π * R ^ 2) ^ ((Module.finrank ℝ S : ℝ) / 2)) := by
          gcongr; exact counting_lintegral_ball_le ι p hR0
      _ = ENNReal.ofReal (4 * π * Real.exp 1 * R ^ (-(1 + δ))) := by
          rw [← ENNReal.ofReal_mul (by positivity), hdim, Real.rpow_one]
          congr 1
          have : R ^ (-(1 + δ)) = R ^ (-(3 + δ)) * R ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hR0]; congr 1; push_cast; ring
          rw [this]; ring
  -- a unit normal of the plane
  have hfin : Module.finrank ℝ Sᗮ = 1 := by
    have := S.finrank_add_finrank_orthogonal
    rw [hS, finrank_euclideanSpace, Fintype.card_fin] at this
    omega
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ Sᗮ, v ≠ 0 :=
    (Submodule.ne_bot_iff _).mp fun h => by rw [h, finrank_bot] at hfin; exact zero_ne_one hfin
  set n : Vel := (‖v‖⁻¹ : ℝ) • v
  have hn : ‖n‖ = 1 := norm_smul_inv_norm hv0
  have hnS : ∀ y ∈ S, ⟪n, y⟫ = 0 := fun y hy => by
    simp only [n, inner_smul_left, Submodule.inner_left_of_mem_orthogonal hy hv, mul_zero]
  -- the lattice part
  set a := 1 / (4 * R ^ 2) with ha_def
  have ha : 0 < a := by positivity
  have ha4 : a ≤ 1 / 4 := by
    rw [ha_def]; apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have hab : a ≤ c * s ^ 2 := by nlinarith
  set Bk : Lattice → Vel := fun k => s⁻¹ • (lat k - x - s • p)
  have hvec : ∀ (k : Lattice) (y : S), x + s • (p + ι y) - lat k = s • (ι y - Bk k) := by
    intro k y
    simp only [Bk, smul_sub, smul_inv_smul₀ hs0, smul_add]
    abel
  have hnorm : ∀ (k : Lattice) (y : S),
      c * ‖x + s • (p + ι y) - lat k‖ ^ 2 = c * s ^ 2 * ‖ι y - Bk k‖ ^ 2 := by
    intro k y
    rw [hvec, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  set β := a / (4 * s ^ 2) with hβ_def
  have hβ : 0 < β := by positivity
  have hβ1 : β ≤ 1 / 16 := by
    rw [hβ_def, div_le_iff₀ (by positivity)]; nlinarith
  set q : Vel := x + (s * ⟪n, p⟫) • n
  have hexp : ∀ k : Lattice, β * ‖q - lat k‖ ^ 2 + 1 / 8 * ⟪n, q - lat k⟫ ^ 2 ≤
      a / 4 * (‖-p - Bk k‖ ^ 2 - ⟪n, -p - Bk k⟫ ^ 2) + c * s ^ 2 * ⟪n, Bk k⟫ ^ 2 := by
    intro k
    set u := x - lat k
    have h1 : -p - Bk k = s⁻¹ • u := by
      simp only [Bk, u, smul_sub, smul_smul, inv_mul_cancel₀ hs0, one_smul]
      abel
    have h2 : Bk k = -p - s⁻¹ • u := by rw [← h1]; abel
    have h3 : q - lat k = u + (s * ⟪n, p⟫) • n := by simp only [q, u]; abel
    have h4 := tangential_shift hn u (s * ⟪n, p⟫)
    rw [← h3] at h4
    have h5 : ⟪n, q - lat k⟫ = ⟪n, u⟫ + s * ⟪n, p⟫ := by
      rw [h3, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]; ring
    have h6 : ‖-p - Bk k‖ ^ 2 - ⟪n, -p - Bk k⟫ ^ 2 = (s⁻¹) ^ 2 * (‖u‖ ^ 2 - ⟪n, u⟫ ^ 2) := by
      rw [h1, norm_smul, inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]; ring
    have h7 : s ^ 2 * ⟪n, Bk k⟫ ^ 2 = (⟪n, u⟫ + s * ⟪n, p⟫) ^ 2 := by
      rw [h2, inner_sub_right, inner_neg_right, inner_smul_right]
      field_simp
      ring
    have h8 : a / 4 * ((s⁻¹) ^ 2 * (‖u‖ ^ 2 - ⟪n, u⟫ ^ 2)) = β * (‖u‖ ^ 2 - ⟪n, u⟫ ^ 2) := by
      rw [hβ_def]; field_simp
    rw [h6, h8, mul_assoc, h7, ← h5]
    have h9 : ‖q - lat k‖ ^ 2 = (‖u‖ ^ 2 - ⟪n, u⟫ ^ 2) + ⟪n, q - lat k⟫ ^ 2 := by linarith
    rw [h9]
    nlinarith [sq_nonneg ⟪n, q - lat k⟫]
  set F : Lattice → S → ℝ≥0∞ := fun k y => ENNReal.ofReal
    (Real.exp (-(a * ‖(y : Vel) - (-p)‖ ^ 2)) * Real.exp (-(c * s ^ 2 * ‖(y : Vel) - Bk k‖ ^ 2)))
  have hF : ∀ k, AEMeasurable (F k) := fun k =>
    (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable
  have hlat : ∫⁻ y : S, bl.indicator G (p + ι y) ≤ ENNReal.ofReal (Real.exp 1) *
      (ENNReal.ofReal (2 * π / (c * s ^ 2)) *
        ENNReal.ofReal (Real.exp 3 * (π * (2 / β) * (16 * π) ^ ((1 : ℝ) / 2)))) := by
    calc _ ≤ ∫⁻ y : S, ENNReal.ofReal (Real.exp 1) * ∑' k : Lattice, F k y := by
          refine lintegral_mono fun y => ?_
          by_cases hy : p + ι y ∈ bl
          · rw [indicator_of_mem hy]
            rw [mem_ball_zero_iff] at hy
            have h1 : 1 ≤ Real.exp 1 * Real.exp (-(1 / (4 * R ^ 2) * ‖p + ι y‖ ^ 2)) := by
              rw [← Real.exp_add]
              have h1 : ‖p + ι y‖ ^ 2 < (2 * R) ^ 2 :=
                pow_lt_pow_left₀ hy (norm_nonneg _) two_ne_zero
              have h2 : 1 / (4 * R ^ 2) * ‖p + ι y‖ ^ 2 ≤ 1 := by
                rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; nlinarith
              exact Real.one_le_exp_iff.mpr (by linarith)
            calc G (p + ι y)
                ≤ ENNReal.ofReal (Real.exp 1 * Real.exp (-(1 / (4 * R ^ 2) * ‖p + ι y‖ ^ 2))) *
                    G (p + ι y) := by
                  conv_lhs => rw [← one_mul (G _)]
                  gcongr
                  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1
              _ = _ := by
                  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
                  simp only [G, gaussSum]
                  rw [← ENNReal.tsum_mul_left]
                  congr 2; funext k
                  simp only [F]
                  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hnorm, sub_neg_eq_add,
                    add_comm p (ι y)]
                  rfl
          · simp [indicator_of_notMem hy]
      _ = ENNReal.ofReal (Real.exp 1) * ∑' k : Lattice, ∫⁻ y : S, F k y := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum hF]
      _ ≤ ENNReal.ofReal (Real.exp 1) * ∑' k : Lattice, ENNReal.ofReal (2 * π / (c * s ^ 2)) *
          ENNReal.ofReal (Real.exp (-(β * ‖q - lat k‖ ^ 2 + 1 / 8 * ⟪n, q - lat k⟫ ^ 2))) := by
          gcongr with k
          refine (localPlane_two_gauss S hS hn hnS ha hab (-p) (Bk k)).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr ?_) (by positivity))
          linarith [hexp k]
      _ = ENNReal.ofReal (Real.exp 1) * (ENNReal.ofReal (2 * π / (c * s ^ 2)) *
          ∑' k : Lattice, ENNReal.ofReal
            (Real.exp (-(β * ‖q - lat k‖ ^ 2 + 1 / 8 * ⟪n, q - lat k⟫ ^ 2)))) := by
          rw [ENNReal.tsum_mul_left]
      _ ≤ _ := by
          gcongr
          exact localPlane_aniso_sum hn hβ (by linarith) q
  have hH : ENNReal.ofReal (1 / R ^ 3) * (∫⁻ y : S, bl.indicator G (p + ι y)) ≤
      ENNReal.ofReal (CL * R ^ (-(1 + δ))) := by
    refine le_trans (mul_le_mul' le_rfl hlat) ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := late_arith hs1 hR
    rw [hc_def, hβ_def, ha_def]
    convert this using 2
  calc _ ≤ _ := hstep
    _ ≤ _ := add_le_add hH hP
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end BoltzmannBlowup.Torus
