module

public import BoltzmannBlowup.Torus.Fourier.Variables
public import BoltzmannBlowup.Data.IntegralTest

/-!
# Lattice sums for the `H^{s*}` threshold (§4.4, `eq:sequences`)

Lemmas for `lattice_sums_sobolev` (`Torus/Fourier/Sobolev.lean`). A non-negative
lattice sequence dominated on the unit cells `k + [0,1)³` by an integrable
function is summable (`fourierSigned_summable_of_cell_le`). With
`integrable_critical_log` this gives the summability of
`n_k^{-3} L_k^{-b}` for `b > 1` (`fourierSigned_summable_critical`), and the
sequences `(n_k²)^{s*} e_k² = n_k^{-3} L_k^{-129/80}` and
`b_k² = n_k^{-6} L_k^{-9/5}` are of this form.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Torus

private theorem fourierSigned_cell_measurable : MeasurableSet cell := by
  have : cell = ⋂ i : Fin 3, (fun x : Vel => x i) ⁻¹' Ico 0 1 := by ext x; simp [cell]
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (by fun_prop)

private theorem fourierSigned_volume_cell : volume cell = 1 := by
  have hc : cell = (WithLp.ofLp : Vel → (Fin 3 → ℝ)) ⁻¹' (Set.pi univ fun _ => Ico (0 : ℝ) 1) := by
    ext x; simp [cell]
  rw [hc, (PiLp.volume_preserving_ofLp (ι := Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp

private theorem fourierSigned_tile_sum (z : Vel) :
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

/-- Comparison of a lattice sum with an integral over the unit cells. -/
private theorem fourierSigned_summable_of_cell_le {f : Lattice → ℝ} {G : Vel → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hG : Integrable G) (hle : ∀ k z, z - lat k ∈ cell → f k ≤ G z) : Summable f := by
  have hind : ∀ k : Lattice,
      ∫⁻ z : Vel, cell.indicator (fun _ => (1 : ℝ≥0∞)) (z - lat k) = 1 := by
    intro k
    rw [lintegral_sub_right_eq_self (fun z => cell.indicator (fun _ => (1 : ℝ≥0∞)) z) (lat k),
      lintegral_indicator_const fourierSigned_cell_measurable, one_mul, fourierSigned_volume_cell]
  have hGm : AEMeasurable (fun z => ENNReal.ofReal (G z)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hG.aestronglyMeasurable.aemeasurable
  have hsum : ∑' k, ENNReal.ofReal (f k) ≤ ∫⁻ z, ENNReal.ofReal (G z) := by
    calc ∑' k, ENNReal.ofReal (f k)
        = ∑' k : Lattice, ∫⁻ z : Vel, cell.indicator (fun _ => (1 : ℝ≥0∞)) (z - lat k) *
            ENNReal.ofReal (f k) := by
          congr 1; funext k
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hind, one_mul]
      _ ≤ ∑' k : Lattice, ∫⁻ z : Vel, cell.indicator (fun _ => (1 : ℝ≥0∞)) (z - lat k) *
            ENNReal.ofReal (G z) := by
          refine tsum_le_tsum fun k => lintegral_mono fun z => ?_
          by_cases hz : z - lat k ∈ cell
          · simp only [indicator_of_mem hz, one_mul]
            exact ENNReal.ofReal_le_ofReal (hle k z hz)
          · simp only [indicator_of_notMem hz, zero_mul, le_refl]
      _ = ∫⁻ z, ∑' k : Lattice, cell.indicator (fun _ => (1 : ℝ≥0∞)) (z - lat k) *
            ENNReal.ofReal (G z) := by
          exact (lintegral_tsum (f := fun (k : Lattice) (z : Vel) =>
            cell.indicator (fun _ => (1 : ℝ≥0∞)) (z - lat k) * ENNReal.ofReal (G z))
            fun k => (((measurable_const.indicator fourierSigned_cell_measurable).comp
              (measurable_id.sub_const (lat k))).aemeasurable.mul hGm)).symm
      _ = ∫⁻ z, ENNReal.ofReal (G z) := by
          congr 1; funext z
          rw [ENNReal.tsum_mul_right, fourierSigned_tile_sum, one_mul]
  have hfin : ∑' k, ENNReal.ofReal (f k) ≠ ⊤ := (hsum.trans_lt hG.lintegral_lt_top).ne
  refine (ENNReal.summable_toReal hfin).congr fun k => ?_
  exact ENNReal.toReal_ofReal (hf k)

/-- Points of the cell `k + [0,1)³` are within distance two of `k`. -/
private theorem fourierSigned_norm_le_two {k : Lattice} {z : Vel} (hz : z - lat k ∈ cell) :
    ‖z - lat k‖ ≤ 2 := by
  have h3 : ‖z - lat k‖ ^ 2 ≤ 3 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have h0 := hz 0; have h1 := hz 1; have h2 := hz 2
    simp only [mem_Ico] at h0 h1 h2
    nlinarith
  nlinarith [norm_nonneg (z - lat k)]

/-- `⟨z⟩ ≤ 4 n_k` on the cell `k + [0,1)³`. -/
private theorem fourierSigned_bracket_le {k : Lattice} {z : Vel} (hz : z - lat k ∈ cell) :
    bracket z ≤ 4 * nk k := by
  have h2 := fourierSigned_norm_le_two hz
  have htri : ‖z‖ ≤ ‖lat k‖ + 2 := by
    calc ‖z‖ = ‖(z - lat k) + lat k‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - lat k‖ + ‖lat k‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hz2 := bracket_sq z
  have hk2 : nk k ^ 2 = 1 + ‖lat k‖ ^ 2 := by rw [nk, bracket_sq]
  have hb := bracket_pos z
  have hn := nk_pos k
  have hsq : bracket z ^ 2 ≤ (4 * nk k) ^ 2 := by
    nlinarith [norm_nonneg z, norm_nonneg (lat k), mul_self_le_mul_self (norm_nonneg z) htri]
  nlinarith

/-- `∑_k n_k^{-3} L_k^{-b} < ∞` for `b > 1`. -/
theorem fourierSigned_summable_critical {b : ℝ} (hb : 1 < b) :
    Summable (fun k : Lattice => (nk k ^ 3 * Lk k ^ b)⁻¹) := by
  have hb0 : 0 ≤ b := by linarith
  refine fourierSigned_summable_of_cell_le (G := fun z => 64 * 2 ^ b *
      (bracket z ^ 3 * Real.log (Real.exp 1 + bracket z) ^ b)⁻¹)
    (fun k => by have := nk_pos k; have := Lk_pos k; positivity)
    ((integrable_critical_log hb).const_mul _) fun k z hz => ?_
  have hn := nk_pos k
  have hL := one_lt_Lk k
  have hbz := bracket_pos z
  have hle := fourierSigned_bracket_le hz
  have he := Real.exp_pos 1
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hLz : 1 ≤ Real.log (Real.exp 1 + bracket z) := by
    rw [Real.le_log_iff_exp_le (by positivity)]; linarith
  have hLzk : Real.log (Real.exp 1 + bracket z) ≤ 2 * Lk k := by
    unfold Lk
    rw [← Real.log_rpow (by positivity), Real.log_le_log_iff (by positivity) (by positivity)]
    have : (Real.exp 1 + nk k) ^ (2 : ℝ) = (Real.exp 1 + nk k) ^ 2 := by norm_cast
    rw [this]
    nlinarith
  have hX : bracket z ^ 3 * Real.log (Real.exp 1 + bracket z) ^ b ≤
      64 * 2 ^ b * (nk k ^ 3 * Lk k ^ b) := by
    have h1 : bracket z ^ 3 ≤ 64 * nk k ^ 3 := by
      calc bracket z ^ 3 ≤ (4 * nk k) ^ 3 := pow_le_pow_left₀ hbz.le hle 3
        _ = _ := by ring
    have h2 : Real.log (Real.exp 1 + bracket z) ^ b ≤ 2 ^ b * Lk k ^ b := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow (by linarith) hLzk hb0
    calc bracket z ^ 3 * Real.log (Real.exp 1 + bracket z) ^ b
        ≤ (64 * nk k ^ 3) * (2 ^ b * Lk k ^ b) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  have hpos : 0 < bracket z ^ 3 * Real.log (Real.exp 1 + bracket z) ^ b := by
    have : 0 < Real.log (Real.exp 1 + bracket z) := by linarith
    positivity
  have hc : (0 : ℝ) < 64 * 2 ^ b := by positivity
  have hY : 0 < nk k ^ 3 * Lk k ^ b := by have := Lk_pos k; positivity
  calc (nk k ^ 3 * Lk k ^ b)⁻¹ = 64 * 2 ^ b * (64 * 2 ^ b * (nk k ^ 3 * Lk k ^ b))⁻¹ := by
        field_simp
    _ ≤ _ := by gcongr

/-- `(n_k²)^{s*} e_k² = n_k^{-3} L_k^{-129/80}`. -/
private theorem fourierSigned_sobolev_term (k : Lattice) :
    (nk k ^ 2) ^ sStar * ek k ^ 2 = (nk k ^ 3 * Lk k ^ (129 / 80 : ℝ))⁻¹ := by
  have hn := nk_pos k
  have hL := Lk_pos k
  have hR := Rk_pos k
  have hbk := bk_pos k
  unfold ek bk Rk sStar
  refine Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) ?_
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_pow, Real.log_div,
    Real.log_inv]
  push_cast
  ring

/-- `b_k² = n_k^{-6} L_k^{-9/5}`. -/
private theorem fourierSigned_bk_sq (k : Lattice) : bk k ^ 2 = (nk k ^ 6 * Lk k ^ (9 / 5 : ℝ))⁻¹ := by
  have hn := nk_pos k
  have hL := Lk_pos k
  unfold bk
  refine Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) ?_
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_pow, Real.log_inv]
  push_cast
  ring

/-- The two lattice sums of §4.4. -/
theorem fourierSigned_lattice_sums :
    Summable (fun k : Lattice => (nk k ^ 2) ^ sStar * ek k ^ 2) ∧
      Summable (fun k : Lattice => bk k ^ 2) := by
  refine ⟨?_, ?_⟩
  · simp_rw [fourierSigned_sobolev_term]
    exact fourierSigned_summable_critical (by norm_num)
  · refine (fourierSigned_summable_critical (b := 9 / 5) (by norm_num)).of_nonneg_of_le
      (fun k => sq_nonneg _) fun k => ?_
    rw [fourierSigned_bk_sq]
    have hn := one_le_nk k
    have hL := Lk_pos k
    have h36 : nk k ^ 3 ≤ nk k ^ 6 := pow_le_pow_right₀ hn (by norm_num)
    have : 0 < nk k ^ 3 * Lk k ^ (9 / 5 : ℝ) := by have := nk_pos k; positivity
    gcongr

end BoltzmannBlowup.Torus
