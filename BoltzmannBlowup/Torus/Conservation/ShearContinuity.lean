module

public import BoltzmannBlowup.Torus.Conservation.FreeTransport
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Strong continuity of the free shear in `L¹`

The strong continuity of translations used for the weighted `L¹` continuity
in §2.5 (`sec:core`). The free shear `(x,v) ↦ (x + a v, v)` is strongly
continuous in `L¹`, first on `ℝ³ × ℝ³` by approximation with continuous
compactly supported functions, then on `𝕋³ × ℝ³` by unfolding the unit cell.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace BoltzmannBlowup.Torus

/-- The shear continuity for a continuous compactly supported function. -/
private theorem conservation_tendsto_shear_compact {g : Vel × Vel → ℝ} (hc : Continuous g)
    (hs : HasCompactSupport g) :
    Tendsto (fun a : ℝ => ∫⁻ z, ‖g (z.1 + a • z.2, z.2) - g z‖ₑ ∂(volume.prod volume))
      (𝓝 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hc
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
  have hsupp : ∀ z, g z ≠ 0 → ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R := fun z hz => by
    have := hR (subset_tsupport g hz)
    rw [mem_closedBall, dist_zero_right] at this
    exact ⟨(norm_fst_le z).trans this, (norm_snd_le z).trans this⟩
  set K : Set (Vel × Vel) := closedBall (0 : Vel) (2 * R) ×ˢ closedBall (0 : Vel) R
  have hKm : MeasurableSet K := measurableSet_closedBall.prod measurableSet_closedBall
  have hKf : (volume.prod volume) K < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_closedBall_lt_top (μ := (volume : Measure Vel)))
      (measure_closedBall_lt_top (μ := (volume : Measure Vel)))
  let bound : Vel × Vel → ℝ≥0∞ := K.indicator fun _ => ENNReal.ofReal (2 * M)
  have hb : ∫⁻ z, bound z ∂(volume.prod volume) ≠ ⊤ := by
    rw [lintegral_indicator_const hKm]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKf.ne
  have h0 : (0 : ℝ≥0∞) = ∫⁻ z : Vel × Vel, (fun _ => (0 : ℝ≥0∞)) z ∂(volume.prod volume) := by
    simp
  rw [h0]
  refine tendsto_lintegral_filter_of_dominated_convergence bound
    (Eventually.of_forall fun a => ((hc.comp (by fun_prop)).sub hc).measurable.eNorm) ?_ hb
    (ae_of_all _ fun z => ?_)
  · filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with a ha
    refine ae_of_all _ fun z => ?_
    by_cases hz : z ∈ K
    · simp only [bound, indicator_of_mem hz]
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (by
        have := hM (z.1 + a • z.2, z.2); have := hM z; rw [Real.norm_eq_abs] at *; linarith))
    · have hg1 : g z = 0 := by
        by_contra hne
        obtain ⟨h1, h2⟩ := hsupp z hne
        exact hz ⟨by rw [mem_closedBall, dist_zero_right]; linarith [norm_nonneg z.2],
          by rw [mem_closedBall, dist_zero_right]; exact h2⟩
      have hg2 : g (z.1 + a • z.2, z.2) = 0 := by
        by_contra hne
        obtain ⟨h1, h2⟩ := hsupp _ hne
        have ha1 : |a| ≤ 1 := abs_le.mpr ⟨ha.1, ha.2⟩
        have h3 : ‖a • z.2‖ ≤ R := by
          rw [norm_smul, Real.norm_eq_abs]
          nlinarith [norm_nonneg z.2, abs_nonneg a]
        have h4 : ‖z.1‖ ≤ 2 * R := by
          have := norm_sub_le (z.1 + a • z.2) (a • z.2)
          rw [add_sub_cancel_right] at this
          simp only at h1; linarith
        exact hz ⟨by rw [mem_closedBall, dist_zero_right]; exact h4,
          by rw [mem_closedBall, dist_zero_right]; exact h2⟩
      simp [hg1, hg2]
  · have hcont : Continuous fun a : ℝ => g (z.1 + a • z.2, z.2) := hc.comp (by fun_prop)
    have := (hcont.tendsto 0).sub_const (g z)
    simp only [zero_smul, add_zero, Prod.mk.eta, sub_self] at this
    have h2 := (continuous_eNorm.tendsto _).comp this
    simpa [Function.comp_def] using h2

/-- Strong continuity of the free shear in `L¹(ℝ³ × ℝ³)`. -/
theorem conservation_tendsto_shear_whole {h : Vel × Vel → ℝ} (hm : Measurable h)
    (hi : Integrable h (volume.prod volume)) :
    Tendsto (fun a : ℝ => ∫⁻ z, ‖h (z.1 + a • z.2, z.2) - h z‖ₑ ∂(volume.prod volume))
      (𝓝 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hεt : ε = ⊤
  · exact Eventually.of_forall fun _ => hεt ▸ le_top
  have hε3 : ε / 3 ≠ 0 := by simp [hε.ne']
  obtain ⟨g, hgs, hgε, hgc, -⟩ :=
    (show Integrable h (volume : Measure (Vel × Vel)) from hi).exists_hasCompactSupport_lintegral_sub_le hε3
  have hgm := hgc.measurable
  have ht := (ENNReal.tendsto_nhds_zero.mp (conservation_tendsto_shear_compact hgc hgs)) (ε / 3)
    (ENNReal.div_pos hε.ne' (by simp))
  filter_upwards [ht] with a ha
  have hS : Measurable (fun z : Vel × Vel => (z.1 + a • z.2, z.2)) := by fun_prop
  calc ∫⁻ z, ‖h (z.1 + a • z.2, z.2) - h z‖ₑ ∂(volume.prod volume)
      ≤ ∫⁻ z, (‖h (z.1 + a • z.2, z.2) - g (z.1 + a • z.2, z.2)‖ₑ +
          ‖g (z.1 + a • z.2, z.2) - g z‖ₑ + ‖g z - h z‖ₑ) ∂(volume.prod volume) := by
        refine lintegral_mono fun z => ?_
        have e : h (z.1 + a • z.2, z.2) - h z = (h (z.1 + a • z.2, z.2) - g (z.1 + a • z.2, z.2)) +
            (g (z.1 + a • z.2, z.2) - g z) + (g z - h z) := by ring
        rw [e]
        calc _ ≤ ‖(h (z.1 + a • z.2, z.2) - g (z.1 + a • z.2, z.2)) +
                (g (z.1 + a • z.2, z.2) - g z)‖ₑ + ‖g z - h z‖ₑ := eNorm_add_le _ _
          _ ≤ _ := add_le_add (eNorm_add_le _ _) le_rfl
    _ = (∫⁻ z, ‖h (z.1 + a • z.2, z.2) - g (z.1 + a • z.2, z.2)‖ₑ ∂(volume.prod volume)) +
          (∫⁻ z, ‖g (z.1 + a • z.2, z.2) - g z‖ₑ ∂(volume.prod volume)) +
          ∫⁻ z, ‖g z - h z‖ₑ ∂(volume.prod volume) := by
        have m1 : Measurable (fun z : Vel × Vel =>
            ‖h (z.1 + a • z.2, z.2) - g (z.1 + a • z.2, z.2)‖ₑ) :=
          ((hm.comp hS).sub (hgm.comp hS)).eNorm
        have m2 : Measurable (fun z : Vel × Vel => ‖g (z.1 + a • z.2, z.2) - g z‖ₑ) :=
          ((hgm.comp hS).sub hgm).eNorm
        rw [lintegral_add_left (f := fun z : Vel × Vel =>
            ‖h (z.1 + a • z.2, z.2) - g (z.1 + a • z.2, z.2)‖ₑ + ‖g (z.1 + a • z.2, z.2) - g z‖ₑ)
          (m1.add m2), lintegral_add_left m1]
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by
        gcongr
        · rw [lintegral_flight_shear a (fun z => ‖h z - g z‖ₑ)]; exact hgε
        · calc _ = ∫⁻ z, ‖h z - g z‖ₑ ∂(volume.prod volume) :=
                lintegral_congr fun z => by rw [eNorm_sub_rev]
            _ ≤ _ := hgε
    _ = ε := ENNReal.add_thirds ε

/-- Membership of a lattice translate in the unit cell. -/
private theorem conservation_sub_lat_mem_cell (z : Vel) (k : Lattice) :
    z - lat k ∈ cell ↔ k = fun i => ⌊z i⌋ := by
  simp only [cell, mem_ofPred_eq, mem_Ico, PiLp.sub_apply, lat_apply]
  constructor
  · intro h; funext i; rw [eq_comm, Int.floor_eq_iff]
    constructor <;> linarith [h i]
  · rintro rfl i
    exact ⟨by linarith [Int.floor_le (z i)], by linarith [Int.lt_floor_add_one (z i)]⟩

private theorem conservation_lat_zero : lat 0 = 0 := by ext i; simp [lat_apply]

/-- Pointwise bound of the sheared difference of a periodic function by the
lattice sum of the sheared differences of its restriction to the cell. -/
private theorem conservation_shear_pointwise {U : Vel × Vel → ℝ}
    (hp : ∀ x v (k : Lattice), U (x + lat k, v) = U (x, v)) (a : ℝ) {x : Vel} (hx : x ∈ cell)
    (v : Vel) :
    ‖U (x + a • v, v) - U (x, v)‖ₑ ≤ ∑' k : Lattice,
      ‖(cell ×ˢ univ).indicator U (x - lat k + a • v, v) -
        (cell ×ˢ univ).indicator U (x - lat k, v)‖ₑ := by
  classical
  set h := (cell ×ˢ (univ : Set Vel)).indicator U
  have hmem : ∀ y w, h (y, w) = if y ∈ cell then U (y, w) else 0 := fun y w => by
    simp only [h, indicator, mem_prod, mem_univ, and_true]
  have hp' : ∀ y w (k : Lattice), U (y - lat k, w) = U (y, w) := fun y w k => by
    have := hp (y - lat k) w k; rw [sub_add_cancel] at this; exact this.symm
  have hx0 : (fun i => ⌊x i⌋) = (0 : Lattice) := by
    have := (conservation_sub_lat_mem_cell x 0).mp (by rw [conservation_lat_zero, sub_zero]; exact hx)
    exact this.symm
  set y := x + a • v
  set k₀ : Lattice := fun i => ⌊y i⌋
  by_cases hk : k₀ = 0
  · refine le_trans (le_of_eq ?_) (le_tsum (fun k : Lattice =>
      ‖h (x - lat k + a • v, v) - h (x - lat k, v)‖ₑ) (0 : Lattice))
    have hy : y ∈ cell := by
      have := (conservation_sub_lat_mem_cell y k₀).mpr rfl
      rwa [hk, conservation_lat_zero, sub_zero] at this
    have hy' : x + a • v ∈ cell := hy
    simp only [conservation_lat_zero, sub_zero, hmem, hx, hy', ite_true]
    rfl
  · have hy : y ∉ cell := fun hy => hk (by
      have := (conservation_sub_lat_mem_cell y 0).mp (by rw [conservation_lat_zero, sub_zero]; exact hy)
      exact this.symm)
    have hxk : x - lat k₀ ∉ cell := fun h' => hk (by
      rw [conservation_sub_lat_mem_cell, hx0] at h'; exact h')
    have hyk : x - lat k₀ + a • v ∈ cell := by
      rw [sub_add_eq_add_sub]; exact (conservation_sub_lat_mem_cell y k₀).mpr rfl
    have h0 : ‖h (x - lat 0 + a • v, v) - h (x - lat 0, v)‖ₑ = ‖U (x, v)‖ₑ := by
      simp only [conservation_lat_zero, sub_zero, hmem, hx, ite_true]
      rw [ite_eq_right hy, zero_sub, eNorm_neg]
    have h1 : ‖h (x - lat k₀ + a • v, v) - h (x - lat k₀, v)‖ₑ = ‖U (y, v)‖ₑ := by
      rw [hmem, hmem, ite_eq_left hyk, ite_eq_right hxk, sub_zero, sub_add_eq_add_sub, hp']
    calc ‖U (y, v) - U (x, v)‖ₑ ≤ ‖U (y, v)‖ₑ + ‖U (x, v)‖ₑ := eNorm_sub_le
      _ = ∑ k ∈ ({k₀, 0} : Finset Lattice),
          ‖h (x - lat k + a • v, v) - h (x - lat k, v)‖ₑ := by
        rw [Finset.sum_pair hk, h0, h1]
      _ ≤ _ := sum_le_tsum _

/-- Strong continuity of the free shear in `L¹(𝕋³ × ℝ³)`. -/
theorem conservation_tendsto_shear_phase {U : Vel × Vel → ℝ} (hm : Measurable U)
    (hp : ∀ x v (k : Lattice), U (x + lat k, v) = U (x, v)) (hi : Integrable U phase) :
    Tendsto (fun a : ℝ => ∫⁻ z, ‖U (z.1 + a • z.2, z.2) - U z‖ₑ ∂phase) (𝓝 0) (𝓝 0) := by
  set h := (cell ×ˢ (univ : Set Vel)).indicator U
  have hcm : MeasurableSet (cell ×ˢ (univ : Set Vel)) := conservation_cell_measurable.prod MeasurableSet.univ
  have hhm : Measurable h := hm.indicator hcm
  have hhi : Integrable h (volume.prod volume) := by
    rw [integrable_indicator_iff hcm, IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
    exact hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (conservation_tendsto_shear_whole hhm hhi) (fun a => bot_le) (fun a => ?_)
  have hG : Measurable (fun z : Vel × Vel => ‖h (z.1 + a • z.2, z.2) - h z‖ₑ) :=
    ((hhm.comp (by fun_prop)).sub hhm).eNorm
  rw [← conservation_lintegral_phase_unfold hG]
  have hL : Measurable (fun z : Vel × Vel => ‖U (z.1 + a • z.2, z.2) - U z‖ₑ) :=
    ((hm.comp (by fun_prop)).sub hm).eNorm
  have hT : Measurable (fun z : Vel × Vel =>
      ∑' k : Lattice, ‖h (z.1 - lat k + a • z.2, z.2) - h (z.1 - lat k, z.2)‖ₑ) :=
    Measurable.tsum fun k => ((hhm.comp (by fun_prop)).sub (hhm.comp (by fun_prop))).eNorm
  have e1 : ∫⁻ z, ‖U (z.1 + a • z.2, z.2) - U z‖ₑ ∂phase =
      ∫⁻ x in cell, ∫⁻ v, ‖U (x + a • v, v) - U (x, v)‖ₑ := lintegral_prod _ hL.aemeasurable
  have e2 : ∫⁻ z, ∑' k : Lattice, ‖h (z.1 - lat k + a • z.2, z.2) - h (z.1 - lat k, z.2)‖ₑ ∂phase =
      ∫⁻ x in cell, ∫⁻ v, ∑' k : Lattice, ‖h (x - lat k + a • v, v) - h (x - lat k, v)‖ₑ :=
    lintegral_prod _ hT.aemeasurable
  dsimp only
  rw [e1, e2]
  refine setLIntegral_mono' conservation_cell_measurable fun x hx => lintegral_mono fun v => ?_
  exact conservation_shear_pointwise hp a hx v

end BoltzmannBlowup.Torus
