module

public import BoltzmannBlowup.Fluid.LerayAveraging.CompactTest

/-!
# Approximation in the velocity test

For the Leray limit in Remark 4 (`sec:conclude`), no regularity is
required of the L² velocity test. Truncating both velocity and test
amplitude gives a bounded test on a velocity ball. The translation
error for the discarded part is controlled directly by its L² norm.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Energy Averaging

variable {ψ φ : Vel → ℝ} {G : Gas} {U R A B C δ : ℝ}

/-- Truncation of an arbitrary measurable L² test to a compact velocity window. -/
theorem window_approx (hm : Measurable ψ) (hψ : MemLp ψ 2 volume)
    (R : ℝ) (hδ : 0 < δ) :
    ∃ V ≥ R, ∃ D, ∃ φ : Vel → ℝ, Window φ V D ∧
      SquareBound volume (fun v => ψ v - φ v) δ := by
  let K (n : ℕ) := {v : Vel | ‖v‖ + |ψ v| ≤ n}
  let g (n : ℕ) := (K n).indicator ψ
  have hk (n) : MeasurableSet (K n) :=
    measurableSet_le (measurable_id.norm.add hm.norm) measurable_const
  have hc (n) : Measurable (g n) := hm.indicator (hk n)
  have hb (n) (v : Vel) : (ψ v - g n v) ^ 2 ≤ ψ v ^ 2 := by
    by_cases hv : v ∈ K n
    · simp [g, hv, sq_nonneg]
    simp [g, hv]
  have ht : Tendsto (fun n => ∫ v, (ψ v - g n v) ^ 2) atTop (𝓝 0) := by
    rw [← integral_zero Vel ℝ (μ := volume)]
    refine tendsto_integral_of_dominated_convergence (fun v => ψ v ^ 2)
      (fun n => ((hm.sub (hc n)).pow_const 2).aestronglyMeasurable)
      hψ.integrable_sq (fun n => .of_forall fun v => ?_) (.of_forall fun v => ?_)
    · rw [Real.norm_eq_abs, abs_sq]
      exact hb n v
    obtain ⟨m, hm⟩ := exists_nat_ge (‖v‖ + |ψ v|)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    have hv : v ∈ K n := hm.trans (Nat.cast_le.mpr hn)
    simp [g, hv]
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  refine ⟨max R n, le_max_left _ _, (n : ℝ) + 1, g n, ⟨hc n, by positivity,
    fun v => ?_, fun v hv => ?_⟩, hm.sub (hc n), ?_, hn.le⟩
  · by_cases hv : v ∈ K n
    · rw [show g n v = ψ v from indicator_of_mem hv _]
      exact ((le_add_of_nonneg_left (norm_nonneg v)).trans hv).trans
        (le_add_of_nonneg_right zero_le_one)
    rw [show g n v = 0 from indicator_of_notMem hv _, abs_zero]
    positivity
  · exact indicator_of_notMem (s := K n) (fun h => (not_lt_of_ge
      (le_max_of_le_right ((le_add_of_nonneg_right (abs_nonneg (ψ v))).trans h))) hv) _
  exact hψ.integrable_sq.mono' ((hm.sub (hc n)).pow_const 2).aestronglyMeasurable
    (.of_forall fun v => by rw [Real.norm_eq_abs, abs_sq]; exact hb n v)

/-- An L² velocity average with the time cutoff already applied. -/
def moment (U : ℝ) (ψ : Vel → ℝ) (G : Gas) (z : ST) :=
  ∫ v, ψ v * restrictTime U G (z,v)

/-- Exact identification of the moment on the physical time slab. -/
theorem moment_eq {z : ST} (ht : z.1 ∈ Icc 0 U) (ψ : Vel → ℝ) (G : Gas) :
    moment U ψ G z = average ψ G z :=
  integral_congr_ae (.of_forall fun v => congrArg (ψ v * ·)
    (restrictTime_eq (p := (z,v)) G ht))

/-- Integrating against a fixed velocity vector is bounded in L². -/
theorem moment_bound (hG : SquareBound volume (restrictTime U G) C) (hA : 0 < A)
    (hψ : SquareBound volume ψ A) :
    SquareBound volume (moment U ψ G) (A * C) := by
  rw [Measure.volume_eq_prod ST Vel] at hG
  exact project_bound hA hψ hG

/-- Linearity in the velocity test holds at almost every space-time point. -/
theorem moment_sub (hG : SquareBound volume (restrictTime U G) C)
    (hψ : MemLp ψ 2 volume) (hφ : MemLp φ 2 volume) :
    moment U (fun v => ψ v - φ v) G =ᵐ[volume]
      (fun z => moment U ψ G z - moment U φ G z) := by
  rw [Measure.volume_eq_prod ST Vel] at hG
  filter_upwards [hG.int.prod_right_ae] with z hz
  have hh : MemLp (fun v => restrictTime U G (z,v)) 2 volume :=
    (memLp_two_iff_integrable_sq (hG.meas.comp (show Measurable (fun v : Vel => (z,v))
      by fun_prop)).aestronglyMeasurable).mpr hz
  simp only [moment, sub_mul]
  exact integral_sub (hψ.integrable_mul hh) (hφ.integrable_mul hh)

end BoltzmannBlowup.Fluid.LerayAveraging
