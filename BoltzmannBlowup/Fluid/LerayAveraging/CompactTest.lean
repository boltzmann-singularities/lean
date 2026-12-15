module

public import BoltzmannBlowup.Fluid.LerayAveraging.Error
public import BoltzmannBlowup.Fluid.LerayAveraging.Dual

/-!
# L² velocity averaging with bounded tests

Remark 4, `sec:conclude`. Combine the paired-flight estimate with
uniform control of short flights, first on a fixed compact velocity
support. All displacements in the conclusion are spatial, so the
averaging estimate is uniform as the Knudsen number goes to zero.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Energy Averaging

variable {w : ST → ℝ} {U R V D E δ ε M : ℝ}
  {e : ℕ → ℝ} {H : ℕ → Gas} {ψ : Vel → ℝ}

/-- A spatial shift is an unscaled shift in the paired-flight variables. -/
theorem spatial_shift (y : Vel) (ε : ℝ) (g : ST → ℝ) (z : ST) :
    shift y g z = g (z + scale ε (0,y)) - g z := by
  have he : z + scale ε (0,y) = (z.1, z.2 + y) := by ext <;> simp [scale]
  rw [he, shift]

/-- Norm control for an arbitrary spatial shift. -/
theorem shift_bound (hw : SquareBound volume w M) (y : Vel) :
    SquareBound volume (shift y w) (4 * M) := by
  rw [funext (spatial_shift y 0 w)]
  exact ((hw.comp (measurePreserving_add_right volume _)).sub hw).widen (by linarith)

private theorem spatial_support (he : ε ∈ Icc 0 E) {y : Vel} (hy : ‖y‖ ≤ 1)
    (hV : R + 1 ≤ V) (hk : ∀ z ∉ region U R, w z = 0) :
    ∀ z ∉ region (U + E) V, testDiff ε (0,y) w z = 0 := by
  exact test_support he le_rfl (by simp [Prod.norm_def, hy]) hV hk

/-- Uniform L² control on an arbitrary finite box for a bounded compact velocity test. -/
theorem Family.spatial_window (h : Family e H) (hU : 0 < U) (hR : 0 < R)
    (hV : R + 1 ≤ V) (hψ : Window ψ V D) (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 (0 : Vel), ∀ n,
      Integrable (fun z => shift y (average ψ (H n)) z ^ 2) (box U R) ∧
      (∫ z, shift y (average ψ (H n)) z ^ 2 ∂box U R) ≤ δ := by
  obtain ⟨E, hE, he⟩ := h.scale
  have hv : 0 < V := by linarith
  obtain ⟨C, hC, hf⟩ := h.energy (U + E + E) (by positivity)
  let L := D ^ 2 * C
  have hd := hψ.positive
  have hL : 0 < L := by unfold L; positivity
  let A := 4 * (((BV V).real univ + 1) * L)
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨r, hr, hs⟩ := h.interval (by positivity : 0 < U + E) hv
    (by positivity : 0 < 4 * A) hψ (half_pos hδ) he hf
  have ht : Tendsto (fun y : Vel => ((0 : ℝ), y)) (𝓝 0) (𝓝 (0 : ST)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (select_flight hr V hA hL (half_pos hδ)),
    closedBall_mem_nhds (0 : Vel) zero_lt_one] with y hy hy' n
  have hy₁ : ‖y‖ ≤ 1 := by simpa using hy'
  let f := cap (U + E + E) ψ (H n)
  have hb : SquareBound (volume.prod (BV V)) f L := cap_bound hψ (hf n)
  have ha : SquareBound (box U R) (shift y (project V f)) δ := by
    refine local_dual (shift_bound (project_estimate hb) y) ?_
    intro w B hw hk hm
    obtain ⟨s, hsr, hsel⟩ := hy (e n) w B hw hm f hb
    have err := hs s hsr n _ (diff_bound hm (e n) (0,y))
      (spatial_support (he n) hy₁ hV hk)
    simp_rw [fun z => spatial_shift y (e n) (project V f) z]
    rw [sample_zero hm hb]
    exact err.trans ((add_le_add_left hsel _).trans (add_halves δ).le)
  have hz : (fun z => shift y (project V f) z ^ 2)
      =ᵐ[box U R] (fun z => shift y (average ψ (H n)) z ^ 2) := by
    rw [box_eq]
    filter_upwards [ae_restrict_mem (region_compact U R).measurableSet] with z hz
    have ht : z.1 ∈ Icc 0 (U + E + E) :=
      Icc_subset_Icc_right (by linarith) (mem_region.mp hz).1
    rw [shift, shift]
    simp only [f, project_cap (G := H n) (z := z) hψ ht, project_cap (G := H n)
      (z := (z.1, z.2 + y)) hψ ht]
  exact ⟨ha.int.congr hz, (integral_congr_ae hz).ge.trans ha.le⟩

end BoltzmannBlowup.Fluid.LerayAveraging
