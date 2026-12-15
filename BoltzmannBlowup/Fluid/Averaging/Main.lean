module

public import BoltzmannBlowup.Fluid.Averaging.Compactness

/-!
# Local compactness of velocity averages

For the global construction in Remark 4 of `sec:conclude`, bounded
normalizations with uniform integral control along short flights have
compact velocity moments on every finite space-time box. The result
uses the true space-time integrals and allows arbitrary subsequences.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace BoltzmannBlowup.Fluid.Averaging

variable {ε U R V C : ℝ} {e : ℕ → ℝ} {F : ℕ → Gas} {ψ : Vel → ℝ}

/-- The space-time box measure is concentrated on its defining region. -/
theorem box_mem (U R : ℝ) : ∀ᵐ z ∂box U R, z ∈ region U R := by
  rw [box_eq]
  exact ae_restrict_mem (region_compact U R).measurableSet

/-- Bounded global representatives agreeing with the averages on a slightly larger box. -/
theorem FlightFamily.representatives (h : FlightFamily e F) (hU : 0 < U) (hR : 0 < R)
    (hV : R + 1 ≤ V) (hψ : Window ψ V C) :
    ∃ B > (0 : ℝ), ∃ g : ℕ → ST → ℝ, (∀ n, Packet (box U R) B (g n)) ∧
      ∀ n, ∀ z ∈ region (U + 1) (R + 1), g n z = average ψ (F n) z := by
  have hv : 0 < V := by linarith
  obtain ⟨D, _, _, hD⟩ := h.localized (by positivity : 0 < U + 1) hv hψ
  let B := D * (BV V).real univ
  let g := fun n => project V (cut (U + 1) V ψ (F n))
  have hg (n) : Packet volume B (g n) := (hD n).1.average
  refine ⟨max 1 B, lt_max_of_lt_left zero_lt_one, g, fun n =>
    Packet.finite (hg n).measurable (fun _ => le_max_of_le_right ((hg n).bound _)),
    fun n z hz => ?_⟩
  exact project_cut hψ (region_mono le_rfl (by linarith : R + 1 ≤ V + V) hz)

/-- Integral finiteness for every average under the stated local hypotheses. -/
theorem FlightFamily.average_integrable (h : FlightFamily e F) (hU : 0 < U) (hR : 0 < R)
    (hψ : Continuous ψ) (hk : HasCompactSupport ψ) (n : ℕ) :
    Integrable (average ψ (F n)) (box U R) := by
  obtain ⟨_, hV, _, hw⟩ := window_exists hψ hk (R + 1)
  obtain ⟨_, _, _, hg, he⟩ := h.representatives hU hR hV hw
  exact (hg n).integrable.congr ((box_mem U R).mono fun _ hz =>
    he n _ (region_mono (lt_add_one _).le (lt_add_one _).le hz))

private theorem shift_one {a z : ST} (ha : 0 ≤ a.1) (ha' : ‖a‖ ≤ 1)
    (hz : z ∈ region U R) : z + a ∈ region (U + 1) (R + 1) := by
  simpa only [scale, one_mul, Prod.mk.eta] using
    shift_mem (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) ha ha' le_rfl hz

/-- Local L¹ subsequential compactness for bounded measurable velocity tests. -/
theorem FlightFamily.compact_window (h : FlightFamily (fun _ => ε) F) (hε : 0 < ε)
    (hU : 0 < U) (hR : 0 < R) (hV : R + 1 ≤ V) (hψ : Window ψ V C) (σ : ℕ → ℕ) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      (∫ z, |average ψ (F (σ (τ i))) z - average ψ (F (σ (τ j))) z| ∂box U R) ≤ δ := by
  obtain ⟨B, hB, g, hg, he⟩ := h.representatives hU hR hV hψ
  have he' (n z) (hz : z ∈ region U R) : g n z = average ψ (F n) z :=
    he n _ (region_mono (lt_add_one _).le (lt_add_one _).le hz)
  have ht (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ a in 𝓝 (0 : ST), 0 ≤ a.1 → ∀ n,
      (∫ z, |g n (z + a) - g n z| ∂box U R) ≤ δ := by
    filter_upwards [h.forward hε hU hR hV hψ hδ, closedBall_mem_nhds
      (0 : ST) zero_lt_one] with a ha ha' htime n
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (ha htime n)
    filter_upwards [box_mem U R] with z hz
    rw [he n _ (shift_one htime (by simpa using ha') hz), he' n z hz]
  obtain ⟨τ, hτ, hc⟩ := extract hB hg ht σ
  refine ⟨τ, hτ, fun δ hδ => ?_⟩
  obtain ⟨N, hN⟩ := hc δ hδ
  refine ⟨N, fun i hi j hj => le_trans (le_of_eq (integral_congr_ae ?_)) (hN i hi j hj)⟩
  filter_upwards [box_mem U R] with z hz
  rw [he' _ z hz, he' _ z hz]

/-- For fixed positive ε, compactly supported continuous velocity tests give
relatively compact averages in L¹ on every finite space-time box. -/
theorem FlightFamily.compact (h : FlightFamily (fun _ => ε) F) (hε : 0 < ε)
    (hU : 0 < U) (hR : 0 < R) (hψ : Continuous ψ) (hk : HasCompactSupport ψ) (σ : ℕ → ℕ) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      (∫ z, |average ψ (F (σ (τ i))) z - average ψ (F (σ (τ j))) z| ∂box U R) ≤ δ := by
  obtain ⟨_, hV, _, hw⟩ := window_exists hψ hk (R + 1)
  exact h.compact_window hε hU hR hV hw σ

end BoltzmannBlowup.Fluid.Averaging
