module

public import BoltzmannBlowup.Fluid.Averaging.Variation

/-!
# Translation compactness of velocity moments

For Remark 4 (`sec:conclude`), we estimate localized averages by the
test realization of their L¹ differences. Uniform short-flight control
then transfers the paired-flight estimate to the original densities.
No positive lower bound on the time scaling is needed for purely
spatial translations.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace BoltzmannBlowup.Fluid.Averaging

variable {U R V C E ε δ : ℝ} {e : ℕ → ℝ} {F : ℕ → Gas} {ψ : Vel → ℝ}

private theorem short_interval (h : FlightFamily e F) (hU : 0 < U) (hV : 0 < V)
    (hC : 0 < C) (hδ : 0 < δ) :
    ∃ r > (0 : ℝ), r ≤ 1 ∧ ∀ s ∈ Icc 0 r, ∀ n,
      2 * (C * ∫ p, |change (e n) s (F n) p| ∂phaseBox U V) ≤ δ := by
  have hs := h.short U V (δ / (2 * C)) hU hV (by positivity)
  obtain ⟨r, hr, hr'⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hs
  refine ⟨min r 1, lt_min hr zero_lt_one, min_le_right _ _, fun s hs n => ?_⟩
  rw [← mul_assoc, mul_comm]
  exact (le_div_iff₀ (by positivity)).mp (hr' (Icc_subset_Icc_right (min_le_left _ _) hs) n)

private theorem shift_average (hψ : Window ψ V C) (hR : 0 < R) (hV : R + 1 ≤ V)
    {e : ℝ} (he : e ∈ Icc 0 E) {a : ST} (ha : 0 ≤ a.1) (ha' : ‖a‖ ≤ 1)
    (G : Gas) (U : ℝ) :
    let f := cut (U + E + E) V ψ G
    (∫ z, |average ψ G (z + scale e a) - average ψ G z| ∂box U R) =
      ∫ z, |project V f (z + scale e a) - project V f z| ∂box U R := by
  have hE := he.1.trans he.2
  have hV' : 0 ≤ V := by linarith
  have hsub := region_mono (le_add_of_nonneg_right hE (a := U + E))
    (le_add_of_nonneg_right hV' (a := V))
  rw [box_eq]
  refine integral_congr_ae ((ae_restrict_mem (region_compact U R).measurableSet).mono
    fun z hz => ?_)
  dsimp only
  rw [project_cut hψ (hsub (shift_mem he ha ha' hV hz)), project_cut hψ
    (hsub (region_mono (le_add_of_nonneg_right hE) (by linarith : R ≤ V) hz))]

/-- Uniform local continuity in the scaled space-time displacement for bounded velocity tests. -/
theorem FlightFamily.shifts (h : FlightFamily e F) (hU : 0 < U) (hR : 0 < R)
    (hV : R + 1 ≤ V) (hψ : Window ψ V C) (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝 (0 : ST), 0 ≤ a.1 → ∀ n,
      (∫ z, |average ψ (F n) (z + Averaging.scale (e n) a) - average ψ (F n) z| ∂box U R) ≤ δ := by
  obtain ⟨E, hE, he⟩ := h.scale
  have hv : 0 < V := by linarith
  obtain ⟨D, L, hL, hf⟩ := h.localized (by positivity : 0 < U + E + E) hv hψ
  obtain ⟨r, hr, hr₁, hshort⟩ :=
    short_interval h (by positivity : 0 < U + E) hv hψ.positive (half_pos hδ)
  have hm : 0 < volume.real (region U R) + 1 := by positivity
  filter_upwards [select_flight hr V hm hL (half_pos hδ), closedBall_mem_nhds
    (0 : ST) zero_lt_one] with a ha ha' htime n
  have ha₁ : ‖a‖ ≤ 1 := by simpa using ha'
  let f := cut (U + E + E) V ψ (F n)
  obtain ⟨w, hw, hk, hb, heq⟩ := project_test (hf n).1 U R (e n) a
  obtain ⟨s, hs, hsel⟩ := ha (e n) w hw (hb.trans (le_add_of_nonneg_right zero_le_one))
    f (hf n).2 ⟨D, (hf n).1.bound⟩
  have hh := localized_error (he n) (Icc_subset_Icc_right hr₁ hs) hψ (h.joint n)
    (hf n).1 (hw.diff (e n) a) (test_support (he n) htime ha₁ hV hk)
  rw [shift_average hψ hR hV (he n) htime ha₁, heq]
  exact hh.trans ((add_le_add hsel (hshort s hs n)).trans (add_halves δ).le)

/-- Spatial equicontinuity of local velocity averages, including the limit of small ε. -/
theorem FlightFamily.spatial (h : FlightFamily e F)
    (hU : 0 < U) (hR : 0 < R) (hψ : Continuous ψ) (hk : HasCompactSupport ψ)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ y in 𝓝 (0 : Vel), ∀ n,
      (∫ z, |average ψ (F n) (z.1, z.2 + y) - average ψ (F n) z| ∂box U R) ≤ δ := by
  obtain ⟨V, hv, C, hw⟩ := window_exists hψ hk (R + 1)
  have ht : Tendsto (fun y : Vel => ((0 : ℝ), y)) (𝓝 0) (𝓝 (0 : ST)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (h.shifts hU hR hv hw hδ)] with y hy n
  have hh (z : ST) : z + Averaging.scale (e n) (0,y) = (z.1, z.2 + y) := by
    ext <;> simp [Averaging.scale]
  simpa only [hh] using hy le_rfl n

/-- For fixed positive ε one obtains all sufficiently small forward space-time translations. -/
theorem FlightFamily.forward (h : FlightFamily (fun _ => ε) F) (hε : 0 < ε)
    (hU : 0 < U) (hR : 0 < R) (hV : R + 1 ≤ V) (hψ : Window ψ V C) (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝 (0 : ST), 0 ≤ a.1 → ∀ n,
      (∫ z, |average ψ (F n) (z + a) - average ψ (F n) z| ∂box U R) ≤ δ := by
  have ht : Tendsto (Averaging.scale ε⁻¹) (𝓝 0) (𝓝 0) := by
    have hh := (show Continuous (Averaging.scale ε⁻¹) by unfold Averaging.scale; fun_prop).tendsto 0
    rwa [show Averaging.scale ε⁻¹ 0 = 0 by ext <;> simp [Averaging.scale]] at hh
  filter_upwards [ht.eventually (h.shifts hU hR hV hψ hδ)] with a ha ha₁ n
  have he : Averaging.scale ε (Averaging.scale ε⁻¹ a) = a := by simp [Averaging.scale, hε.ne']
  have hh := ha (mul_nonneg (inv_pos.mpr hε).le ha₁) n
  rwa [he] at hh

end BoltzmannBlowup.Fluid.Averaging
