module

public import BoltzmannBlowup.Torus.Fourier.Sobolev
public import BoltzmannBlowup.Torus.Fourier.Inversion
public import BoltzmannBlowup.Torus.Conservation.SlabMapContinuity
public import BoltzmannBlowup.Torus.Conservation.FreeTransport

/-!
# Continuity of the slab solution in `H^{s*}` (§4.4, `theo:main`)

For a gas `g` whose slices on `[0,2]` are bounded by `C W(t)`, which is
continuous on `[0,2] × ℝ⁶` and has the four Fourier estimates (4.3), the map
`t ↦ g(t)` is continuous on `[0,2]` with values in `H^{s*}`, as asserted in Theorem 1:

* the slices are continuous in time in `L¹(𝕋³ × ℝ³)` (uniform continuity on
  compact sets and the time-independent tails of `∫_cell W(t,x,v) dx`), so
  every phase coefficient is continuous in time;
* for a fixed mode the weighted coefficients are dominated uniformly in time,
  by the weighted supremum bound of (4.3) and `⟨ζ - τK⟩⁻¹ ≤ (1+|K|)⟨ζ⟩⁻¹`;
* the modes are dominated by the summable bounds of `Torus/Fourier/Sobolev.lean`,
  and dominated convergence for the lattice sum concludes.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Torus

/-! ### Cell integrals of the weight -/

private theorem endpoint_W_shift (t : ℝ) (x v : Vel) :
    W t x v = W 0 (x + (τ t - τ 0) • v) v := by
  unfold W
  rw [H_eq_theta, H_eq_theta]
  congr 3
  rw [add_assoc, ← add_smul, sub_add_cancel]

private theorem endpoint_W_measurable (t : ℝ) (v : Vel) :
    Measurable (fun x => ENNReal.ofReal (W t x v)) :=
  ENNReal.measurable_ofReal.comp
    (W_continuous.comp (by fun_prop : Continuous (fun x : Vel => (t, x, v)))).measurable

/-- The cell integral of `W(t,·,v)` does not depend on `t`. -/
private theorem endpoint_W_cell (t : ℝ) (v : Vel) :
    ∫⁻ x in cell, ENNReal.ofReal (W t x v) = ∫⁻ x in cell, ENNReal.ofReal (W 0 x v) := by
  simp_rw [endpoint_W_shift t _ v]
  refine conservation_lintegral_cell_add (g := fun x => ENNReal.ofReal (W 0 x v))
    (endpoint_W_measurable 0 v) (fun x k => ?_) _
  simp only [W, H_periodic]

/-- The time-independent cell integral `G(v) = ∫_cell W(0,x,v) dx`. -/
private def endpointG (v : Vel) : ℝ≥0∞ := ∫⁻ x in cell, ENNReal.ofReal (W 0 x v)

private theorem endpointG_measurable : Measurable endpointG := by
  have hm : Measurable (fun p : Vel × Vel => ENNReal.ofReal (W 0 p.2 p.1)) :=
    ENNReal.measurable_ofReal.comp (W_continuous.comp
      (by fun_prop : Continuous (fun p : Vel × Vel => ((0 : ℝ), p.2, p.1)))).measurable
  exact hm.lintegral_prod_right'

private theorem endpointG_lt_top : ∫⁻ v, endpointG v < ⊤ := by
  obtain ⟨h1, h2⟩ := W_cell_integrable 0
  have : ∀ v, endpointG v = ENNReal.ofReal (∫ x in cell, W 0 x v) := fun v =>
    (ofReal_integral_eq_lintegral_ofReal (h1 v)
      (ae_of_all _ fun x => (W_pos 0 x v).le)).symm
  simp_rw [this]
  exact h2.lintegral_lt_top

private theorem endpoint_tail_tendsto :
    Tendsto (fun n : ℕ => ∫⁻ v in (Metric.closedBall (0 : Vel) n)ᶜ, endpointG v) atTop (𝓝 0) := by
  have h := tendsto_lintegral_of_dominated_convergence (μ := (volume : Measure Vel))
    (F := fun n : ℕ => (Metric.closedBall (0 : Vel) n)ᶜ.indicator endpointG) (f := fun _ => 0)
    endpointG (fun n => endpointG_measurable.indicator measurableSet_closedBall.compl)
    (fun n => ae_of_all _ fun v => indicator_le_self _ _ v) endpointG_lt_top.ne
    (ae_of_all _ fun v => ?_)
  · simpa [lintegral_indicator measurableSet_closedBall.compl] using h
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge ‖v‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have : v ∈ Metric.closedBall (0 : Vel) n := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hN.trans (by exact_mod_cast hn)
    exact (indicator_of_notMem (by rw [mem_compl_iff, not_not]; exact this) _).symm

/-! ### Continuity in `L¹` -/

private theorem endpoint_C_nonneg {C t : ℝ} {u : Vel → Vel → ℝ} (h : SliceBound C t u) : 0 ≤ C := by
  have h1 := (abs_nonneg _).trans (h.bound 0 0)
  have h2 := W_pos t 0 0
  by_contra hC
  push Not at hC
  nlinarith

/-- Continuity in time with values in `L¹(𝕋³ × ℝ³)`. -/
theorem endpoint_L1_tendsto {C : ℝ} {g : Gas} (hs : ∀ t ∈ Icc (0 : ℝ) 2, SliceBound C t (g t))
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => g p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 2) :
    Tendsto (fun t => ∫⁻ v, ∫⁻ x in cell, ‖g t x v - g t₀ x v‖ₑ) (𝓝[Icc 0 2] t₀) (𝓝 0) := by
  have hC := endpoint_C_nonneg (hs t₀ ht₀)
  obtain ⟨Wm, hWm, hW⟩ := W_bounded
  have hIcc : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 2] t₀, t ∈ Icc (0 : ℝ) 2 := self_mem_nhdsWithin
  set F : ℝ → Vel → ℝ≥0∞ := fun t v => ∫⁻ x in cell, ‖g t x v - g t₀ x v‖ₑ with hFdef
  -- pointwise bound
  have hpt : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
      ‖g t x v - g t₀ x v‖ₑ ≤ ENNReal.ofReal C * ENNReal.ofReal (W t x v) +
        ENNReal.ofReal C * ENNReal.ofReal (W t₀ x v) := by
    intro t ht x v
    rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add
      (mul_nonneg hC (W_pos _ _ _).le) (mul_nonneg hC (W_pos _ _ _).le),
      Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans ?_)
    exact add_le_add ((hs t ht).bound x v) ((hs t₀ ht₀).bound x v)
  have hptc : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
      ‖g t x v - g t₀ x v‖ₑ ≤ ENNReal.ofReal (2 * C * Wm) := by
    intro t ht x v
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans ?_)
    have h1 := (hs t ht).bound x v
    have h2 := (hs t₀ ht₀).bound x v
    have h3 := mul_le_mul_of_nonneg_left (hW t x v) hC
    have h4 := mul_le_mul_of_nonneg_left (hW t₀ x v) hC
    linarith
  -- the tail bound
  have htail : ∀ t ∈ Icc (0 : ℝ) 2, ∀ v, F t v ≤ 2 * ENNReal.ofReal C * endpointG v := by
    intro t ht v
    calc F t v ≤ ∫⁻ x in cell, (ENNReal.ofReal C * ENNReal.ofReal (W t x v) +
          ENNReal.ofReal C * ENNReal.ofReal (W t₀ x v)) := lintegral_mono fun x => hpt t ht x v
      _ = ENNReal.ofReal C * endpointG v + ENNReal.ofReal C * endpointG v := by
          rw [lintegral_add_left ((endpoint_W_measurable t v).const_mul _),
            lintegral_const_mul _ (endpoint_W_measurable t v),
            lintegral_const_mul _ (endpoint_W_measurable t₀ v), endpoint_W_cell t v, endpoint_W_cell t₀ v]
          rfl
      _ = 2 * ENNReal.ofReal C * endpointG v := by ring
  -- measurability of the slices of the difference
  have hmeas : ∀ t ∈ Icc (0 : ℝ) 2,
      Measurable (fun p : Vel × Vel => ‖g t p.2 p.1 - g t₀ p.2 p.1‖ₑ) := by
    intro t ht
    exact (((hs t ht).measurable.comp measurable_swap).sub
      ((hs t₀ ht₀).measurable.comp measurable_swap)).eNorm
  -- the part on a ball
  have hball : ∀ n : ℕ, Tendsto (fun t => ∫⁻ v in Metric.closedBall (0 : Vel) n, F t v)
      (𝓝[Icc 0 2] t₀) (𝓝 0) := by
    intro n
    have hfin : ∫⁻ _ in Metric.closedBall (0 : Vel) n,
        ENNReal.ofReal (2 * C * Wm) * volume cell ≠ ⊤ := by
      rw [setLIntegral_const]
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
        measure_closedBall_lt_top.ne
      exact (lt_of_le_of_lt (measure_mono fourier_cell_subset) measure_closedBall_lt_top).ne
    have h := tendsto_lintegral_filter_of_dominated_convergence
      (μ := volume.restrict (Metric.closedBall (0 : Vel) n)) (F := F) (f := fun _ => 0)
      (fun _ => ENNReal.ofReal (2 * C * Wm) * volume cell)
      (hIcc.mono fun t ht => (hmeas t ht).lintegral_prod_right')
      (hIcc.mono fun t ht => ae_of_all _ fun v => ?_) hfin (ae_of_all _ fun v => ?_)
    · simpa using h
    · calc F t v ≤ ∫⁻ x in cell, ENNReal.ofReal (2 * C * Wm) :=
            lintegral_mono fun x => hptc t ht x v
        _ = _ := setLIntegral_const _ _
    · -- dominated convergence on the cell
      have hfin' : ∫⁻ _ in cell, ENNReal.ofReal (2 * C * Wm) ≠ ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (lt_of_le_of_lt (measure_mono fourier_cell_subset) measure_closedBall_lt_top).ne
      have h' := tendsto_lintegral_filter_of_dominated_convergence
        (μ := volume.restrict cell) (F := fun t x => ‖g t x v - g t₀ x v‖ₑ) (f := fun _ => 0)
        (fun _ => ENNReal.ofReal (2 * C * Wm))
        (hIcc.mono fun t ht => (hmeas t ht).comp (measurable_const.prodMk measurable_id))
        (hIcc.mono fun t ht => ae_of_all _ fun x => hptc t ht x v) hfin'
        (ae_of_all _ fun x => ?_)
      · simpa using h'
      · have hcw : ContinuousWithinAt (fun t => g t x v) (Icc 0 2) t₀ := by
          have h1 := hc (t₀, x, v) ⟨ht₀, mem_univ _⟩
          exact h1.comp (f := fun t : ℝ => (t, x, v))
            (Continuous.continuousWithinAt (by fun_prop)) (fun t ht => ⟨ht, mem_univ _⟩)
        have h2 : Tendsto (fun t => g t x v - g t₀ x v) (𝓝[Icc 0 2] t₀) (𝓝 0) := by
          have := hcw.tendsto.sub_const (g t₀ x v)
          rwa [sub_self] at this
        simpa using h2.eNorm
  -- combination
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have ht2 := (ENNReal.Tendsto.const_mul endpoint_tail_tendsto
    (Or.inr (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) :
      (0 : ℝ≥0∞) ≠ 0 ∨ 2 * ENNReal.ofReal C ≠ ⊤))
  rw [mul_zero] at ht2
  obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 ht2) (ε / 2) hε2).exists
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 (hball n)) (ε / 2) hε2, hIcc] with t h1 ht
  change ∫⁻ v, F t v ≤ ε
  rw [← lintegral_add_compl (μ := (volume : Measure Vel)) (F t)
    (measurableSet_closedBall (x := (0 : Vel)) (ε := (n : ℝ)))]
  refine (add_le_add h1 (lintegral_mono fun v => htail t ht v)).trans ?_
  rw [lintegral_const_mul _ endpointG_measurable]
  exact (add_le_add le_rfl hn).trans (ENNReal.add_halves ε).le

/-! ### Phase coefficients -/

/-- `|φ̂_k(η)| ≤ ‖u‖_{L¹(𝕋³ × ℝ³)}`. -/
theorem endpoint_phaseCoeff_enorm_le (u : Vel → Vel → ℝ) (k : Lattice) (η : Vel) :
    ‖phaseCoeff u k η‖ₑ ≤ ∫⁻ v, ∫⁻ x in cell, ‖u x v‖ₑ := by
  unfold phaseCoeff
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun v => ?_)
  rw [eNorm_mul, ← ofReal_norm (Complex.exp _), norm_cexp_neg_mul_I, ENNReal.ofReal_one, one_mul]
  unfold xCoeff
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x => ?_)
  rw [eNorm_mul, ← ofReal_norm (Complex.exp _), norm_cexp_neg_mul_I, ENNReal.ofReal_one, one_mul,
    ← ofReal_norm, Complex.norm_real, ofReal_norm]

/-- Linearity of the phase coefficients on slices bounded by the weight
(possibly at different times). -/
theorem endpoint_phaseCoeff_sub {A B t t' : ℝ} {u w : Vel → Vel → ℝ} (hu : SliceBound A t u)
    (hw : SliceBound B t' w) (k : Lattice) (η : Vel) :
    phaseCoeff (u - w) k η = phaseCoeff u k η - phaseCoeff w k η := by
  have hx : ∀ v, xCoeff (u - w) k v = xCoeff u k v - xCoeff w k v := by
    intro v
    have := integral_sub (hu.xInt_integrable k v) (hw.xInt_integrable k v)
    unfold xInt at this
    unfold xCoeff
    rw [← this]
    congr 1; funext x; simp only [Pi.sub_apply]; push_cast; ring
  rw [phaseCoeff_eq_phi, phaseCoeff_eq_phi, phaseCoeff_eq_phi]
  have := integral_sub (hu.vInt_integrable k ((2 * Real.pi) • η))
    (hw.vInt_integrable k ((2 * Real.pi) • η))
  unfold vInt at this
  unfold phi
  rw [← this]
  congr 1; funext v; rw [hx]; ring

/-- The phase coefficients of a slice bounded by the weight are continuous. -/
theorem endpoint_phaseCoeff_continuous {A t : ℝ} {u : Vel → Vel → ℝ} (hu : SliceBound A t u)
    (k : Lattice) : Continuous (fun η => phaseCoeff u k η) := by
  have hint : Integrable (fun v => xCoeff u k v) :=
    Integrable.mono' ((W_cell_integrable t).2.const_mul A)
      (xCoeff_measurable hu.measurable k).aestronglyMeasurable
      (Eventually.of_forall fun v => hu.xCoeff_norm_le k v)
  have : (fun η => phaseCoeff u k η) = 𝓕 (fun v => xCoeff u k v) := by
    funext η
    rw [fourier_xCoeff, phaseCoeff_eq_phi]
  rw [this]
  exact slice_fourier_continuous hint

/-! ### The bound of a single mode (as in `Torus/Fourier/Sobolev.lean`) -/

private def endpointA : ℝ := 2 ^ sStar * ((12 * Real.pi ^ 2) ^ sStar + 2 ^ sStar)

private def endpointI : ℝ := ∫ ζ : Vel, (1 + ‖ζ‖ ^ 2) ^ (-(9 / 2 : ℝ) / 2)

/-- The summable bound of the weighted coefficients of a single mode. -/
private def endpointCut (M : ℝ) (k : Lattice) : ℝ :=
  ((2 * Real.pi) ^ 3)⁻¹ * (endpointA * M ^ 2 * ((nk k ^ 2) ^ sStar * ek k ^ 2 + endpointI * bk k ^ 2))

private theorem endpointI_nonneg : 0 ≤ endpointI := integral_nonneg fun ζ => by positivity

private theorem endpointCut_nonneg (M : ℝ) (k : Lattice) : 0 ≤ endpointCut M k := by
  have := ek_pos k; have := bk_pos k; have := nk_pos k; have := endpointI_nonneg
  unfold endpointCut endpointA; positivity

private theorem endpointCut_summable (M : ℝ) : Summable (endpointCut M) := by
  obtain ⟨hs1, hs2⟩ := lattice_sums_sobolev
  exact Summable.mul_left _ (Summable.mul_left _ (hs1.add (hs2.mul_left endpointI)))

/-- The weighted coefficients of a single mode are bounded by `c_k` if they
are majorised in the moving frame. -/
private theorem endpoint_mode_le {M : ℝ} (hM : 0 ≤ M) {Ψ : Lattice → Vel → ℝ≥0∞}
    (hΨ : MajorantBounds M Ψ) (k : Lattice) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2)
    (u : Vel → Vel → ℝ) (hu : ∀ η, ‖phaseCoeff u k η‖ₑ ≤ Ψ k ((2 * Real.pi) • η - τ t • Kf k)) :
    ∫⁻ η, ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * (‖lat k‖ ^ 2 + ‖η‖ ^ 2)) ^ sStar *
      ‖phaseCoeff u k η‖ ^ 2) ≤ ENNReal.ofReal (endpointCut M k) := by
  have hIint : Integrable (fun ζ : Vel => (1 + ‖ζ‖ ^ 2) ^ (-(9 / 2 : ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by simp; norm_num)
  have hs0 : (0 : ℝ) ≤ sStar := by unfold sStar; norm_num
  have hApos : 0 ≤ endpointA := by unfold endpointA; positivity
  have hI := endpointI_nonneg
  set w : Vel → ℝ≥0∞ := fun ζ => ENNReal.ofReal (2 ^ sStar * (12 * Real.pi ^ 2) ^ sStar *
    (nk k ^ 2) ^ sStar) * Ψ k ζ ^ 2 + ENNReal.ofReal (2 ^ sStar * 2 ^ sStar *
    (1 + ‖ζ‖ ^ 2) ^ sStar) * Ψ k ζ ^ 2 with hw
  have hwm : Measurable w := by
    refine Measurable.add (measurable_const.mul ((hΨ.measurable k).pow_const 2)) ?_
    exact (ENNReal.measurable_ofReal.comp (by fun_prop)).mul ((hΨ.measurable k).pow_const 2)
  have hpt : ∀ η : Vel, ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * (‖lat k‖ ^ 2 + ‖η‖ ^ 2)) ^ sStar *
      ‖phaseCoeff u k η‖ ^ 2) ≤ w ((2 * Real.pi) • η - τ t • Kf k) := by
    intro η
    set ζ := (2 * Real.pi) • η - τ t • Kf k
    have hcoef : ‖phaseCoeff u k η‖ₑ ≤ Ψ k ζ := hu η
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    calc ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * (‖lat k‖ ^ 2 + ‖η‖ ^ 2)) ^ sStar) *
          ‖phaseCoeff u k η‖ₑ ^ 2
        ≤ ENNReal.ofReal (2 ^ sStar * ((12 * Real.pi ^ 2) ^ sStar * (nk k ^ 2) ^ sStar +
            2 ^ sStar * (1 + ‖ζ‖ ^ 2) ^ sStar)) * Ψ k ζ ^ 2 :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (sobolev_weight_le k ht η))
            (pow_le_pow_left' hcoef 2)
      _ = w ζ := by
          simp only [hw]
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2
          ring
  have hk := hΨ.l2 k
  have hsupk := hΨ.sup k
  calc ∫⁻ η, ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * (‖lat k‖ ^ 2 + ‖η‖ ^ 2)) ^ sStar *
        ‖phaseCoeff u k η‖ ^ 2)
      ≤ ∫⁻ η, w ((2 * Real.pi) • η - τ t • Kf k) := lintegral_mono hpt
    _ = ENNReal.ofReal (((2 * Real.pi) ^ 3)⁻¹) * ∫⁻ ζ, w ζ := lintegral_comp_two_pi_sub hwm _
    _ ≤ ENNReal.ofReal (((2 * Real.pi) ^ 3)⁻¹) *
        (ENNReal.ofReal (endpointA * M ^ 2 * ((nk k ^ 2) ^ sStar * ek k ^ 2)) +
          ENNReal.ofReal (endpointA * M ^ 2 * (endpointI * bk k ^ 2))) := by
        refine mul_le_mul' le_rfl ?_
        have hm1 : Measurable (fun ζ => ENNReal.ofReal (2 ^ sStar * (12 * Real.pi ^ 2) ^ sStar *
            (nk k ^ 2) ^ sStar) * Ψ k ζ ^ 2) :=
          measurable_const.mul ((hΨ.measurable k).pow_const 2)
        simp only [hw]
        rw [lintegral_add_left hm1]
        refine add_le_add ?_ ?_
        · rw [lintegral_const_mul _ ((hΨ.measurable k).pow_const 2)]
          refine (mul_le_mul' le_rfl hk).trans ?_
          rw [← ENNReal.ofReal_pow (by have := ek_pos k; positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 2 ^ sStar * (12 * Real.pi ^ 2) ^ sStar ≤ endpointA := by
            unfold endpointA
            have : (0 : ℝ) ≤ 2 ^ sStar * 2 ^ sStar := by positivity
            nlinarith
          have : 0 ≤ (nk k ^ 2) ^ sStar * (M * ek k) ^ 2 := by positivity
          calc 2 ^ sStar * (12 * Real.pi ^ 2) ^ sStar * (nk k ^ 2) ^ sStar * (M * ek k) ^ 2
              = (2 ^ sStar * (12 * Real.pi ^ 2) ^ sStar) * ((nk k ^ 2) ^ sStar * (M * ek k) ^ 2) :=
                by ring
            _ ≤ endpointA * ((nk k ^ 2) ^ sStar * (M * ek k) ^ 2) := by gcongr
            _ = _ := by ring
        · have hb := bk_pos k
          calc ∫⁻ ζ, ENNReal.ofReal (2 ^ sStar * 2 ^ sStar * (1 + ‖ζ‖ ^ 2) ^ sStar) * Ψ k ζ ^ 2
              ≤ ∫⁻ ζ, ENNReal.ofReal (endpointA * M ^ 2 * bk k ^ 2 *
                  (1 + ‖ζ‖ ^ 2) ^ (-(9 / 2 : ℝ) / 2)) := by
                refine lintegral_mono fun ζ => ?_
                have hz : 0 ≤ bracket ζ ^ (-6 : ℝ) := (bracket_rpow_neg_six_pos ζ).le
                refine (mul_le_mul' le_rfl (pow_le_pow_left' (hsupk ζ) 2)).trans ?_
                rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                refine ENNReal.ofReal_le_ofReal ?_
                rw [← weight_mul_sq ζ]
                have h1 : 2 ^ sStar * 2 ^ sStar ≤ endpointA := by
                  unfold endpointA
                  have : (0 : ℝ) ≤ 2 ^ sStar * (12 * Real.pi ^ 2) ^ sStar := by positivity
                  nlinarith
                have : 0 ≤ (1 + ‖ζ‖ ^ 2) ^ sStar * (M * bk k * bracket ζ ^ (-6 : ℝ)) ^ 2 := by
                  positivity
                calc 2 ^ sStar * 2 ^ sStar * (1 + ‖ζ‖ ^ 2) ^ sStar *
                      (M * bk k * bracket ζ ^ (-6 : ℝ)) ^ 2
                    = (2 ^ sStar * 2 ^ sStar) *
                      ((1 + ‖ζ‖ ^ 2) ^ sStar * (M * bk k * bracket ζ ^ (-6 : ℝ)) ^ 2) := by ring
                  _ ≤ endpointA * ((1 + ‖ζ‖ ^ 2) ^ sStar * (M * bk k * bracket ζ ^ (-6 : ℝ)) ^ 2) := by
                    gcongr
                  _ = _ := by ring
            _ = ENNReal.ofReal (endpointA * M ^ 2 * (endpointI * bk k ^ 2)) := by
                rw [← ofReal_integral_eq_lintegral_ofReal (hIint.const_mul _)
                  (Eventually.of_forall fun ζ => by positivity), integral_const_mul]
                congr 1
                unfold endpointI
                ring
    _ = ENNReal.ofReal (endpointCut M k) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold endpointCut
        ring

/-! ### Domination of a single mode uniformly in time -/

private theorem endpoint_bracket_le (a b : Vel) : bracket a ≤ (1 + ‖b‖) * bracket (a - b) := by
  have h1 : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
    calc ‖a‖ = ‖(a - b) + b‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hb := bracket_sq a
  have hb' := bracket_sq (a - b)
  have hp := bracket_pos a
  have hp' := bracket_pos (a - b)
  have hn := norm_nonneg b
  have hn' := norm_nonneg (a - b)
  have hsq : bracket a ^ 2 ≤ ((1 + ‖b‖) * bracket (a - b)) ^ 2 := by
    rw [mul_pow, hb, hb']
    have ha2 : ‖a‖ ^ 2 ≤ (‖a - b‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [mul_nonneg hn (sq_nonneg (‖a - b‖ - 1)), mul_nonneg hn hn',
      sq_nonneg (‖b‖ * ‖a - b‖)]
  exact (pow_le_pow_iff_left₀ hp.le (by positivity) two_ne_zero).mp hsq

private theorem endpoint_bracket_rpow_le (a b : Vel) :
    bracket (a - b) ^ (-6 : ℝ) ≤ (1 + ‖b‖) ^ 6 * bracket a ^ (-6 : ℝ) := by
  have hp := bracket_pos a
  have hp' := bracket_pos (a - b)
  have h := endpoint_bracket_le a b
  rw [Real.rpow_neg hp'.le, Real.rpow_neg hp.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast, ← div_eq_mul_inv]
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc bracket a ^ 6 ≤ ((1 + ‖b‖) * bracket (a - b)) ^ 6 :=
        pow_le_pow_left₀ hp.le h 6
    _ = _ := by rw [mul_pow]

private theorem endpoint_Kf_norm (k : Lattice) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    ‖τ t • Kf k‖ ≤ ‖Kf k‖ := by
  have hτ : |τ t| ≤ 1 := by
    unfold τ; rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  rw [norm_smul, Real.norm_eq_abs]
  calc |τ t| * ‖Kf k‖ ≤ 1 * ‖Kf k‖ := by gcongr
    _ = _ := one_mul _

/-- The real pointwise bound `|φ̂_k(η)| ≤ M b_k (1+|K_k|)⁶ ⟨2πη⟩^{-6}` of a
coefficient majorised in the moving frame at a time of the slab. -/
private theorem endpoint_coeff_le {M : ℝ} (hM : 0 ≤ M) {Ψ : Lattice → Vel → ℝ≥0∞}
    (hΨ : MajorantBounds M Ψ) (k : Lattice) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2)
    (u : Vel → Vel → ℝ) (hu : ∀ η, ‖phaseCoeff u k η‖ₑ ≤ Ψ k ((2 * Real.pi) • η - τ t • Kf k))
    (η : Vel) :
    ‖phaseCoeff u k η‖ ≤
      M * bk k * (1 + ‖Kf k‖) ^ 6 * bracket ((2 * Real.pi) • η) ^ (-6 : ℝ) := by
  have h := (hu η).trans (hΨ.sup k _)
  rw [← ofReal_norm] at h
  have hb := bk_pos k
  have h' := (ENNReal.ofReal_le_ofReal_iff (by
    have := bracket_rpow_neg_six_pos ((2 * Real.pi) • η - τ t • Kf k); positivity)).mp h
  refine h'.trans ?_
  have h1 := endpoint_bracket_rpow_le ((2 * Real.pi) • η) (τ t • Kf k)
  have h2 : (1 + ‖τ t • Kf k‖) ^ 6 ≤ (1 + ‖Kf k‖) ^ 6 :=
    pow_le_pow_left₀ (by positivity) (by linarith [endpoint_Kf_norm k ht]) 6
  have h3 := bracket_rpow_neg_six_pos ((2 * Real.pi) • η)
  calc M * bk k * bracket ((2 * Real.pi) • η - τ t • Kf k) ^ (-6 : ℝ)
      ≤ M * bk k * ((1 + ‖τ t • Kf k‖) ^ 6 * bracket ((2 * Real.pi) • η) ^ (-6 : ℝ)) := by
        gcongr
    _ ≤ M * bk k * ((1 + ‖Kf k‖) ^ 6 * bracket ((2 * Real.pi) • η) ^ (-6 : ℝ)) := by gcongr
    _ = _ := by ring

/-- The integrable majorant of a single mode. -/
private theorem endpoint_majorant_integrable (k : Lattice) :
    Integrable (fun η : Vel => (1 + 4 * Real.pi ^ 2 * ‖lat k‖ ^ 2) ^ sStar *
      (1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ (-(9 / 2 : ℝ) / 2)) := by
  have hI : Integrable (fun ζ : Vel => (1 + ‖ζ‖ ^ 2) ^ (-(9 / 2 : ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by simp; norm_num)
  have h2 := hI.comp_smul (show (2 * Real.pi) ≠ 0 by positivity)
  exact h2.const_mul _

private theorem endpoint_weight_le (k : Lattice) (η : Vel) :
    (1 + 4 * Real.pi ^ 2 * (‖lat k‖ ^ 2 + ‖η‖ ^ 2)) ^ sStar *
        (bracket ((2 * Real.pi) • η) ^ (-6 : ℝ)) ^ 2 ≤
      (1 + 4 * Real.pi ^ 2 * ‖lat k‖ ^ 2) ^ sStar *
        (1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ (-(9 / 2 : ℝ) / 2) := by
  have hs0 : (0 : ℝ) ≤ sStar := by unfold sStar; norm_num
  have hn : ‖(2 * Real.pi) • η‖ ^ 2 = 4 * Real.pi ^ 2 * ‖η‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; ring
  rw [← weight_mul_sq, ← mul_assoc]
  have h3 := bracket_rpow_neg_six_pos ((2 * Real.pi) • η)
  gcongr
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ hs0
  rw [hn]
  have : 0 ≤ 4 * Real.pi ^ 2 * ‖lat k‖ ^ 2 * (4 * Real.pi ^ 2 * ‖η‖ ^ 2) := by positivity
  nlinarith

/-! ### Dominated convergence for lattice sums -/

/-- Dominated convergence for sums over the lattice in `ℝ≥0∞`. -/
theorem endpoint_tsum_tendsto_zero {l : Filter ℝ} [l.IsCountablyGenerated]
    (a : ℝ → Lattice → ℝ≥0∞) (b : Lattice → ℝ≥0∞) (hb : ∑' k, b k ≠ ⊤)
    (hab : ∀ᶠ t in l, ∀ k, a t k ≤ b k) (ha : ∀ k, Tendsto (fun t => a t k) l (𝓝 0)) :
    Tendsto (fun t => ∑' k, a t k) l (𝓝 0) := by
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := Measure.count)
    (F := a) (f := fun _ => 0) b (Eventually.of_forall fun t => measurable_of_countable _)
    (hab.mono fun t h => ae_of_all _ h) (by rwa [lintegral_count]) (ae_of_all _ ha)
  simpa [lintegral_count] using h

/-! ### Continuity in `H^{s*}` -/

/-- **Continuity in `H^{s*}`** of a gas bounded by `C W` on the slab, continuous on
`[0,2] × ℝ⁶`, with the four Fourier estimates (4.3). -/
private theorem endpoint_sobolev_continuous {C M : ℝ} {g : Gas}
    (hs : ∀ t ∈ Icc (0 : ℝ) 2, SliceBound C t (g t))
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => g p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ))
    (hF : FourierBounds M g) :
    ∀ t₀ ∈ Icc (0 : ℝ) 2, Tendsto (fun t => phaseSobolevSq sStar (g t - g t₀))
      (𝓝[Icc 0 2] t₀) (𝓝 0) := by
  intro t₀ ht₀
  obtain ⟨Ψ, hΨ0, hdom⟩ := hF
  set M' := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  have hΨ := hΨ0.mono (le_max_left M 0)
  have hIcc : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 2] t₀, t ∈ Icc (0 : ℝ) 2 := self_mem_nhdsWithin
  -- domination of the coefficients in the moving frame
  have hdg : ∀ t ∈ Icc (0 : ℝ) 2, ∀ k η,
      ‖phaseCoeff (g t) k η‖ₑ ≤ Ψ k ((2 * Real.pi) • η - τ t • Kf k) := by
    intro t ht k η
    have := hdom k t ht ((2 * Real.pi) • η - τ t • Kf k)
    rwa [sub_add_cancel, coef, ← phaseCoeff_eq_phi] at this
  set wt : Lattice → Vel → ℝ := fun k η => (1 + 4 * Real.pi ^ 2 * (‖lat k‖ ^ 2 + ‖η‖ ^ 2)) ^ sStar
  have hwt : ∀ k η, 0 ≤ wt k η := fun k η => by positivity
  have hwtc : ∀ k, Continuous (fun η => wt k η) := fun k =>
    Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by unfold sStar; norm_num))
  set a : ℝ → Lattice → ℝ≥0∞ := fun t k => ∫⁻ η, ENNReal.ofReal (wt k η *
    ‖phaseCoeff (g t - g t₀) k η‖ ^ 2)
  change Tendsto (fun t => ∑' k, a t k) _ _
  have hsub : ∀ t ∈ Icc (0 : ℝ) 2, ∀ k η,
      phaseCoeff (g t - g t₀) k η = phaseCoeff (g t) k η - phaseCoeff (g t₀) k η :=
    fun t ht k η => endpoint_phaseCoeff_sub (hs t ht) (hs t₀ ht₀) k η
  have hmeasw : ∀ (t : ℝ), t ∈ Icc (0 : ℝ) 2 → ∀ k,
      Measurable (fun η => ENNReal.ofReal (wt k η * ‖phaseCoeff (g t) k η‖ ^ 2)) := by
    intro t ht k
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    exact (hwtc k).mul
      (((endpoint_phaseCoeff_continuous (hs t ht) k).norm).pow 2)
  refine endpoint_tsum_tendsto_zero a (fun k => 4 * ENNReal.ofReal (endpointCut M' k)) ?_ ?_ ?_
  · rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (endpointCut_nonneg M')
      (endpointCut_summable M')]
    exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  · -- uniform domination of the modes
    filter_upwards [hIcc] with t ht k
    have hpt : ∀ η, ENNReal.ofReal (wt k η * ‖phaseCoeff (g t - g t₀) k η‖ ^ 2) ≤
        2 * ENNReal.ofReal (wt k η * ‖phaseCoeff (g t) k η‖ ^ 2) +
          2 * ENNReal.ofReal (wt k η * ‖phaseCoeff (g t₀) k η‖ ^ 2) := by
      intro η
      rw [hsub t ht k η]
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
      rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by have := hwt k η; positivity) (by have := hwt k η; positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := norm_sub_le (phaseCoeff (g t) k η) (phaseCoeff (g t₀) k η)
      have hw := hwt k η
      have hx := norm_nonneg (phaseCoeff (g t) k η)
      have hy := norm_nonneg (phaseCoeff (g t₀) k η)
      have h3 : ‖phaseCoeff (g t) k η - phaseCoeff (g t₀) k η‖ ^ 2 ≤
          2 * ‖phaseCoeff (g t) k η‖ ^ 2 + 2 * ‖phaseCoeff (g t₀) k η‖ ^ 2 := by
        nlinarith [sq_nonneg (‖phaseCoeff (g t) k η‖ - ‖phaseCoeff (g t₀) k η‖),
          norm_nonneg (phaseCoeff (g t) k η - phaseCoeff (g t₀) k η)]
      nlinarith [mul_le_mul_of_nonneg_left h3 hw]
    calc a t k ≤ ∫⁻ η, (2 * ENNReal.ofReal (wt k η * ‖phaseCoeff (g t) k η‖ ^ 2) +
          2 * ENNReal.ofReal (wt k η * ‖phaseCoeff (g t₀) k η‖ ^ 2)) := lintegral_mono hpt
      _ = 2 * (∫⁻ η, ENNReal.ofReal (wt k η * ‖phaseCoeff (g t) k η‖ ^ 2)) +
          2 * (∫⁻ η, ENNReal.ofReal (wt k η * ‖phaseCoeff (g t₀) k η‖ ^ 2)) := by
        rw [lintegral_add_left ((hmeasw t ht k).const_mul _),
          lintegral_const_mul _ (hmeasw t ht k), lintegral_const_mul _ (hmeasw t₀ ht₀ k)]
      _ ≤ 2 * ENNReal.ofReal (endpointCut M' k) + 2 * ENNReal.ofReal (endpointCut M' k) := by
        gcongr
        · exact endpoint_mode_le hM' hΨ k ht (g t) (hdg t ht k)
        · exact endpoint_mode_le hM' hΨ k ht₀ (g t₀) (hdg t₀ ht₀ k)
      _ = 4 * ENNReal.ofReal (endpointCut M' k) := by ring
  · -- convergence of a single mode
    intro k
    have hL1 := endpoint_L1_tendsto hs hc ht₀
    set Bd : Vel → ℝ := fun η => 4 * (M' * bk k * (1 + ‖Kf k‖) ^ 6) ^ 2 *
      ((1 + 4 * Real.pi ^ 2 * ‖lat k‖ ^ 2) ^ sStar *
        (1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ (-(9 / 2 : ℝ) / 2))
    have hBd : Integrable Bd := (endpoint_majorant_integrable k).const_mul _
    have h := tendsto_lintegral_filter_of_dominated_convergence
      (μ := (volume : Measure Vel)) (F := fun t η => ENNReal.ofReal (wt k η *
        ‖phaseCoeff (g t - g t₀) k η‖ ^ 2)) (f := fun _ => 0)
      (fun η => ENNReal.ofReal (Bd η)) (hIcc.mono fun t ht => ?_)
      (hIcc.mono fun t ht => ae_of_all _ fun η => ?_) ?_ (ae_of_all _ fun η => ?_)
    · simpa using h
    · -- measurability
      refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
      have hcs : Continuous (fun η => phaseCoeff (g t - g t₀) k η) := by
        have : (fun η => phaseCoeff (g t - g t₀) k η) =
            fun η => phaseCoeff (g t) k η - phaseCoeff (g t₀) k η := funext (hsub t ht k)
        rw [this]
        exact (endpoint_phaseCoeff_continuous (hs t ht) k).sub
          (endpoint_phaseCoeff_continuous (hs t₀ ht₀) k)
      exact (hwtc k).mul (hcs.norm.pow 2)
    · -- domination
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hsub t ht k η]
      set X := M' * bk k * (1 + ‖Kf k‖) ^ 6 * bracket ((2 * Real.pi) • η) ^ (-6 : ℝ)
      have h1 := endpoint_coeff_le hM' hΨ k ht (g t) (hdg t ht k) η
      have h2 := endpoint_coeff_le hM' hΨ k ht₀ (g t₀) (hdg t₀ ht₀ k) η
      have h3 : ‖phaseCoeff (g t) k η - phaseCoeff (g t₀) k η‖ ≤ 2 * X :=
        (norm_sub_le _ _).trans (by linarith)
      have hX : 0 ≤ X := by
        have := bk_pos k; have := bracket_rpow_neg_six_pos ((2 * Real.pi) • η); positivity
      have h4 : ‖phaseCoeff (g t) k η - phaseCoeff (g t₀) k η‖ ^ 2 ≤ (2 * X) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h3 2
      have h5 := endpoint_weight_le k η
      have hw := hwt k η
      calc wt k η * ‖phaseCoeff (g t) k η - phaseCoeff (g t₀) k η‖ ^ 2
          ≤ wt k η * (2 * X) ^ 2 := mul_le_mul_of_nonneg_left h4 hw
        _ = 4 * (M' * bk k * (1 + ‖Kf k‖) ^ 6) ^ 2 *
            (wt k η * (bracket ((2 * Real.pi) • η) ^ (-6 : ℝ)) ^ 2) := by simp only [X]; ring
        _ ≤ Bd η := by
            simp only [Bd]
            gcongr
    · -- finiteness
      exact (hBd.lintegral_lt_top).ne
    · -- pointwise convergence
      have h0 : Tendsto (fun t => ENNReal.ofReal (wt k η) *
          (∫⁻ v, ∫⁻ x in cell, ‖g t x v - g t₀ x v‖ₑ) ^ 2) (𝓝[Icc 0 2] t₀) (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow hL1)
          (Or.inr ENNReal.ofReal_ne_top : (0 : ℝ≥0∞) ^ 2 ≠ 0 ∨ ENNReal.ofReal (wt k η) ≠ ⊤)
        simpa using this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun _ => zero_le) (fun t => ?_)
      rw [ENNReal.ofReal_mul (hwt k η), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      refine mul_le_mul' le_rfl (pow_le_pow_left' ?_ 2)
      exact endpoint_phaseCoeff_enorm_le _ k η

/-! ### The slab solution -/

private theorem endpoint_phaseSobolevSq_const_mul (s c : ℝ) (g : Vel → Vel → ℝ) :
    phaseSobolevSq s (fun x v => c * g x v) = ENNReal.ofReal (c ^ 2) * phaseSobolevSq s g := by
  unfold phaseSobolevSq
  rw [← ENNReal.tsum_mul_left]
  congr 1
  funext k
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext η
  have : phaseCoeff (fun x v => c * g x v) k η = c * phaseCoeff g k η := by
    rw [phaseCoeff_eq_phi, phaseCoeff_eq_phi, phi_const_mul]
  rw [this, ← ENNReal.ofReal_mul (sq_nonneg c), norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring_nf

/-- **Continuity of the slab solution in `H^{s*}`** on `[0,2]` (§4.4). -/
theorem endpoint_slab_sobolev_continuous {d M : ℝ} (hd : 0 < d) (hds : d ≤ ε₁)
    (hF : FourierBounds M (scale d⁻¹ (slabSol d)))
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => slabSol d p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ)) :
    ∀ t₀ ∈ Icc (0 : ℝ) 2, Tendsto (fun t => phaseSobolevSq sStar (slabSol d t - slabSol d t₀))
      (𝓝[Icc 0 2] t₀) (𝓝 0) := by
  intro t₀ ht₀
  obtain ⟨hb, -, -, -, hbd⟩ := slabSol_spec hd hds
  set g := scale d⁻¹ (slabSol d) with hg
  have hs : ∀ t ∈ Icc (0 : ℝ) 2, SliceBound 2 t (g t) := by
    intro t ht
    refine ⟨(hb.comp (measurable_const.prodMk measurable_id)).const_mul d⁻¹, fun x v => ?_⟩
    simp only [g, scale]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hd), abs_of_nonneg (hbd t ht x v).1]
    rw [inv_mul_le_iff₀ hd]
    linarith [(hbd t ht x v).2.1]
  have hcg : ContinuousOn (fun p : ℝ × Vel × Vel => g p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ) :=
    continuousOn_const.mul hc
  have h := endpoint_sobolev_continuous hs hcg hF t₀ ht₀
  have heq : ∀ t, slabSol d t - slabSol d t₀ = fun x v => d * (g t - g t₀) x v := by
    intro t
    funext x v
    simp only [g, scale, Pi.sub_apply]
    field_simp
  simp_rw [heq, endpoint_phaseSobolevSq_const_mul]
  have := ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top :
    (0 : ℝ≥0∞) ≠ 0 ∨ ENNReal.ofReal (d ^ 2) ≠ ⊤)
  simpa using this

end BoltzmannBlowup.Torus
