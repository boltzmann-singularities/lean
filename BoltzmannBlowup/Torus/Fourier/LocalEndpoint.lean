module

public import BoltzmannBlowup.Torus.Fourier.SobolevContinuity
public import BoltzmannBlowup.Torus.Fourier.CutoffTail
public import BoltzmannBlowup.Torus.Fourier.Cutoff

/-!
# The local `H⁴` endpoint (§4.4, `theo:main`)

After a smooth cutoff `χ` (periodic in position, compactly supported in
velocity) the slab solution is continuous on `[0,2]` with values in `H⁴`, the endpoint
`χ f ∈ C([0,2], H⁴)` of Theorem 1. The analytic content is `endpoint_cutoff_sobolev_gap`,
stated for an abstract gas with the bounds available for `g = f/d` and proved with the
convolution estimates of `Fourier.CutoffBase`, `Fourier.CutoffProduct` and
`Fourier.CutoffTail`; the slab solution is reduced to it by scaling
(`endpoint_slab_cutoff_sobolev`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

private theorem endpointCut_phaseSobolevSq_eq (u : Vel → Vel → ℝ) :
    phaseSobolevSq 4 u =
      ∑' k, ∫⁻ η, ENNReal.ofReal (phaseCutoffW k η ^ 4 * ‖phaseCoeff u k η‖ ^ 2) := by
  unfold phaseSobolevSq phaseCutoffW
  congr 1; funext k; congr 1; funext η
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private theorem endpointCut_sq_sub_le (w : ℝ) (a b : ℂ) :
    ENNReal.ofReal (w ^ 4 * ‖a - b‖ ^ 2) ≤
      2 * ENNReal.ofReal (w ^ 4 * ‖a‖ ^ 2) + 2 * ENNReal.ofReal (w ^ 4 * ‖b‖ ^ 2) := by
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := norm_sub_le a b
  have h0 := norm_nonneg (a - b)
  have h1 : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]
  have h4 : 0 ≤ w ^ 4 := by positivity
  nlinarith

/-- The local `H⁴` endpoint (§4.4). Let `g` be periodic, bounded by `C W` and
continuous on `[0,2] × ℝ⁶`, with the four Fourier estimates (4.3) and the coefficient
bound `|g_k(t,v)| ≤ A d_k`. Then `χ g ∈ C([0,2], H⁴)` for every smooth cutoff `χ`.
Proof: with `h = χ g(t)`, the weight `w(k,η) = 1 + 4π²(|k|²+|η|²)` satisfies
`w ≤ 5 max(w_k, w(η - τk))`. The spatial part is controlled by Plancherel in velocity
and `w_k²|h_k(v)| ≤ 1_{|v| ≤ R} (c * e)_k` with `e_j = A w_j² d_j ∈ ℓ²` (logarithmic
exponent `-67/40`); the moving-frame part by `w(ζ)²|ĥ(k,ζ+τk)| ≤ (K * G)(k,ζ)` with
`G(j,ζ) = w(ζ)² Ψ_j(2πζ) ∈ L²` (the sup bound of (4.3)) and `K = c w^{-4} ∈ L¹(ℤ³×ℝ³)`
(the decay of the coefficients of `χ`). Both majorants are independent of `t`, so the
high-frequency part of the norm is uniformly small (`phaseCutoff_E3`, `phaseCutoff_T_tendsto`); the
low-frequency part converges by dominated convergence and continuity in `L¹`. -/
private theorem endpoint_cutoff_sobolev_gap {C M A : ℝ} {g : Gas}
    (hs : ∀ t ∈ Icc (0 : ℝ) 2, SliceBound C t (g t)) (_hper : Periodic g)
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => g p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ))
    (hF : FourierBounds M g)
    (hco : ∀ t ∈ Icc (0 : ℝ) 2, ∀ k v, ‖xCoeff (g t) k v‖ ≤ A * dk k)
    (χ : Vel → Vel → ℝ) (hχ : Cutoff χ) :
    (∀ t ∈ Icc (0 : ℝ) 2, phaseSobolevSq 4 (fun x v => χ x v * g t x v) < ⊤) ∧
    ∀ t₀ ∈ Icc (0 : ℝ) 2, Tendsto
      (fun t => phaseSobolevSq 4 (fun x v => χ x v * (g t x v - g t₀ x v)))
      (𝓝[Icc 0 2] t₀) (𝓝 0) := by
  obtain ⟨R, Cχ, hχc⟩ := phaseCutoff_chi hχ
  have hCχ := phaseCutoff_C_nonneg hχc
  obtain ⟨Ψ, hΨ, hdom⟩ := hF
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have hA : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (hco 0 h0 0 0)
    have h2 := dk_pos 0
    by_contra hA; push Not at hA; nlinarith
  have hfr : ∀ t ∈ Icc (0 : ℝ) 2, ∀ j η,
      ‖phaseCoeff (g t) j η‖ₑ ≤ Ψ j ((2 * Real.pi) • η - τ t • Kf j) := by
    intro t ht j η
    have h := hdom j t ht ((2 * Real.pi) • η - τ t • Kf j)
    rw [sub_add_cancel] at h
    rw [phaseCoeff_eq_phi]; exact h
  have hE3 := fun t (ht : t ∈ Icc (0 : ℝ) 2) N =>
    phaseCutoff_E3 hχc hΨ ht (hs t ht) (hco t ht) (hfr t ht) N
  refine ⟨fun t ht => ?_, fun t₀ ht₀ => ?_⟩
  · rw [endpointCut_phaseSobolevSq_eq]
    refine lt_of_le_of_lt (le_of_eq ?_ |>.trans (hE3 t ht 0)) (phaseCutoff_T_lt_top hCχ hA hΨ 0)
    congr 1; funext k; congr 1; funext η
    have := phaseCutoff_w_pos k η
    simp [this]
  -- continuity at `t₀`
  set ĥ : ℝ → Lattice → Vel → ℂ := fun s k η => phaseCoeff (fun x v => χ x v * g s x v) k η
    with hĥ
  have hsl : ∀ s ∈ Icc (0 : ℝ) 2, SliceBound (Cχ * C) s (fun x v => χ x v * g s x v) :=
    fun s hs' => phaseCutoff_slice_mul hχc (hs s hs')
  have hcont : ∀ s ∈ Icc (0 : ℝ) 2, ∀ k, Continuous (ĥ s k) := fun s hs' k =>
    endpoint_phaseCoeff_continuous (hsl s hs') k
  have hlin : ∀ t ∈ Icc (0 : ℝ) 2, ∀ k η,
      phaseCoeff (fun x v => χ x v * (g t x v - g t₀ x v)) k η = ĥ t k η - ĥ t₀ k η := by
    intro t ht k η
    have := endpoint_phaseCoeff_sub (hsl t ht) (hsl t₀ ht₀) k η
    rw [← this]
    congr 1
    funext x v
    simp only [Pi.sub_apply]
    ring
  have hwm : ∀ k, Measurable (fun η => phaseCutoffW k η) := fun k => by unfold phaseCutoffW; fun_prop
  -- the low-frequency part
  set P : ℝ → ℝ → ℝ≥0∞ := fun N t => ∑' k, ∫⁻ η, (if N < phaseCutoffW k η then 0 else
    ENNReal.ofReal (phaseCutoffW k η ^ 4 *
      ‖phaseCoeff (fun x v => χ x v * (g t x v - g t₀ x v)) k η‖ ^ 2)) with hP
  have hL1 := endpoint_L1_tendsto hs hc ht₀
  have hP0 : ∀ N, Tendsto (P N) (𝓝[Icc 0 2] t₀) (𝓝 0) := by
    intro N
    set Fn : ℝ → Lattice × Vel → ℝ≥0∞ := fun t p => if N < phaseCutoffW p.1 p.2 then 0 else
      ENNReal.ofReal (phaseCutoffW p.1 p.2 ^ 4 *
        ‖phaseCoeff (fun x v => χ x v * (g t x v - g t₀ x v)) p.1 p.2‖ ^ 2) with hFn
    have hFm : ∀ t ∈ Icc (0 : ℝ) 2, Measurable (Fn t) := by
      intro t ht
      refine phaseCutoff_measurable_of_slices fun k => ?_
      simp only [hFn]
      refine Measurable.ite (measurableSet_lt measurable_const (hwm k)) measurable_const ?_
      simp_rw [hlin t ht k]
      refine ENNReal.measurable_ofReal.comp (((hwm k).pow_const 4).mul ?_)
      exact (((hcont t ht k).sub (hcont t₀ ht₀ k)).measurable.norm.pow_const 2)
    have hPF : ∀ t ∈ Icc (0 : ℝ) 2, P N t = ∫⁻ p, Fn t p ∂phaseCutoffν := fun t ht =>
      (phaseCutoff_lintegral_ν (hFm t ht)).symm
    -- pointwise smallness of the coefficients
    have hpt : ∀ t k η, ‖phaseCoeff (fun x v => χ x v * (g t x v - g t₀ x v)) k η‖ₑ ≤
        ENNReal.ofReal Cχ * ∫⁻ v, ∫⁻ x in cell, ‖g t x v - g t₀ x v‖ₑ := by
      intro t k η
      refine (endpoint_phaseCoeff_enorm_le _ k η).trans ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun v => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x => ?_
      rw [eNorm_mul]
      refine mul_le_mul' ?_ le_rfl
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (hχc.bound x v)
    have hev1 : ∀ᶠ t in 𝓝[Icc 0 2] t₀, ∫⁻ v, ∫⁻ x in cell, ‖g t x v - g t₀ x v‖ₑ ≤ 1 :=
      (ENNReal.tendsto_nhds_zero.mp hL1) 1 one_pos
    have hIcc : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 2] t₀, t ∈ Icc (0 : ℝ) 2 := self_mem_nhdsWithin
    set bnd : Lattice × Vel → ℝ≥0∞ := fun p =>
      ENNReal.ofReal (N ^ 8 * Cχ ^ 2) * ENNReal.ofReal ((phaseCutoffW p.1 p.2 ^ 4)⁻¹)
    have hbnd : ∫⁻ p, bnd p ∂phaseCutoffν ≠ ⊤ := by
      simp only [bnd]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top phaseCutoff_w_inv_lintegral).ne
    have hdom' : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 2] t₀, ∀ᵐ p ∂phaseCutoffν, Fn t p ≤ bnd p := by
      filter_upwards [hev1] with t ht1
      refine ae_of_all _ fun p => ?_
      simp only [hFn, bnd]
      split_ifs with hN
      · exact zero_le
      push Not at hN
      have hw := phaseCutoff_w_pos p.1 p.2
      have hc1 : ‖phaseCoeff (fun x v => χ x v * (g t x v - g t₀ x v)) p.1 p.2‖ ≤ Cχ := by
        have := (hpt t p.1 p.2).trans (mul_le_mul' le_rfl ht1)
        rw [mul_one, ← ofReal_norm] at this
        exact (ENNReal.ofReal_le_ofReal_iff hCχ).mp this
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hN0 : 0 < N := lt_of_lt_of_le hw hN
      have h8 : phaseCutoffW p.1 p.2 ^ 8 ≤ N ^ 8 := pow_le_pow_left₀ hw.le hN 8
      have hsq : ‖phaseCoeff (fun x v => χ x v * (g t x v - g t₀ x v)) p.1 p.2‖ ^ 2 ≤ Cχ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hc1 2
      calc phaseCutoffW p.1 p.2 ^ 4 *
            ‖phaseCoeff (fun x v => χ x v * (g t x v - g t₀ x v)) p.1 p.2‖ ^ 2
          ≤ phaseCutoffW p.1 p.2 ^ 4 * Cχ ^ 2 := by gcongr
        _ = phaseCutoffW p.1 p.2 ^ 8 * Cχ ^ 2 * (phaseCutoffW p.1 p.2 ^ 4)⁻¹ := by field_simp
        _ ≤ N ^ 8 * Cχ ^ 2 * (phaseCutoffW p.1 p.2 ^ 4)⁻¹ := by gcongr
    have hlim : ∀ᵐ p ∂phaseCutoffν, Tendsto (fun t => Fn t p) (𝓝[Icc (0 : ℝ) 2] t₀) (𝓝 0) := by
      refine ae_of_all _ fun p => ?_
      simp only [hFn]
      split_ifs with hN
      · exact tendsto_const_nhds
      have hn : Tendsto (fun t =>
          ‖phaseCoeff (fun x v => χ x v * (g t x v - g t₀ x v)) p.1 p.2‖ₑ)
          (𝓝[Icc (0 : ℝ) 2] t₀) (𝓝 0) := by
        have h := ENNReal.Tendsto.const_mul hL1 (Or.inr ENNReal.ofReal_ne_top :
          (0 : ℝ≥0∞) ≠ 0 ∨ ENNReal.ofReal Cχ ≠ ⊤)
        rw [mul_zero] at h
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
          (fun t => zero_le) (fun t => hpt t p.1 p.2)
      have h2 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.pow (n := 2) hn) (Or.inr ENNReal.ofReal_ne_top :
        (0 : ℝ≥0∞) ^ 2 ≠ 0 ∨ ENNReal.ofReal (phaseCutoffW p.1 p.2 ^ 4) ≠ ⊤)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h2
      refine h2.congr fun t => ?_
      rw [ENNReal.ofReal_mul (by have := phaseCutoff_w_pos p.1 p.2; positivity),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hT := tendsto_lintegral_filter_of_dominated_convergence (μ := phaseCutoffν)
      (l := 𝓝[Icc (0 : ℝ) 2] t₀) (F := Fn) (f := fun _ => 0) bnd
      (hIcc.mono fun t ht => hFm t ht)
      hdom' hbnd hlim
    simp only [lintegral_zero] at hT
    exact hT.congr' (hIcc.mono fun t ht => (hPF t ht).symm)
  -- the combination
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hε8 : (0 : ℝ≥0∞) < ε / 8 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨N, hN⟩ := ((ENNReal.tendsto_nhds_zero.mp (phaseCutoff_T_tendsto (R := R) hCχ hA hΨ))
    (ε / 8) hε8).exists
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp (hP0 N)) (ε / 2) hε2, self_mem_nhdsWithin]
    with t hPt ht
  rw [endpointCut_phaseSobolevSq_eq]
  have hsplit : ∀ k η, ENNReal.ofReal (phaseCutoffW k η ^ 4 *
      ‖phaseCoeff (fun x v => χ x v * (g t x v - g t₀ x v)) k η‖ ^ 2) ≤
      (if N < phaseCutoffW k η then 0 else ENNReal.ofReal (phaseCutoffW k η ^ 4 *
        ‖phaseCoeff (fun x v => χ x v * (g t x v - g t₀ x v)) k η‖ ^ 2)) +
      (2 * (if N < phaseCutoffW k η then ENNReal.ofReal (phaseCutoffW k η ^ 4 * ‖ĥ t k η‖ ^ 2) else 0) +
        2 * (if N < phaseCutoffW k η then ENNReal.ofReal (phaseCutoffW k η ^ 4 * ‖ĥ t₀ k η‖ ^ 2) else 0)) := by
    intro k η
    split_ifs with hN'
    · rw [zero_add, hlin t ht k η]
      exact endpointCut_sq_sub_le _ _ _
    · simp
  have hm1 : ∀ k, Measurable (fun η => if N < phaseCutoffW k η then (0 : ℝ≥0∞) else
      ENNReal.ofReal (phaseCutoffW k η ^ 4 *
        ‖phaseCoeff (fun x v => χ x v * (g t x v - g t₀ x v)) k η‖ ^ 2)) := by
    intro k
    refine Measurable.ite (measurableSet_lt measurable_const (hwm k)) measurable_const ?_
    simp_rw [hlin t ht k]
    refine ENNReal.measurable_ofReal.comp (((hwm k).pow_const 4).mul ?_)
    exact (((hcont t ht k).sub (hcont t₀ ht₀ k)).measurable.norm.pow_const 2)
  have hm2 : ∀ s ∈ Icc (0 : ℝ) 2, ∀ k, Measurable (fun η =>
      if N < phaseCutoffW k η then ENNReal.ofReal (phaseCutoffW k η ^ 4 * ‖ĥ s k η‖ ^ 2) else 0) := by
    intro s hs' k
    refine Measurable.ite (measurableSet_lt measurable_const (hwm k)) ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp (((hwm k).pow_const 4).mul
      ((hcont s hs' k).measurable.norm.pow_const 2))
  calc ∑' k, ∫⁻ η, ENNReal.ofReal (phaseCutoffW k η ^ 4 *
        ‖phaseCoeff (fun x v => χ x v * (g t x v - g t₀ x v)) k η‖ ^ 2)
      ≤ ∑' k, ∫⁻ η, ((if N < phaseCutoffW k η then 0 else ENNReal.ofReal (phaseCutoffW k η ^ 4 *
        ‖phaseCoeff (fun x v => χ x v * (g t x v - g t₀ x v)) k η‖ ^ 2)) +
      (2 * (if N < phaseCutoffW k η then ENNReal.ofReal (phaseCutoffW k η ^ 4 * ‖ĥ t k η‖ ^ 2) else 0) +
        2 * (if N < phaseCutoffW k η then ENNReal.ofReal (phaseCutoffW k η ^ 4 * ‖ĥ t₀ k η‖ ^ 2)
          else 0))) := tsum_le_tsum fun k => lintegral_mono fun η => hsplit k η
    _ = P N t + (2 * ∑' k, ∫⁻ η, (if N < phaseCutoffW k η then
          ENNReal.ofReal (phaseCutoffW k η ^ 4 * ‖ĥ t k η‖ ^ 2) else 0)) +
        2 * ∑' k, ∫⁻ η, (if N < phaseCutoffW k η then
          ENNReal.ofReal (phaseCutoffW k η ^ 4 * ‖ĥ t₀ k η‖ ^ 2) else 0) := by
        rw [add_assoc, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add, ← tsum_add]
        congr 1; funext k
        rw [lintegral_add_left (hm1 k), lintegral_add_left ((hm2 t ht k).const_mul 2),
          lintegral_const_mul _ (hm2 t ht k), lintegral_const_mul _ (hm2 t₀ ht₀ k)]
    _ ≤ ε / 2 + 2 * (ε / 8) + 2 * (ε / 8) := by
        gcongr
        · exact (hE3 t ht N).trans hN
        · exact (hE3 t₀ ht₀ N).trans hN
    _ ≤ ε := by
        rw [add_assoc, ← two_mul, ← mul_assoc]
        have : (2 : ℝ≥0∞) * 2 * (ε / 8) = ε / 2 := by
          rw [show (2 : ℝ≥0∞) * 2 = 4 by norm_num, ENNReal.div_eq_inv_mul,
            ENNReal.div_eq_inv_mul, ← mul_assoc]
          congr 1
          rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num),
            mul_comm (2 : ℝ≥0∞)⁻¹, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num)
              (by norm_num), one_mul]
        rw [this, ENNReal.add_halves]

private theorem endpointCut_phaseSobolevSq_const_mul (s c : ℝ) (g : Vel → Vel → ℝ) :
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

/-- **The local `H⁴` endpoint** for the slab solution on `[0,2]` (§4.4). -/
theorem endpoint_slab_cutoff_sobolev {d M : ℝ} (hd : 0 < d) (hds : d ≤ ε₁)
    (hF : FourierBounds M (scale d⁻¹ (slabSol d)))
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => slabSol d p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ))
    (χ : Vel → Vel → ℝ) (hχ : Cutoff χ) :
    (∀ t ∈ Icc (0 : ℝ) 2, phaseSobolevSq 4 (fun x v => χ x v * slabSol d t x v) < ⊤) ∧
    ∀ t₀ ∈ Icc (0 : ℝ) 2, Tendsto
      (fun t => phaseSobolevSq 4 (fun x v => χ x v * (slabSol d t x v - slabSol d t₀ x v)))
      (𝓝[Icc 0 2] t₀) (𝓝 0) := by
  obtain ⟨hb, -, -, hper, hbd⟩ := slabSol_spec hd hds
  set g := scale d⁻¹ (slabSol d) with hg
  set M' := max M 0
  have hF' : FourierBounds M' (scale d⁻¹ (slabSol d)) := by
    obtain ⟨Ψ, hΨ, hdom⟩ := hF
    exact ⟨Ψ, hΨ.mono (le_max_left _ _), hdom⟩
  have hs : ∀ t ∈ Icc (0 : ℝ) 2, SliceBound 2 t (g t) := by
    intro t ht
    refine ⟨(hb.comp (measurable_const.prodMk measurable_id)).const_mul d⁻¹, fun x v => ?_⟩
    simp only [g, scale]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hd), abs_of_nonneg (hbd t ht x v).1]
    rw [inv_mul_le_iff₀ hd]
    linarith [(hbd t ht x v).2.1]
  have hpg : Periodic g := fun t x v k => by simp only [g, scale]; rw [hper t x v k]
  have hcg : ContinuousOn (fun p : ℝ × Vel × Vel => g p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ) :=
    continuousOn_const.mul hc
  have hco : ∀ t ∈ Icc (0 : ℝ) 2, ∀ k v, ‖xCoeff (g t) k v‖ ≤ M' * dk k := by
    intro t ht k v
    have h := xCoeff_bound_of_fourierBounds hd hds (le_max_right M 0) hF' hc t ht k v
    have : xCoeff (g t) k v = d⁻¹ * xCoeff (slabSol d t) k v := xCoeff_const_mul _ _ k v
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hd.le),
      inv_mul_le_iff₀ hd]
    linarith
  obtain ⟨h1, h2⟩ := endpoint_cutoff_sobolev_gap hs hpg hcg hF' hco χ hχ
  have heq1 : ∀ t, (fun x v => χ x v * slabSol d t x v) =
      fun x v => d * (χ x v * g t x v) := by
    intro t; funext x v; simp only [g, scale]; field_simp
  have heq2 : ∀ t t₀, (fun x v => χ x v * (slabSol d t x v - slabSol d t₀ x v)) =
      fun x v => d * (χ x v * (g t x v - g t₀ x v)) := by
    intro t t₀; funext x v; simp only [g, scale]; field_simp
  refine ⟨fun t ht => ?_, fun t₀ ht₀ => ?_⟩
  · rw [heq1, endpointCut_phaseSobolevSq_const_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h1 t ht)
  · simp_rw [heq2, endpointCut_phaseSobolevSq_const_mul]
    have := ENNReal.Tendsto.const_mul (h2 t₀ ht₀) (Or.inr ENNReal.ofReal_ne_top :
      (0 : ℝ≥0∞) ≠ 0 ∨ ENNReal.ofReal (d ^ 2) ≠ ⊤)
    simpa using this

end BoltzmannBlowup.Torus
