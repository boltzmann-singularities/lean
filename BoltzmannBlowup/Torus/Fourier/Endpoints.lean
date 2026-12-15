module

public import BoltzmannBlowup.Torus.Fourier.Estimates
public import BoltzmannBlowup.Torus.Fourier.Sobolev
public import BoltzmannBlowup.Torus.Fourier.Inversion
public import BoltzmannBlowup.Torus.Conservation.Continuity
public import BoltzmannBlowup.Torus.Fourier.HolderEndpoint
public import BoltzmannBlowup.Torus.Fourier.LocalEndpoint

/-!
# Spatial regularity at the focusing time: the endpoints (§4.4, `sec:trace`)

From the four Fourier estimates (4.3), `eq:four` (`slab_fourierBounds`), we derive the
three endpoint assertions of Theorem 1 (`theo:main`) for the slab solution on `[0,2]`:

* `f ∈ C([0,2], H^{s*})`, `s* = 15/4` (§4.4, first paragraph);
* the uniform bound `sup_{t,v} ‖f(t,·,v)‖_{C^{2,1/2}} ≲ d`, through the
  coefficient bound `|f_k(t,v)| ≲ d d_k` (`slab_xCoeff_bound`);
* `χ f ∈ C([0,2], H⁴)` for every smooth cutoff `χ`.

The finiteness of the `H^{s*}` norm is proved here directly from the
`L²` and weighted supremum bounds and the lattice sums
`∑ n_k^{2s*} e_k² < ∞`, `∑ b_k² < ∞`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannBlowup.Torus

/-! ### Inputs from the other parts of the proof -/

/-- Joint continuity of the slab solution on `[0,2] × ℝ⁶` (from `Torus/Conservation/Continuity.lean`). -/
theorem slab_continuousOn_exists : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ∀ d : ℝ, 0 < d → d ≤ ε →
    ContinuousOn (fun p : ℝ × Vel × Vel => slabSol d p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ) :=
  ⟨ε₁, ε₁_pos, le_rfl, fun _ hd hds => slabSol_continuousOn hd hds⟩

/-- The Hölder endpoint for Fourier series (§4.4). A continuous
`ℤ³`-periodic function whose Fourier coefficients are bounded by `A d_k`
equals its absolutely convergent Fourier series, is `C²`, and its
`C^{2,1/2}` norm is `O(A)`, by `∑_k |k|² min(1, h|k|) d_k ≲ h^{1/2}`
(`Torus/Fourier/HolderEndpoint.lean`). -/
private theorem holder_of_coeff : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Vel → ℝ, Continuous u →
    (∀ x (k : Lattice), u (x + lat k) = u x) → ∀ A : ℝ, 0 ≤ A →
    (∀ k, ‖xCoeff (fun x _ => u x) k 0‖ ≤ A * dk k) →
    ContDiff ℝ 2 u ∧ holderNorm (1 / 2) univ u ≤ ENNReal.ofReal (C * A) :=
  endpoint_holder_of_coeff

/-- Continuity in `H^{s*}` (§4.4, `Torus/Fourier/SobolevContinuity.lean`). With (4.3) the weighted coefficients
are dominated uniformly (`∑ n_k^{2s*} e_k² < ∞`, `∑ ∫ ⟨ζ⟩^{2s*} Φ_k² < ∞`),
and the moving-frame coefficients are continuous in time by continuity
along free lines; dominated convergence and the continuity of the shear
give the limit. -/
private theorem slab_sobolev_continuous {d M : ℝ} (hd : 0 < d) (hds : d ≤ ε₁)
    (hF : FourierBounds M (scale d⁻¹ (slabSol d)))
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => slabSol d p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ)) :
    ∀ t₀ ∈ Icc (0 : ℝ) 2, Tendsto (fun t => phaseSobolevSq sStar (slabSol d t - slabSol d t₀))
      (𝓝[Icc 0 2] t₀) (𝓝 0) :=
  endpoint_slab_sobolev_continuous hd hds hF hc

/-- The local `H⁴` endpoint (§4.4). After a smooth compact velocity
cutoff the spatial derivatives through order four are continuous in time
with values in `L²` (`|f_k(t,v)| ≲ d d_k` and `∑ n_k^8 d_k² < ∞`), and the
moving-frame velocity derivatives through order four are controlled by the
weighted supremum bound; Plancherel in the moving frame gives `χ f ∈ C([0,2], H⁴)`
(`Torus/Fourier/LocalEndpoint.lean`). -/
private theorem slab_cutoff_sobolev {d M : ℝ} (hd : 0 < d) (hds : d ≤ ε₁)
    (hF : FourierBounds M (scale d⁻¹ (slabSol d)))
    (hc : ContinuousOn (fun p : ℝ × Vel × Vel => slabSol d p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ))
    (χ : Vel → Vel → ℝ) (hχ : Cutoff χ) :
    (∀ t ∈ Icc (0 : ℝ) 2, phaseSobolevSq 4 (fun x v => χ x v * slabSol d t x v) < ⊤) ∧
    ∀ t₀ ∈ Icc (0 : ℝ) 2, Tendsto
      (fun t => phaseSobolevSq 4 (fun x v => χ x v * (slabSol d t x v - slabSol d t₀ x v)))
      (𝓝[Icc 0 2] t₀) (𝓝 0) :=
  endpoint_slab_cutoff_sobolev hd hds hF hc χ hχ

/-! ### Scaling -/

private theorem phaseCoeff_const_mul (c : ℝ) (g : Vel → Vel → ℝ) (k : Lattice) (η : Vel) :
    phaseCoeff (fun x v => c * g x v) k η = c * phaseCoeff g k η := by
  rw [phaseCoeff_eq_phi, phaseCoeff_eq_phi, phi_const_mul]

private theorem phaseSobolevSq_const_mul (s c : ℝ) (g : Vel → Vel → ℝ) :
    phaseSobolevSq s (fun x v => c * g x v) = ENNReal.ofReal (c ^ 2) * phaseSobolevSq s g := by
  unfold phaseSobolevSq
  rw [← ENNReal.tsum_mul_left]
  congr 1
  funext k
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext η
  rw [phaseCoeff_const_mul, ← ENNReal.ofReal_mul (sq_nonneg c), norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring_nf

private theorem slabSol_eq_scale {d : ℝ} (hd : d ≠ 0) (t : ℝ) :
    slabSol d t = fun x v => d * scale d⁻¹ (slabSol d) t x v := by
  funext x v
  simp only [scale]
  rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]

/-! ### The endpoints -/

/-- The corollary of (4.3): `|f_k(t,v)| ≤ C d d_k` uniformly in `t ∈ [0,2]` and `v`,
i.e. `|g_k(t,v)| ≲ d_k` for `g = f/d`. -/
theorem slab_xCoeff_bound : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ d : ℝ, 0 < d → d ≤ ε → ∀ t ∈ Icc (0 : ℝ) 2, ∀ k v,
      ‖xCoeff (slabSol d t) k v‖ ≤ C * d * dk k := by
  obtain ⟨εF, hεF, hεF₁, M, hM, hF⟩ := slab_fourierBounds
  obtain ⟨εC, hεC, -, hcont⟩ := slab_continuousOn_exists
  refine ⟨min εF εC, lt_min hεF hεC, (min_le_left _ _).trans hεF₁, M, hM, fun d hd hdε => ?_⟩
  have hdF : d ≤ εF := hdε.trans (min_le_left _ _)
  exact xCoeff_bound_of_fourierBounds hd (hdF.trans hεF₁) hM (hF d hd hdF)
    (hcont d hd (hdε.trans (min_le_right _ _)))

/-- The endpoint assertions of Theorem 1 on `[0,2]` for the slab solution:
`f ∈ C([0,2], H^{s*})`, the `C²` regularity in position with the uniform
`C^{2,1/2}` bound `≲ d`, whose constant does not depend on `d`, and
`χ f ∈ C([0,2], H⁴)` for smooth cutoffs. -/
theorem slab_fourier_endpoints : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ∃ C : ℝ, ∀ d : ℝ, 0 < d → d ≤ ε →
    ((∀ t ∈ Icc (0 : ℝ) 2, phaseSobolevSq sStar (slabSol d t) < ⊤) ∧
      ∀ t₀ ∈ Icc (0 : ℝ) 2, Tendsto (fun t => phaseSobolevSq sStar (slabSol d t - slabSol d t₀))
        (𝓝[Icc 0 2] t₀) (𝓝 0)) ∧
    (∀ t ∈ Icc (0 : ℝ) 2, ∀ v, ContDiff ℝ 2 (fun x => slabSol d t x v) ∧
      holderNorm (1 / 2) univ (fun x => slabSol d t x v) ≤ ENNReal.ofReal (C * d)) ∧
    ∀ χ, Cutoff χ →
      (∀ t ∈ Icc (0 : ℝ) 2, phaseSobolevSq 4 (fun x v => χ x v * slabSol d t x v) < ⊤) ∧
      ∀ t₀ ∈ Icc (0 : ℝ) 2, Tendsto
        (fun t => phaseSobolevSq 4 (fun x v => χ x v * (slabSol d t x v - slabSol d t₀ x v)))
        (𝓝[Icc 0 2] t₀) (𝓝 0) := by
  obtain ⟨εF, hεF, hεF₁, M, hM, hF⟩ := slab_fourierBounds
  obtain ⟨εC, hεC, -, hcont⟩ := slab_continuousOn_exists
  obtain ⟨CH, hCH, hhol⟩ := holder_of_coeff
  refine ⟨min εF εC, lt_min hεF hεC, (min_le_left _ _).trans hεF₁, CH * M, fun d hd hdε => ?_⟩
  have hdF : d ≤ εF := hdε.trans (min_le_left _ _)
  have hds : d ≤ ε₁ := hdF.trans hεF₁
  have hFd := hF d hd hdF
  have hc := hcont d hd (hdε.trans (min_le_right _ _))
  refine ⟨⟨fun t ht => ?_, slab_sobolev_continuous hd hds hFd hc⟩, fun t ht v => ?_,
    slab_cutoff_sobolev hd hds hFd hc⟩
  · rw [slabSol_eq_scale hd.ne' t, phaseSobolevSq_const_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (sobolev_lt_top_of_fourierBounds hFd t ht)
  · have hu : Continuous (fun x => slabSol d t x v) :=
      hc.comp_continuous (f := fun x : Vel => (t, x, v)) (by fun_prop)
        (fun x => ⟨ht, mem_univ _⟩)
    have hper : ∀ x (k : Lattice), slabSol d t (x + lat k) v = slabSol d t x v :=
      fun x k => (slabSol_spec hd hds).2.2.2.1 t x v k
    have hA : 0 ≤ M * d := by positivity
    obtain ⟨h2, hb⟩ :=
      hhol _ hu hper (M * d) hA fun k => xCoeff_bound_of_fourierBounds hd hds hM hFd hc t ht k v
    exact ⟨h2, hb.trans (le_of_eq (by ring_nf))⟩

end BoltzmannBlowup.Torus
