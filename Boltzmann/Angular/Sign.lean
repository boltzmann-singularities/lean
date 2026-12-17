module

public import Boltzmann.Angular.Profile
public import Boltzmann.Angular.Gradient

/-!
# The sign of J on the tail

In §2, after `eq:slow` (2.2), the free density gives a negative angular
integral of size ε B(r). `Angular.slow_error` costs only ε² B(r) for
replacing the free density. `Angular.slow_sign` chooses the amplitude
threshold and the phase radius independently of the truncation.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Angular

open MeasureTheory Set Filter Metric

variable {p γ s t ε r : ℝ} {N : Bool} {K : ℕ} {f g : Gas} {C : ℕ → ℝ}
  (L : AngularLaw s N)

/-- At a fixed radius, compactness gives integrability from two phase
derivatives without a quantitative bound on their size. -/
theorem integrable_of_smooth {F : Vel × Vel → ℝ} (hF : ContDiff ℝ 2 F)
    (hγ : -3 < γ) (hγ' : γ ≤ 1) (hr : 0 ≤ r) (z : Vel × Vel) (e : Vel) :
    Integrable (increment γ F z r e) L.μ := by
  have hc := isCompact_closedBall z r
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hF.continuous.continuousOn
  have hd := hF.continuous_iteratedFDeriv (m := 2) (by norm_num)
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hd.continuousOn
  have hloc : LocalBound F z r (max M B) := by
    refine ⟨hF, fun y hy => ?_, fun y hy => ?_⟩
    · exact le_max_of_le_left (hM y (by rwa [mem_closedBall, dist_eq_norm]))
    · exact le_max_of_le_right (hB y (by rwa [mem_closedBall, dist_eq_norm]))
  exact integrable_increment L hloc hγ hγ' hr e

/-- Linearity on differences of smooth functions. This must be established
before separating integrals for a non-cutoff kernel. -/
theorem slow_sub (hf : ContDiff ℝ 2 (slice f t)) (hg : ContDiff ℝ 2 (slice g t))
    (hγ : -3 < γ) (hγ' : γ ≤ 1) (hr : 0 ≤ r) (x v e : Vel) :
    slow γ L.μ ((f - g) t x) v r e =
      slow γ L.μ (f t x) v r e - slow γ L.μ (g t x) v r e := by
  rw [slow_slice, slow_slice, slow_slice, ← integral_sub
    (integrable_of_smooth L hf hγ hγ' hr _ _) (integrable_of_smooth L hg hγ hγ' hr _ _)]
  apply integral_congr_ae
  filter_upwards with ρ
  have hh : average (slice (f - g) t) (x, v) (r * ρ) e =
      average (slice f t) (x, v) (r * ρ) e - average (slice g t) (x, v) (r * ρ) e := by
    exact integral_sub (integrable_average hf.continuous _ _ _)
      (integrable_average hg.continuous _ _ _)
  simp only [increment, hh, smul_eq_mul]
  change _ - (slice f t (x,v) - slice g t (x,v)) = _
  ring

/-- Integrated free sign with the coefficient of §2. The central
value accounts for the multiplier in the Schwartz approximation. -/
theorem profile_slow_explicit (hp : Parameters p γ s N) (hg : IsProfile p ε g)
    (hε : 0 < ε) (ht : t ≤ 1) (hr : 1 ≤ r) (e : Vel) :
    g t 0 0 * (1 - (2 : ℝ) ^ (-(p - 3 - γ) / 2)) * L.μ.real (Icc (1 / r) 1) ≤
      -slow γ L.μ (g t 0) 0 r e := by
  have hr' := zero_lt_one.trans_le hr
  have h := integrable_of_smooth L (hg.smooth t) hp.γ_gt hp.γ_le hr'.le (0, 0) e
  have hi : IntegrableOn
      (fun _ : ℝ => -(g t 0 0 * (1 - (2 : ℝ) ^ (-(p - 3 - γ) / 2)))) (Icc (1 / r) 1) L.μ :=
    integrableOn_const (L.finite_outer_closed (by positivity)).ne
  have hu := integral_mono_ae h (hi.integrable_indicator measurableSet_Icc)
    (L.ae_mem.mono fun _ hρ => profile_increment_explicit hp hg hε ht hr hρ e)
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul] at hu
  rw [slow_slice]
  linarith only [hu]

/-- The free contribution at the origin with the exact coefficient
stated immediately after `eq:slow`. -/
theorem free_slow_explicit (hp : Parameters p γ s N)
    (hε : 0 < ε) (ht : t ≤ 1) (hr : 1 ≤ r) (e : Vel) :
    slow γ L.μ (free p ε t 0) 0 r e ≤
      -ε * (1 - (2 : ℝ) ^ (-(p - 3 - γ) / 2)) * L.μ.real (Icc (1 / r) 1) := by
  have h := profile_slow_explicit L hp (Or.inl rfl) hε ht hr e
  rw [free_centre] at h
  linarith only [h]

/-- Integrated free sign, uniform for both profiles, before applying
the asymptotic evaluation of the tail mass. -/
theorem profile_slow (hp : Parameters p γ s N) (hg : IsProfile p ε g)
    (hε : 0 < ε) (ht : t ≤ 1) (hr : 1 ≤ r) (e : Vel) :
    ε / 8 * L.μ.real (Icc (1 / r) 1) ≤ -slow γ L.μ (g t 0) 0 r e := by
  exact (mul_le_mul_of_nonneg_right (hg.centre_gap hp hε t) measureReal_nonneg).trans
    (profile_slow_explicit L hp hg hε ht hr e)

/-- The nonlinear correction in `eq:approx` costs one extra power of ε in
the full angular integral, with a uniform constant for both profiles. -/
theorem slow_error (hp : Parameters p γ s N) (K : ℕ) (C : ℕ → ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {ε : ℝ} {f g : Gas}, PhaseRegular K f →
      Approximation p ε K C f g → IsProfile p ε g → 0 < ε →
      ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 2 → ∀ {r : ℝ}, 0 ≤ r → ∀ e x v : Vel,
        |slow γ L.μ (f t x) v r e - slow γ L.μ (g t x) v r e| ≤
          B * ε ^ 2 * slowWeight s N r := by
  obtain ⟨B, hB, h⟩ := L.cost_bound
  have hC := phaseConstant_pos C
  refine ⟨8 * phaseConstant C * B, by positivity, fun {ε f g} hf ha hg hε {t} ht {r} hr e x v => ?_⟩
  have hp' : 0 ≤ p := by linarith [hp.p_gt]
  have hF := ((phaseBounds_of_approximation hp' hf ha hε ht).localBound (x, v) r).smooth
  have hloc : LocalBound (slice (f - g) t) (x, v) r (phaseConstant C * ε ^ 2) := by
    refine ⟨hF.sub (hg.smooth t), fun y _ => ?_, fun y _ => ?_⟩
    · simpa only [norm_iteratedFDeriv_zero] using
        (phase_uniform hp' ha hε ht (show 0 ≤ 3 by decide) y).2
    · exact (phase_uniform hp' ha hε ht (show 2 ≤ 3 by decide) y).2
  rw [← slow_sub L hF (hg.smooth t) hp.γ_gt hp.γ_le hr, slow_slice, ← Real.norm_eq_abs]
  refine (norm_integral_increment_le L h hloc hp.γ_gt hp.γ_le hr e).trans_eq ?_
  ring


/-- Uniform lower bound on −J for large relative velocity and phase points
near zero. The constants apply on all of [0,1] and to every R ≥ 2 in the
last corollary. -/
theorem slow_sign (hp : Parameters p γ s N) (K : ℕ) (C : ℕ → ℝ) :
    ∃ ε₀ δ₀ R₀ c : ℝ, 0 < ε₀ ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 1 ≤ R₀ ∧ 0 < c ∧
      ∀ {ε : ℝ} {f g : Gas}, PhaseRegular K f → Approximation p ε K C f g →
        (g = free p ε ∨ ∃ R : ℝ, 2 ≤ R ∧ g = truncated p ε R) → 0 < ε → ε ≤ ε₀ →
        ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ x v : Vel, ‖x‖ + ‖v‖ ≤ δ₀ →
        ∀ {r : ℝ}, R₀ ≤ r → ∀ e : Vel, c * ε * slowWeight s N r ≤ -slow γ L.μ (f t x) v r e := by
  obtain ⟨B, hB, herr⟩ := slow_error L hp K C
  obtain ⟨D, hD, hlip⟩ := slow_lipschitz L hp K C
  obtain ⟨c, hc, htail⟩ := L.tail_lower
  obtain ⟨R, hR⟩ := eventually_atTop.mp htail
  refine ⟨c / (32 * B), min 1 (c / (32 * D)), max 1 R, c / 16, by positivity,
    by positivity, min_le_left _ _, le_max_left _ _, by positivity,
    fun {ε f g} hf ha hg hε hε' {t} ht x v hxv {r} hr e => ?_⟩
  have hr' := (le_max_left _ _).trans hr
  have hr₀ := zero_le_one.trans hr'
  have ht' : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1, ht.2.trans (by norm_num)⟩
  have hw := slowWeight_pos s N hr₀
  have ht₀ := mul_le_mul_of_nonneg_left (hR r ((le_max_right _ _).trans hr))
    (by positivity : 0 ≤ ε / 8)
  have hfree := ht₀.trans (profile_slow L hp hg hε ht.2 hr' e)
  have he := (le_abs_self _).trans (herr hf ha hg hε ht' hr₀ e 0 0)
  have hd := (le_abs_self _).trans (hlip hf ha hε ht' hr₀ e x v)
  have he' := mul_le_mul_of_nonneg_right
    ((le_div_iff₀ (by positivity : 0 < 32 * B)).mp hε')
    (mul_nonneg hε.le hw.le)
  have hd' := mul_le_mul_of_nonneg_right
    ((le_div_iff₀ (by positivity : 0 < 32 * D)).mp (hxv.trans (min_le_right _ _)))
    (mul_nonneg hε.le hw.le)
  linarith only [hfree, he, hd, he', hd']

end Boltzmann.Angular
