module

public import BoltzmannBlowup.Spatial.Fourth
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# From the parallel lines to unboundedness in §2

Take the trace `u t r = f(t,r e₁,0)`. The input `ParallelExpansion` is a
quantitative version of the derivative estimate following `eq:profile`, after fixing
a small positive datum size. The common prefactor may depend on the scale.

`hard_spatial_unbounded` is a conditional scalar test with a supplied
fifth-difference estimate. For the H⁹ to mixed H⁶ example of Remark 2
(`rem:sobolev`), see `hard_sphere_blowup` in `MainTheorem`.
`constant_spatial_unbounded` uses the third-order
mean value estimate and concludes unboundedness of the actual third derivative
of the trace. Neither statement requires a fixed choice of the large endpoint.

§2.8, `eq:difference` (2.10).
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace BoltzmannBlowup

/-- The samples at zero velocity for mesh size τ^b. -/
def lineSamples (u : ℝ → ℝ → ℝ) (b τ : ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  u s (j * τ ^ b)

/-- Uniform derivative expansion on an entire time slab. The leading
centre and off-axis coefficients are A and B. The common factor K includes
the logarithmic power and is bounded below independently of τ. -/
def ParallelExpansion (u : ℝ → ℝ → ℝ) (m : ℕ) (b A B : ℝ) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ᶠ τ in 𝓝[>] (0 : ℝ),
    ∃ K ε : ℝ, k ≤ K ∧ 0 ≤ ε ∧ 32 * ε ≤ K * (A - B) / 2 ∧
      ∃ g : ℕ → ℝ → ℝ,
        (∀ j ≤ m, ∀ s ∈ Icc (1 - τ) (1 - τ / 2),
          HasDerivAt (lineSamples u b τ j) (g j s) s) ∧
        (∀ s ∈ Ioo (1 - τ) (1 - τ / 2), |g 0 s + K * A| ≤ ε) ∧
        (∀ s ∈ Ioo (1 - τ) (1 - τ / 2), ∀ j : ℕ, 0 < j → j ≤ m →
          |g j s + K * B| ≤ ε)

/-- Each sufficiently small slab contains a difference larger than any
fixed multiple of τ^p, for p > 1. -/
theorem large_spatial_differences {u : ℝ → ℝ → ℝ} {m : ℕ}
    {Δ : (ℕ → ℝ) → ℝ} {b A B p : ℝ}
    (hm : (m = 3 ∧ Δ = thirdDiff) ∨ (m = 4 ∧ Δ = fourthDiff) ∨ (m = 5 ∧ Δ = fifthDiff))
    (hgap : B < A) (hp : 1 < p) (hexp : ParallelExpansion u m b A B) (M : ℝ) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∃ t ∈ Icc (1 - τ) (1 - τ / 2),
      τ ^ p * M < |Δ (fun j => lineSamples u b τ j t)| := by
  obtain ⟨k, hk, h⟩ := hexp
  let F := fun τ t => |Δ (fun j => lineSamples u b τ j t)|
  let N := fun τ => max (F τ (1 - τ)) (F τ (1 - τ / 2)) / τ ^ p
  have hpos : 0 < k * (A - B) / 8 :=
    div_pos (mul_pos hk (sub_pos.mpr hgap)) (by norm_num)
  have hlim : Tendsto N (𝓝[>] (0 : ℝ)) atTop := by
    apply endpoint_norm_tendsto hpos hp
    filter_upwards [h, eventually_mem_nhdsWithin] with τ hτ ht
    change 0 < τ at ht
    obtain ⟨K, ε, hK, hε, hE, g, hd, hc, ho⟩ := hτ
    have hab : 1 - τ < 1 - τ / 2 := by linarith
    have hK' := mul_le_mul_of_nonneg_right hK (sub_pos.mpr hgap).le
    have hw : 0 < τ ^ p := Real.rpow_pos_of_pos ht p
    unfold N F
    rw [mul_div_cancel₀ _ hw.ne']
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine le_trans ?_ (third_endpoint hab hd hc ho)
      have hD : k * (A - B) / 2 ≤ K * A - K * B - 8 * ε := by
        linarith only [hK', hE, hε]
      linarith only [mul_le_mul_of_nonneg_right hD ht.le]
    · refine le_trans ?_ (fourth_endpoint hab hd hc ho)
      have hD : k * (A - B) / 2 ≤ K * A - K * B - 16 * ε := by
        linarith only [hK', hE, hε]
      linarith only [mul_le_mul_of_nonneg_right hD ht.le]
    · refine le_trans ?_ (fifth_endpoint hab hd hc ho)
      have hD : k * (A - B) / 2 ≤ K * A - K * B - 32 * ε := by
        linarith only [hK', hE]
      linarith only [mul_le_mul_of_nonneg_right hD ht.le]
  filter_upwards [hlim.eventually (eventually_gt_atTop M), eventually_mem_nhdsWithin]
    with τ hτ ht
  change 0 < τ at ht
  have hmax : τ ^ p * M < max (F τ (1 - τ)) (F τ (1 - τ / 2)) := by
    rw [mul_comm]
    exact (lt_div_iff₀ (Real.rpow_pos_of_pos ht p)).mp hτ
  have hab : 1 - τ ≤ 1 - τ / 2 := by linarith
  rcases lt_max_iff.mp hmax with ha | hb
  · exact ⟨_, ⟨le_rfl, hab⟩, ha⟩
  · exact ⟨_, ⟨hab, le_rfl⟩, hb⟩

/-- The hard-sphere limsup conclusion from the derivative expansion
and the embedding estimate with a uniform positive constant C. -/
theorem hard_spatial_unbounded {u : ℝ → ℝ → ℝ} {N : ℝ → ℝ} {C : ℝ}
    (hC : 0 < C)
    (hexp : ParallelExpansion u 5 (47/200)
      ((1 / (1 + 1 / 3) : ℝ) ^ (1 - 9 / 10 : ℝ))
      (((47 / 200 : ℝ) / (1 / 3)) ^ (1 - 9 / 10 : ℝ)))
    (hu : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (1 - τ) (1 - τ / 2),
      |fifthDiff (fun j => lineSamples u (47/200) τ j t)| ≤
        τ ^ ((47 / 200 : ℝ) * (9 / 2)) * (C * N t)) :
    ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1, M < N t := by
  intro δ hδ M
  have hl := large_spatial_differences (Δ := fifthDiff) (.inr (.inr ⟨rfl, rfl⟩))
    spatial_coefficient_gaps.1 spatial_exponents.1 hexp (C * M)
  have hs : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < δ := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)
  have h : ∀ᶠ _τ in 𝓝[>] (0 : ℝ), ∃ t ∈ Ioo (1 - δ) 1, M < N t := by
    filter_upwards [hl, hu, hs, eventually_mem_nhdsWithin] with τ hτ hupper hsmall ht
    change 0 < τ at ht
    obtain ⟨t, htime, hc⟩ := hτ
    refine ⟨t, ⟨by linarith [htime.1], by linarith [htime.2]⟩, ?_⟩
    exact lt_of_mul_lt_mul_left
      (lt_of_mul_lt_mul_left (hc.trans_le (hupper t htime)) (Real.rpow_nonneg ht.le _)) hC.le
  exact h.exists.choose_spec

/-- For every space-time neighbourhood and threshold, the third spatial
derivative on the trace exceeds that threshold in absolute value. The
upper estimate is the third-order mean value inequality on the stencil. -/
theorem constant_spatial_unbounded {u : ℝ → ℝ → ℝ}
    (hexp : ParallelExpansion u 3 (37/100)
      ((1 / (1 + 2 / 3) : ℝ) ^ (1 - 9 / 10 : ℝ))
      (((37 / 100 : ℝ) / (2 / 3)) ^ (1 - 9 / 10 : ℝ)))
    (hu : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (1 - τ) (1 - τ / 2),
      ∃ r : ℝ, |r| ≤ 3 * τ ^ (37/100 : ℝ) ∧
        |thirdDiff (fun j => lineSamples u (37/100) τ j t)| ≤
          τ ^ ((37 / 100 : ℝ) * 3) * |iteratedDeriv 3 (u t) r|) :
    ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ t ∈ Ioo (1 - δ) 1,
      ∃ r : ℝ, |r| < δ ∧ M < |iteratedDeriv 3 (u t) r| := by
  intro δ hδ M
  have hl := large_spatial_differences (Δ := thirdDiff) (.inl ⟨rfl, rfl⟩)
    spatial_coefficient_gaps.2 spatial_exponents.2.1 hexp M
  have hs : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < δ := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)
  have hpow : Tendsto (fun τ : ℝ => τ ^ (37/100 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun τ : ℝ => τ ^ (37/100 : ℝ)) :=
      Real.continuous_rpow_const (by norm_num)
    simpa only [Real.zero_rpow (by norm_num : (37/100 : ℝ) ≠ 0)] using
      (hcont.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)).tendsto
  have hspace : Tendsto (fun τ : ℝ => 3 * τ ^ (37/100 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul (3 : ℝ)
  have h : ∀ᶠ _τ in 𝓝[>] (0 : ℝ), ∃ t ∈ Ioo (1 - δ) 1,
      ∃ r : ℝ, |r| < δ ∧ M < |iteratedDeriv 3 (u t) r| := by
    filter_upwards [hl, hu, hs, hspace.eventually (gt_mem_nhds hδ), eventually_mem_nhdsWithin]
      with τ hτ hupper hsmall hx ht
    change 0 < τ at ht
    obtain ⟨t, htime, hc⟩ := hτ
    obtain ⟨r, hr, hd⟩ := hupper t htime
    refine ⟨t, ⟨by linarith [htime.1], by linarith [htime.2]⟩, r, hr.trans_lt hx, ?_⟩
    exact lt_of_mul_lt_mul_left (hc.trans_le hd) (Real.rpow_nonneg ht.le _)
  exact h.exists.choose_spec

end BoltzmannBlowup
