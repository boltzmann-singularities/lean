module

public import Boltzmann.Fast.Collision
public import Boltzmann.Fast.Transport

/-!
# Theorem 1(iii) from the solution estimates

This closes the proof in §2 of `theo:main` (iii), equation (1.4)
`eq:blow`, given the classical solution and (1.3) `eq:approx`.
The theorem `blowup` absorbs the transport term uniformly in x and v,
allowing the final time threshold to depend on ε. Theorem
`blowup_truncated` proves the estimate in Corollary 5 at the origin,
with a time threshold independent of the positive amplitude.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast
open MeasureTheory Set Filter Topology

variable {p γ s t ε : ℝ} {N : Bool} {K : ℕ} {f g : Gas} {C : ℕ → ℝ} {v : Vel}

/-- Before the focus we are inside the regular open part of the slab. -/
theorem before_regular {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 1 - u ∈ regularTimes :=
  ⟨inside_slab (inside_before hu), (inside_before hu).2.ne⟩

/-- Uniform control of the transport term by its phase derivative, as used
in the last line of the proof of `eq:blow`. -/
theorem transport_error (hp : 0 ≤ p) (hε : 0 < ε) (hf : PhaseRegular K f)
    (ha : Approximation p ε K C f g) (ht : t ∈ Ioo (0 : ℝ) 2) (x : Vel) (hv : ‖v‖ ≤ 1) :
    |drift (timeD K f) t x v| ≤ |C 1| * ε * 2 ^ K := by
  have h := (ha.bounds hε le_rfl 1 (Ioo_subset_Icc_self ht) x v).1
  have he : phaseD 1 (slabD K f) t x v = phaseD 1 (timeD K f) t x v := by
    have he' : slabD K f t = timeD K f t := by
      funext y w
      exact hf.slabD_eq le_rfl ht y w
    unfold phaseD
    rw [he']
  rw [he] at h
  have h₁ : 0 ≤ W p t x v := mul_nonneg (Real.rpow_nonneg (bracket_pos _).le _)
    (Real.rpow_nonneg (bracket_pos _).le _)
  have h₂ : bracket v ^ K ≤ 2 ^ K :=
    pow_le_pow_left₀ (bracket_pos _).le (by linarith [bracket_le v]) _
  refine (drift_bound _ _ _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans
    (h.trans ?_))
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hε.le) h₂
      (pow_nonneg (bracket_pos v).le _) (by positivity)) h₁).trans
        (mul_le_of_le_one_right (by positivity) (weight_le_one hp _ _ _))

/-- Theorem 1(iii), including the uniform phase ball and the stated
dependence of the constants, from (i), (ii) and the equation. -/
theorem blowup (hp : Parameters p γ s N) (L : AngularLaw s N) (C : ℕ → ℝ) :
    ∃ ε₀ δ c D : ℝ, 0 < ε₀ ∧ 0 < δ ∧ 0 < c ∧ 0 < D ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ → ∀ {f : Gas}, Solves γ L.μ (datum p ε) f →
        SmoothOffFocus f → PhaseRegular (k p γ s) f →
        Approximation p ε (k p γ s) C f (free p ε) →
        Blowup (alpha p γ s) (nu N s) (k p γ s) ε δ c D f := by
  obtain ⟨ε₀, δ, c, D, hε₀, hδ, hc, hD, h⟩ := collision_blowup hp L C
  refine ⟨ε₀, min 1 δ, c / 2, D + c / 2, hε₀, by positivity, by positivity, by positivity, ?_⟩
  intro ε hε hε' f hs hsmooth hf ha
  have hrate := (rate_tendsto_atTop (alpha p γ s) (nu N s)).eventually
    (eventually_ge_atTop (|C 1| * ε * 2 ^ (k p γ s) / (c / 2 * ε ^ 2)))
  unfold Blowup
  filter_upwards [h, hrate, Ioo_mem_nhdsGT zero_lt_one] with u hQ hr hu
  intro x v hxv
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hxv
  obtain ⟨hlo, hup⟩ := hQ hε hε' hf ha x v h₂
  have ht := before_regular hu
  have hid := timeD_transport hsmooth hs (k p γ s) ht x v
  have hd := transport_error (by linarith [hp.p_gt] : 0 ≤ p) hε hf ha ht.1 x
    (show ‖v‖ ≤ 1 by linarith [norm_nonneg x])
  have hsmall := hd.trans ((div_le_iff₀ (by positivity : 0 < c / 2 * ε ^ 2)).mp hr)
  rw [hid] at hlo hup
  constructor
  · linarith only [hlo, (abs_le.mp hsmall).1]
  · linarith only [hup, (abs_le.mp hsmall).2]

/-- Corollary 5 of §6, pointwise signed growth at x = v = 0. The time
neighbourhood is uniform in ε because the spatial transport term
at zero velocity vanishes exactly. -/
theorem blowup_truncated (hp : Parameters p γ s N) (L : AngularLaw s N) (C : ℕ → ℝ) :
    ∃ ε₀ c D : ℝ, 0 < ε₀ ∧ 0 < c ∧ 0 < D ∧
      ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ → ∀ {f : Gas},
        Solves γ L.μ (truncated p ε (1 / u) 0) f → PhaseRegular (k p γ s) f →
        Approximation p ε (k p γ s) C f (truncated p ε (1 / u)) →
        c * ε ^ 2 * rate (alpha p γ s) (nu N s) u ≤
          -timeD (k p γ s + 1) f (1 - u) 0 0 ∧
        -timeD (k p γ s + 1) f (1 - u) 0 0 ≤ D * ε ^ 2 * rate (alpha p γ s) (nu N s) u := by
  obtain ⟨ε₀, δ, c, D, hε₀, hδ, hc, hD, h⟩ := collision_blowup_truncated hp L C
  refine ⟨ε₀, c, D, hε₀, hc, hD, ?_⟩
  filter_upwards [h, Ioo_mem_nhdsGT zero_lt_one] with u hQ hu
  intro ε hε hε' f hs hf ha
  have hest := hQ hε hε' hf ha 0 0 (by simpa using hδ.le)
  rwa [timeD_transport_zero hs _ (before_regular hu)] at hest

end Boltzmann.Fast
