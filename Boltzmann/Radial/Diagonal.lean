module

public import Boltzmann.Radial.Rate
public import Boltzmann.Derivatives
public import Boltzmann.Data.Statements

/-!
# The diagonal choice of amplitude

In the final paragraph of §6 the truncation radius goes to infinity
while the amplitude decreases. `diagonalAmplitude_tendsto_zero` and
`diagonalAmplitude_growth` verify both limits for the actual rate in
`eq:blow` (1.4). The theorem `schwartz_diagonal` combines the two bounds of
the final corollary, keeping the uniformity in amplitude explicit.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Filter Set
open scoped Topology

/-- Amplitude `ε(R)` chosen at the end of §6. -/
def diagonalAmplitude (a : ℝ) (n : ℕ) (R : ℝ) : ℝ :=
  rate a n (1 / R) ^ (-(1 / 4) : ℝ)

/-- The singular rate at the truncation scale tends to infinity. -/
theorem rate_inverse_tendsto_atTop (a : ℝ) (n : ℕ) :
    Tendsto (fun R : ℝ => rate a n (1 / R)) atTop atTop := by
  simpa only [one_div, Function.comp_def] using
    (rate_tendsto_atTop a n).comp tendsto_inv_atTop_nhdsGT_zero

/-- The selected amplitude tends to zero for every power-logarithmic regime. -/
theorem diagonalAmplitude_tendsto_zero (a : ℝ) (n : ℕ) :
    Tendsto (diagonalAmplitude a n) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    (rate_inverse_tendsto_atTop a n)

/-- For large radii the amplitude belongs to any prescribed small-data interval. -/
theorem diagonalAmplitude_eventually (a : ℝ) (n : ℕ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∀ᶠ R in atTop, 0 < diagonalAmplitude a n R ∧ diagonalAmplitude a n R ≤ ε₀ := by
  filter_upwards [(rate_inverse_tendsto_atTop a n).eventually (eventually_gt_atTop 0),
    (diagonalAmplitude_tendsto_zero a n).eventually_lt_const hε₀] with R hR h
  exact ⟨Real.rpow_pos_of_pos hR _, h.le⟩

/-- Despite the vanishing amplitude, the squared amplitude times the singular rate
diverges. This also holds when the divergence is only logarithmic. -/
theorem diagonalAmplitude_growth (a : ℝ) (n : ℕ) :
    Tendsto (fun R : ℝ => diagonalAmplitude a n R ^ 2 * rate a n (1 / R))
      atTop atTop := by
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    (rate_inverse_tendsto_atTop a n)
  refine h.congr' ?_
  filter_upwards [(rate_inverse_tendsto_atTop a n).eventually (eventually_gt_atTop 0)]
    with R hR
  simp only [Function.comp_apply, diagonalAmplitude]
  rw [← Real.rpow_mul_natCast hR.le, ← Real.rpow_add_one hR.ne']
  norm_num

/-- The uniform estimates in the last corollary imply the asserted small-norm,
large-derivative family. The arguments of `F` are radius and amplitude. For each
fixed order `s`, the convergence of the phase norms is uniform on `[0,2]`. -/
theorem schwartz_diagonal {a ε₀ c : ℝ} {n k : ℕ} {F : ℝ → ℝ → Gas}
    (hε₀ : 0 < ε₀) (hc : 0 < c)
    (hphase : ∀ s : ℝ, 0 ≤ s → ∃ C : ℝ, ∀ᶠ R in atTop,
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ t ∈ Icc (0 : ℝ) 2,
        phaseNorm s (fun z => F R ε t z.1 z.2) ≤ C * ε)
    (hblow : ∀ᶠ R : ℝ in atTop, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      c * ε ^ 2 * rate a n (1 / R) ≤ -timeD (k + 1) (F R ε) (1 - 1 / R) 0 0) :
    (∀ s : ℝ, 0 ≤ s → TendstoUniformlyOn
      (fun R t => phaseNorm s (fun z => F R (diagonalAmplitude a n R) t z.1 z.2))
      (fun _ => 0) atTop (Icc (0 : ℝ) 2)) ∧
    Tendsto (fun R => timeD (k + 1) (F R (diagonalAmplitude a n R)) (1 - 1 / R) 0 0)
      atTop atBot := by
  have he := diagonalAmplitude_eventually a n hε₀
  constructor
  · intro s hs
    obtain ⟨C, hC⟩ := hphase s hs
    have hzero : Tendsto (fun R => C * diagonalAmplitude a n R) atTop (𝓝 0) := by
      simpa only [mul_zero] using (diagonalAmplitude_tendsto_zero a n).const_mul C
    apply Metric.tendstoUniformlyOn_iff.2
    intro η hη
    filter_upwards [he, hC, hzero.eventually_lt_const hη] with R hR h h'
    intro t ht
    rw [dist_zero_left, Real.norm_of_nonneg (show 0 ≤ phaseNorm s
      (fun z => F R (diagonalAmplitude a n R) t z.1 z.2) from Real.sqrt_nonneg _)]
    exact (h _ hR.1 hR.2 t ht).trans_lt h'
  · rw [← tendsto_neg_atTop_iff]
    refine tendsto_atTop_mono' _ ?_ ((diagonalAmplitude_growth a n).const_mul_atTop hc)
    filter_upwards [he, hblow] with R hR h
    rw [← mul_assoc]
    exact h _ hR.1 hR.2

end Boltzmann
