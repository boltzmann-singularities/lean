module

public import BoltzmannBlowup.ChallengeStatement.Main
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Witnesses and integrability in Theorem 1 and Remark 2

These checks supplement `theo:main`, `rem:sobolev` and (1.1)–(1.4).
`exists_smooth_cutoff` gives a phase cutoff by multiplying two Euclidean
bumps. The solution itself belongs to the uniqueness class by
`focused_mild_competitor`. The conclusions `mild_competitor_finite_collision`
and `initial_datum_energy_integrable` verify absolute convergence for the
integrals used in the challenge. At the focus `focused_nonintegrable_at_focus`
states divergence without assigning a real integral to the limiting tail.
-/

@[expose] public section

open BoltzmannBlowupChallenge Set MeasureTheory Filter Topology Metric
open scoped ContDiff

namespace BoltzmannBlowup

/-- A smooth compactly supported cutoff equal to one near the phase origin,
as required in (1.4). The product construction works with the product norm. -/
theorem exists_smooth_cutoff :
    ∃ χ : Vel × Vel → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      ∀ᶠ p in 𝓝 (0 : Vel × Vel), χ p = 1 := by
  let c : ContDiffBump (0 : Vel) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine ⟨fun p => c p.1 * c p.2, (c.contDiff.comp contDiff_fst).mul
    (c.contDiff.comp contDiff_snd), ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : Vel) c.rOut).prod (isCompact_closedBall (0 : Vel) c.rOut))
    intro p hp
    change c p.1 * c p.2 ≠ 0 at hp
    have h : p.1 ∈ Function.support c ∧ p.2 ∈ Function.support c :=
      ⟨left_ne_zero_of_mul hp, right_ne_zero_of_mul hp⟩
    rw [c.support_eq] at h
    exact ⟨ball_subset_closedBall h.1, ball_subset_closedBall h.2⟩
  · filter_upwards [continuous_fst.continuousAt.eventually c.eventuallyEq_one,
      continuous_snd.continuousAt.eventually c.eventuallyEq_one] with p h₁ h₂
    exact (congrArg₂ (· * ·) h₁ h₂).trans (one_mul 1)

/-- The complex cutoff class also contains smooth compactly supported
functions equal to one on an entire neighbourhood of the origin. -/
theorem exists_smooth_complex_cutoff :
    ∃ χ : Vel × Vel → ℂ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      ∀ᶠ p in 𝓝 (0 : Vel × Vel), χ p = 1 := by
  obtain ⟨χ, hχ, hc, hone⟩ := exists_smooth_cutoff
  refine ⟨fun p => (χ p : ℂ), Complex.ofRealCLM.contDiff.comp hχ,
    hc.comp_left (g := Complex.ofReal) rfl, ?_⟩
  filter_upwards [hone] with p hp
  simp only [hp, Complex.ofReal_one]

/-- The solution of Theorem 1 is an admissible mild competitor on every
compact slab before the focus, in the terminology of the challenge. -/
theorem focused_mild_competitor (k : Kernel) {d : ℝ} (hd : 0 < d)
    (hs : d ≤ SmallData.threshold) :
    ∀ T ∈ Ico (0 : ℝ) 1, MildCompetitor k.γ d T (focused k d) :=
  fun T _ => (mildCompetitor_iff k d _ _).mpr
    (((focused_solution k hd hs).extension T).toAE)

/-- The conservation and trace assumptions of the challenge ensure that
both velocity integrals in (1.1) exist almost everywhere on free lines. -/
theorem mild_competitor_finite_collision (k : Kernel) {d T : ℝ} (hT : 0 ≤ T) {g : Density}
    (hg : MildCompetitor k.γ d T g) :
    ∀ᵐ z : R3 × R3 ∂volume.prod volume, ∀ᵐ s ∂volume.restrict (Icc 0 T),
      FiniteCollision k.γ (g s (z.1 + s • z.2)) z.2 := by
  filter_upwards [((mildCompetitor_iff k d T g).mp hg).characteristic hT] with z hz
  exact hz.velocity

/-- The kinetic energy in the smallness conclusion is an absolutely
convergent integral for every positive amplitude in (1.2). -/
theorem initial_datum_energy_integrable (k : Kernel) {d : ℝ} (hd : 0 < d) :
    Integrable (fun z : R3 × R3 => ‖z.2‖ ^ 2 * initialDatum k.γ d z.1 z.2)
      (volume.prod volume) :=
  (initial_integrals k hd).2.1

/-- In addition to the left limit in (1.3), the weighted velocity integral
of the chosen continuation diverges at time one itself. -/
theorem focused_nonintegrable_at_focus (k : Kernel) {d : ℝ} (hd : 0 < d)
    (hs : d ≤ SmallData.threshold) :
    ¬ Integrable (fun w : Vel => ‖w‖ ^ k.γ * focused k d 1 0 w) :=
  (focused_isMildFixedPoint k hd hs).nonintegrable_at_focus hd

/-- For the constant kernel it is the ordinary density integral at the
origin that fails to be finite on the focusing slice. -/
theorem constant_density_nonintegrable_at_focus {d : ℝ} (hd : 0 < d)
    (hs : d ≤ SmallData.threshold) : ¬ Integrable (focused Kernel.constant d 1 0) := by
  simpa only [Kernel.constant, Real.rpow_zero, one_mul] using
    focused_nonintegrable_at_focus Kernel.constant hd hs

/-- The two endpoint kernels, the middle derivative order, and the point
where the strict lower and closed upper Sobolev endpoints coincide. -/
theorem challenge_endpoint_values :
    mixedThreshold 0 = 4 ∧ sobolevOrder 0 = 15 / 4 ∧ derivativeOrder 0 = 3 ∧
    derivativeOrder (1 / 2) = 4 ∧ derivativeOrder 1 = 5 ∧
    mixedThreshold (1 / 8) = sobolevOrder (1 / 8) ∧
    mixedThreshold 1 = 11 / 2 ∧ sobolevOrder 1 = 9 ∧
    ⌊tailPower 0 / widthPower 0⌋₊ = 4 ∧ ⌊tailPower 1 / widthPower 1⌋₊ = 12 := by
  norm_num [mixedThreshold, sobolevOrder, derivativeOrder, tailPower, widthPower]
  repeat' apply And.intro
  all_goals
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num

end BoltzmannBlowup
