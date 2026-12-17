module

public import Boltzmann.Conventions
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Averaging in a small phase neighbourhood

In the observation following `eq:radial` (2.4) in §2, the test function is smooth
and supported in an open phase ball. The results here only require continuity
and allow the closed ball. `exists_phaseTest` also constructs smooth tests
satisfying the strict support condition. Theorems `PhaseTest.bounds` and
`PhaseTest.hasDerivAt_phaseMean` transfer uniform estimates to the integral
and justify differentiation using compactness of the support.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Filter MeasureTheory
open scoped Topology ContDiff

/-- The observable `M` of §2. -/
def phaseMean (ψ : Vel × Vel → ℝ) (f : Gas) (t : ℝ) : ℝ :=
  ∫ z : Vel × Vel, ψ z * f t z.1 z.2

/-- A nonnegative local averaging function of mass one in phase space. -/
structure PhaseTest (δ : ℝ) (ψ : Vel × Vel → ℝ) : Prop where
  /-- Continuity suffices, since all derivatives are taken in time. -/
  continuous : Continuous ψ
  /-- Positive weighting avoids cancellations. -/
  nonneg : ∀ z, 0 ≤ ψ z
  /-- Only values on the specified phase neighbourhood are sampled. -/
  support : ∀ z, ψ z ≠ 0 → ‖z.1‖ + ‖z.2‖ ≤ δ
  /-- Normalisation. -/
  mass : (∫ z, ψ z) = 1

/-- Smooth test functions supported strictly inside the required neighbourhood exist. -/
theorem exists_phaseTest {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : Vel × Vel → ℝ, ContDiff ℝ ∞ ψ ∧
      tsupport ψ ⊆ {z | ‖z.1‖ + ‖z.2‖ < δ} ∧ PhaseTest δ ψ := by
  let b : ContDiffBump (0 : Vel × Vel) := ⟨δ / 4, δ / 3, by positivity, by linarith⟩
  have hs : tsupport (b.normed volume) ⊆ {z | ‖z.1‖ + ‖z.2‖ < δ} := by
    rw [b.tsupport_normed_eq]
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    change ‖z‖ ≤ δ / 3 at hz
    exact show ‖z.1‖ + ‖z.2‖ < δ by linarith [norm_fst_le z, norm_snd_le z]
  exact ⟨b.normed volume, b.contDiff_normed, hs, b.continuous_normed, b.nonneg_normed,
    fun _ hz => (hs (subset_tsupport _ hz)).le, b.integral_normed⟩

variable {δ : ℝ} {ψ : Vel × Vel → ℝ} {f g : Gas} {s : Set ℝ} {t : ℝ}

/-- Closed bounded phase support is compact in finite dimension. -/
theorem PhaseTest.compact (hψ : PhaseTest δ ψ) : HasCompactSupport ψ := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vel × Vel) δ)
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff]
  have h := hψ.support z hz
  constructor <;> linarith [norm_nonneg z.1, norm_nonneg z.2]

/-- The test is integrable over phase space. -/
theorem PhaseTest.integrable (hψ : PhaseTest δ ψ) : Integrable ψ :=
  hψ.continuous.integrable_of_hasCompactSupport hψ.compact

/-- Multiplication by the test makes every continuous phase profile integrable. -/
theorem PhaseTest.integrable_mul (hψ : PhaseTest δ ψ) {g : Vel × Vel → ℝ}
    (hg : Continuous g) : Integrable (fun z => ψ z * g z) :=
  (hψ.continuous.mul hg).integrable_of_hasCompactSupport (hψ.compact.mul_right (f' := g))

/-- Uniform signed bounds pass to the phase average with unchanged constants. -/
theorem PhaseTest.bounds (hψ : PhaseTest δ ψ) {c C : ℝ}
    (hf : Continuous (fun z : Vel × Vel => f t z.1 z.2))
    (h : ∀ x v : Vel, ‖x‖ + ‖v‖ ≤ δ → c ≤ -f t x v ∧ -f t x v ≤ C) :
    c ≤ -phaseMean ψ f t ∧ -phaseMean ψ f t ≤ C := by
  have hpoint (z : Vel × Vel) :
      ψ z * c ≤ -(ψ z * f t z.1 z.2) ∧ -(ψ z * f t z.1 z.2) ≤ ψ z * C := by
    by_cases hz : ψ z = 0
    · simp [hz]
    have hh := h z.1 z.2 (hψ.support z hz)
    rw [← mul_neg]
    exact ⟨mul_le_mul_of_nonneg_left hh.1 (hψ.nonneg z),
      mul_le_mul_of_nonneg_left hh.2 (hψ.nonneg z)⟩
  have hneg := (hψ.integrable_mul hf).neg
  have hl := integral_mono (hψ.integrable.mul_const c) hneg fun z => (hpoint z).1
  have hr := integral_mono hneg (hψ.integrable.mul_const C) fun z => (hpoint z).2
  simpa only [phaseMean, integral_mul_const, hψ.mass, one_mul, Pi.neg_apply, integral_neg] using And.intro hl hr

/-- Joint continuity implies continuity of the observable, up to any included
endpoints of the interval. -/
theorem PhaseTest.continuousOn_phaseMean (hψ : PhaseTest δ ψ)
    (hf : ContinuousOn (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) (s ×ˢ univ)) :
    ContinuousOn (phaseMean ψ f) s := by
  refine continuousOn_integral_of_compact_support
    (f := fun t z => ψ z * f t z.1 z.2) hψ.compact ?_ ?_
  · exact (hψ.continuous.comp continuous_snd).continuousOn.mul hf
  · intro _ z _ hz
    rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]

/-- Differentiation of the observable on an open interval. The dominating function
comes from the derivative on a compact product of a time neighbourhood and the
support of the test. -/
theorem PhaseTest.hasDerivAt_phaseMean (hψ : PhaseTest δ ψ) (hs : IsOpen s) (ht : t ∈ s)
    (hf : ContinuousOn (fun z : ℝ × Vel × Vel => f z.1 z.2.1 z.2.2) (s ×ˢ univ))
    (hg : ContinuousOn (fun z : ℝ × Vel × Vel => g z.1 z.2.1 z.2.2) (s ×ˢ univ))
    (hd : ∀ a ∈ s, ∀ x v, HasDerivAt (fun y => f y x v) (g a x v) a) :
    HasDerivAt (phaseMean ψ f) (phaseMean ψ g t) t := by
  obtain ⟨K, hK, htK, hKs⟩ := exists_compact_subset hs ht
  obtain ⟨M, hM⟩ := (hK.prod hψ.compact).exists_bound_of_continuousOn
    (hg.mono (prod_mono hKs (subset_univ _)))
  have hfi (a : ℝ) (ha : a ∈ s) :
      Integrable (fun z : Vel × Vel => ψ z * f a z.1 z.2) :=
    hψ.integrable_mul (hf.comp_continuous (Continuous.prodMk_right a)
      fun _ => ⟨ha, mem_univ _⟩)
  have hgi : Integrable (fun z : Vel × Vel => ψ z * g t z.1 z.2) :=
    hψ.integrable_mul (hg.comp_continuous (Continuous.prodMk_right t)
      fun _ => ⟨ht, mem_univ _⟩)
  have hdom (z : Vel × Vel) (a : ℝ) (ha : a ∈ K) :
      ‖ψ z * g a z.1 z.2‖ ≤ ‖ψ z‖ * M := by
    by_cases hz : z ∈ tsupport ψ
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM (a, z) ⟨ha, hz⟩) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hz]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun a z => ψ z * f a z.1 z.2) (F' := fun a z => ψ z * g a z.1 z.2)
    (bound := fun z => ‖ψ z‖ * M) (mem_interior_iff_mem_nhds.1 htK) ?_ (hfi t ht)
    hgi.aestronglyMeasurable (Eventually.of_forall hdom)
    (hψ.integrable.norm.mul_const M) ?_).2
  · filter_upwards [hs.mem_nhds ht] with a ha
    exact (hfi a ha).aestronglyMeasurable
  · exact Eventually.of_forall fun z a ha => (hd a (hKs ha) z.1 z.2).const_mul (ψ z)

end Boltzmann
