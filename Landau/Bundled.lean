module

public import Landau.Conservation.LocalLimit
public import Landau.Numeric.Dissipation
public import Landau.Numeric.Streaming
public import Landau.Singularity.TraceExpansions
public import Landau.Sobolev.Extension
public import Landau.Sobolev.Main

/-!
# The same solution in the three normed spaces

Theorem 1 (`theo:main`) with actual curves in Mathlib's Fourier H²
and in the spaces of bounded continuous derivatives. The latter have
the maximum norm over the indicated orders. The numerical integral
estimates from §4.1 include the focusing trace. The curvature at the
origin and the strict saddle on the two coordinate slices use that
very same trace.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace Landau

/-- The solution belongs continuously to both pre-focusing spaces,
with the indicated sum of initial norms and a Cᵦ¹ extension. -/
structure NormedCurves (ε : ℝ) (f : Gas) (F : Phase → ℝ) : Prop where
  /-- The distribution and bounded jet describe the same function at every time. -/
  before : ∃ u : Ico (0 : ℝ) 1 → H2, ∃ J : Ico (0 : ℝ) 1 → CbJet 2,
    Continuous u ∧ Continuous J ∧
    (∀ t : Ico (0 : ℝ) 1,
      Realises (fun z => f t z.1 z.2) (u t) ∧ RealisesJet (fun z => f t z.1 z.2) (J t)) ∧
    ‖u ⟨0, le_rfl, zero_lt_one⟩‖ + ‖J ⟨0, le_rfl, zero_lt_one⟩‖ ≤ 3 * 10 ^ 10 * ε
  /-- The first jet admits a strong norm limit at time one. -/
  through : ∃ J : Icc (0 : ℝ) 1 → CbJet 1, Continuous J ∧
    (∀ t : Icc (0 : ℝ) 1, (t : ℝ) < 1 → RealisesJet (fun z => f t z.1 z.2) (J t)) ∧
    RealisesJet F (J ⟨1, zero_le_one, le_rfl⟩)

/-- Complete the pre-focusing physical curve by placing its trace at one. -/
def closedSlice (f : Gas) (F : Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  if t < 1 then f t z.1 z.2 else F z

/-- Additional quantitative and regularity conclusions with the same witnesses. -/
structure QuantitativeFocusing (ε A D₀ : ℝ) (f : Gas) (F : Phase → ℝ) (c : ℝ) : Prop where
  /-- Main theorem in physical variables. -/
  main : FocusingSolution ε (10 ^ 300) f F c
  /-- Entropy identity, field estimates, sharp derivative growth and nonextension. -/
  further : FurtherConclusions ε A D₀ f F
  /-- Competitors only have to satisfy the equation at positive times. -/
  interior : UniqueInterior ε f
  /-- The three curves and their initial bound. -/
  norms : NormedCurves ε f F
  /-- The five local conservation laws with genuine derivatives of the
  moment and flux, and absolute convergence of the velocity integrals. -/
  localLaws : ∀ t ∈ Ico (0 : ℝ) 1, ∀ (p : Conservation.Invariant) (x : Vel),
    Integrable (fun v => p.test v * f t x v) ∧
    (∀ i : Fin 3, Integrable (fun v => p.test v * v i * f t x v) ∧
      DifferentiableAt ℝ (Conservation.localFlux f p t i) x) ∧
    HasDerivWithinAt (fun r => Conservation.localMoment f p r x)
      (-Conservation.localDivergence f p t x) (Ico 0 1) t
  /-- Numerical mass, energy, absolute entropy, entropy flux and spatial bounds. -/
  integrals : ∀ t ∈ Icc (0 : ℝ) 1, Numeric.EntropyMoments ε (closedSlice f F t) ∧
    (∫ z : Phase, (1 + ‖z.2‖ ^ 2) * closedSlice f F t z ∂volume.prod volume) ≤ 768 * ε
  /-- The singular coefficient stays uniformly positive. -/
  curvature : c ∈ Icc (3 / 4 : ℝ) (5 / 2)
  /-- Every velocity slice of the terminal density is smooth. -/
  velocity : ∀ x, ContDiff ℝ ∞ (fun v => F (x, v))
  /-- Its velocity Hessian at the origin identifies the same coefficient. -/
  hessian : ∀ e d : Vel, fderiv ℝ (fderiv ℝ (fun v : Vel => F (0, v))) 0 e d = -ε * c * ⟪e, d⟫
  /-- A strict maximum along the velocity slice and minimum along the spatial slice. -/
  saddle : ∀ᶠ u : Vel in 𝓝[≠] 0, F (0,u) < F (0,0) ∧ F (0,0) < F (u,0)

namespace Controlled
variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
include hg

/-- Uniqueness of the Sobolev and bounded-jet representations identifies
the initial norms of the actual trajectories. -/
theorem normedCurves : NormedCurves ε (physical ε g) (focusTrace ε g) := by
  obtain ⟨u, hu, hf, h₀⟩ := hg.sobolev
  obtain ⟨J, hJ, hj⟩ := hg.continuous_bounded
  refine ⟨⟨u, J, hu, hJ, fun t => ⟨hf t, hj t⟩, ?_⟩, hg.continuous_extension⟩
  have hi := Numeric.smallDatum_holds ε hg.pos
  obtain ⟨v, hv, hv'⟩ := hi.sobolev
  obtain ⟨K, hk, hk'⟩ := hi.bounded
  have hj₀ : RealisesJet (fun z : Phase => datum ε z.1 z.2) (J ⟨0, le_rfl, zero_lt_one⟩) := by
    simpa only [hg.datum_eq] using hj ⟨0, le_rfl, zero_lt_one⟩
  rw [h₀.unique hv, hj₀.unique hk]
  exact (add_le_add hv' hk').trans_eq (by ring)

/-- All time slices of the solution obey the same integral bounds, with
the second spatial moment and absolute entropy estimated separately. -/
theorem numeric_integrals (hn : Numeric.Estimates ε g) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    let F := closedSlice (physical ε g) (focusTrace ε g) t
    Numeric.EntropyMoments ε F ∧
      (∫ z : Phase, (1 + ‖z.2‖ ^ 2) * F z ∂volume.prod volume) ≤ 768 * ε := by
  dsimp only
  unfold closedSlice
  rcases ht.2.eq_or_lt with rfl | ht'
  · simp only [lt_self_iff_false, ite_false]
    refine ⟨Numeric.entropy_moments hg.pos (s := 0) ⟨le_rfl, zero_le_one⟩
      hg.focusTrace_c1.continuous.measurable ?_,
      Numeric.energy_le hg.pos (hg.conserves_trace hg.trace)⟩
    intro z
    have hl := mul_le_mul_of_nonneg_left (hn.terminal z).1 hg.pos.le
    have hu := mul_le_mul_of_nonneg_left (hn.terminal z).2 hg.pos.le
    simp only [zero_smul, add_zero, focusTrace]
    exact ⟨(by ring_nf at hl ⊢; exact hl), hu.trans_eq (by ring)⟩
  · have h : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, ht'⟩
    simp only [ht', ite_true]
    refine ⟨Numeric.entropy_moments hg.pos (s := 1-t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
      (hg.phaseRegularity t h).1.continuous.measurable ?_,
      Numeric.energy_le hg.pos (hg.conserves h)⟩
    intro z
    let p : Phase := (z.1 + (1 - t) • z.2, z.2)
    have hl := mul_le_mul_of_nonneg_left (hn.range t h p).1 hg.pos.le
    have hu := mul_le_mul_of_nonneg_left (hn.range t h p).2 hg.pos.le
    change ε * P p.1 p.2 / 2 ≤ ε * g t p ∧ ε * g t p ≤ 2 * ε * P p.1 p.2
    exact ⟨(by ring_nf at hl ⊢; exact hl), hu.trans_eq (by ring)⟩

end Controlled

/-- Any solution of the theorem in the certified amplitude interval
enjoys the interior-time uniqueness clause. Compare both solutions with
one controlled solution for the same amplitude. -/
theorem FocusingSolution.unique_interior {ε C c : ℝ} {f : Gas} {F : Phase → ℝ}
    (h : FocusingSolution ε C f F c) (hε : ε ∈ Ioc (0 : ℝ) ((10 : ℝ) ^ 301)⁻¹) :
    UniqueInterior ε f := by
  obtain ⟨_, _, H⟩ := Numeric.controlled
  obtain ⟨_, hg, _⟩ := H ε hε
  exact fun u hu t ht x v =>
    (hg.unique_interior u hu t ht x v).trans (h.unique _ hg.competitor t ht x v)

/-- The full result with numerical constants for the profile, initial
norms, streaming bound and entropy dissipation. The witnesses of the
conservation laws, norm limits and singular asymptotics are identical. -/
theorem kinetic_focusing_with_bounds :
    ∀ ε ∈ Ioc (0 : ℝ) ((10 : ℝ) ^ 301)⁻¹,
      SmallDatum ε (10 ^ 10) ∧
        ∃ f F c, QuantitativeFocusing ε (10 ^ 17) (10 ^ 43) f F c := by
  obtain ⟨_, _, h⟩ := Numeric.controlled
  intro ε hε
  obtain ⟨g, hg, hn, hs⟩ := h ε hε
  have ha := Numeric.further hg hn hε.2 hs
  refine ⟨Numeric.smallDatum_holds ε hε.1, physical ε g, focusTrace ε g, Singularity.c g,
    hs, ⟨Numeric.entropy_identity hg hn, ha.fields, ha.sharp, ha.blowup, ha.no_extension, ha.cusp⟩,
    hg.unique_interior, hg.normedCurves, ?_, hg.numeric_integrals hn, hn.curvature,
    hg.focusTrace_velocity_smooth, hg.focusTrace_velocity_hessian,
    hg.focusTrace_slice_extrema hs.coefficient_pos⟩
  exact fun _ ht p x => ⟨hg.integrable_localMoment ht p x,
    fun i => ⟨hg.integrable_localFlux ht p i x, (hg.hasFDerivAt_localFlux ht p i x).differentiableAt⟩,
    hg.hasDerivWithinAt_localMoment ht p x⟩

/-- The quantitative theorem with uniform positive auxiliary constants. -/
theorem kinetic_focusing_quantitative :
    ∃ A D₀ : ℝ, 0 < A ∧ 0 < D₀ ∧ ∀ ε ∈ Ioc (0 : ℝ) ((10 : ℝ) ^ 301)⁻¹,
      SmallDatum ε (10 ^ 10) ∧ ∃ f F c, QuantitativeFocusing ε A D₀ f F c :=
  ⟨10 ^ 17, 10 ^ 43, by positivity, by positivity, kinetic_focusing_with_bounds⟩

end Landau
