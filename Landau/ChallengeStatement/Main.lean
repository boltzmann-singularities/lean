module

public import Landau.ChallengeStatement.Statement
public import Landau.Bundled
public import Landau.Hydro.Positive
public import Landau.Sobolev.Sharp
public import Landau.Threshold.Holder

/-!
# The standalone statement of Theorem 1 and Remark 2

The library proves a stronger comparison in characteristic coordinates.
Here we show that every classical competitor in the standalone problem
belongs to that class. We use Mathlib's Fourier definition of H² and
control the sum of the two norms by one constant, fixed before ε.
The definitions are those of `Landau.ChallengeStatement.Statement`.
-/

@[expose] public section
noncomputable section

open Set
namespace LandauChallenge

/-- Convert the estimates of all three derivative orders to a bound on
the sum of the Fourier Sobolev norm and the bounded C² norm. -/
theorem initialBounds {ε C : ℝ} (h : Landau.SmallDatum ε C) : InitialBounds ε (3 * C) := by
  obtain ⟨u, hu, hnorm⟩ := h.sobolev
  refine ⟨fun z => h.1 z.1 z.2, h.2.1, u, hu.apply, C * ε,
    ⟨h.2.2.1, fun j hj => (h.2.2.2 j hj).1⟩, ?_⟩
  linarith only [hnorm]

/-- The classical pointwise equation implies the equation on characteristics,
including the derivative within the interval at time zero. -/
theorem unique {ε : ℝ} {f : Gas} (h : Landau.UniqueBeforeFocus ε f) : Unique ε f := by
  intro g h₀ hpos hd hv he hb
  apply h g
  refine ⟨h₀, hpos, ?_, hv, ⟨fun t ht x v => (he t ht x v).1, ?_⟩, hb⟩
  · intro T hT
    exact hd.continuousOn.mono (fun _ hp => ⟨⟨hp.1.1, hp.1.2.trans_lt hT.2⟩, trivial⟩)
  · intro t ht x v
    have hc := Landau.hasDerivWithinAt_characteristic (f := g) ht (x + t • v) v
      (hd (t, x + t • v, v) ⟨ht, trivial⟩)
    have hcoll : Landau.transportDerivative g t (x + t • v) v =
        Landau.collision (g t (x + t • v)) v := (he t ht (x + t • v) v).2
    rw [add_sub_cancel_right, hcoll] at hc
    exact hc

/-- Absolute convergence of the centered second moment follows from
the three raw moments. -/
theorem fields {h : V → ℝ} (hu : Landau.FiniteVelocityMoments h)
    (hs : 0 < Landau.rho h ∧ 0 < Landau.theta h) : Fields h :=
  ⟨hu.mass, hu.momentum, hu.energy, hu.centered _, hs⟩

/-- Interpret every conclusion of the library in the independent statement. -/
theorem solution {ε C A D₀ c : ℝ} {f : Gas} {F : X → ℝ}
    (h : Landau.FocusingSolution ε C f F c) (ha : Landau.FurtherConclusions ε A D₀ f F) :
    Solution Landau.M ε C A f F c where
  data := h.initial
  positive := h.positive
  bounded := h.bounded
  smooth := h.smooth
  equation := fun t ht x v => ⟨h.equation.1 t ht x v, h.pointwise t ht x v⟩
  sobolev := by
    obtain ⟨u, hu, hF⟩ := h.regularity.sobolev
    exact ⟨u, hu, fun t => (hF t).apply⟩
  regular := by
    intro t ht
    obtain ⟨u, hu⟩ := h.regularity.bounded (le_refl 2) ht
    exact ⟨‖u‖, (h.regularity t ht).1, hu.norm_le_iff.mp le_rfl⟩
  profile := h.profile
  unique := unique h.unique
  conserved := h.conservation
  moments := h.moments
  trace := h.trace
  terminal := ⟨h.trace_positive, h.trace_conservation⟩
  hydro := by
    constructor
    · intro t ht x
      have hm := h.hydrodynamics.1 t ht x
      exact fields hm (hm.fields_pos (h.positive t ht x))
    · intro b
      obtain ⟨hm, ht, hp, hθ, hi⟩ := h.hydrodynamics.2 b
      exact ⟨fields hm ⟨hp, hθ⟩, ht, hi⟩
  coefficient := ⟨h.coefficient_pos, h.coefficient⟩
  singular := ⟨h.singularity.time, h.singularity.space, h.singularity.cusp⟩
  breakdown := ⟨ha.sharp.bounded, ha.sharp.transport, ha.sharp.compare.1, ha.sharp.compare.2,
    ha.cusp, ha.no_extension⟩

/-- The standalone result also has uniqueness when the competitor
is merely continuous up to the initial time. This follows by comparing
with the controlled solution, which satisfies the equation at zero. -/
theorem Solution.unique_interior {M : ℝ → ℝ} {ε C A c : ℝ} {f : Gas} {F : X → ℝ}
    (h : Solution M ε C A f F c)
    (hε : ε ∈ Ioc (0 : ℝ) ((10 : ℝ) ^ 301)⁻¹) : Landau.UniqueInterior ε f := by
  obtain ⟨_, _, H⟩ := Landau.Numeric.controlled
  obtain ⟨g, hg, _, hs⟩ := H ε hε
  have hc := hg.competitor
  have hd := h.unique (Landau.physical ε g) hs.initial hc.nonneg
    (hs.smooth.differentiableOn (by simp)) hc.velocity
    (fun t ht x v => ⟨hs.equation.1 t ht x v, hs.pointwise t ht x v⟩) hc.bound
  exact fun u hu t ht x v => (hg.unique_interior u hu t ht x v).trans (hd t ht x v)

/-- One fixed set of numerical parameters, including the streaming
constant in the paragraph immediately after Theorem 1. -/
theorem kinetic_focusing_with_bounds :
    ∀ ε ∈ Ioc (0 : ℝ) ((10 : ℝ) ^ 301)⁻¹, InitialBounds ε (10 ^ 300) ∧
      ∃ f F c, Solution Landau.M ε (10 ^ 300) (10 ^ 17) f F c := by
  intro ε hε
  obtain ⟨hi, f, F, c, h⟩ := Landau.kinetic_focusing_with_bounds ε hε
  refine ⟨?_, f, F, c, solution h.main h.further⟩
  obtain ⟨hp, ha, u, hu, B₀, hb, hsum⟩ := initialBounds hi
  exact ⟨hp, ha, u, hu, B₀, hb, hsum.trans (mul_le_mul_of_nonneg_right
    (le_trans (by norm_num) Landau.Numeric.bound_le) hε.1.le)⟩

/-- The constants in the theorem can be chosen before the amplitude. -/
theorem kinetic_focusing_explicit :
    ∃ A : ℝ, 0 < A ∧ ∀ ε ∈ Ioc (0 : ℝ) ((10 : ℝ) ^ 301)⁻¹,
      InitialBounds ε (10 ^ 300) ∧ ∃ f F c, Solution Landau.M ε (10 ^ 300) A f F c :=
  ⟨10 ^ 17, by positivity, kinetic_focusing_with_bounds⟩

/-- Arbitrarily small summed initial norm with the same focusing behaviour. -/
theorem arbitrarily_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε ∈ Ioc (0 : ℝ) ((10 : ℝ) ^ 301)⁻¹, 10 ^ 300 * ε < δ ∧ InitialBounds ε (10 ^ 300) ∧
      ∃ f F c, Solution Landau.M ε (10 ^ 300) (10 ^ 17) f F c := by
  obtain ⟨ε, hp, hb⟩ := exists_between (lt_min (show 0 < ((10 : ℝ)^301)⁻¹ by positivity)
    (show 0 < δ / 10 ^ 300 by positivity))
  obtain ⟨h, h'⟩ := lt_min_iff.mp hb
  exact ⟨ε, ⟨hp, h.le⟩, (lt_div_iff₀' (by positivity)).mp h',
    kinetic_focusing_with_bounds ε ⟨hp, h.le⟩⟩

/-- Theorem 1 and its derivative consequences, with no inputs. -/
theorem kinetic_focusing : KineticFocusing := by
  obtain ⟨A, hA, h⟩ := kinetic_focusing_explicit
  exact ⟨Landau.M, fun s hs => ⟨Landau.M_pos s, Landau.M_spec hs, fun _ => Landau.M_unique⟩,
    ((10 : ℝ) ^ 301)⁻¹, 10 ^ 300, A, by positivity, by positivity, hA, h⟩

/-- The exponent restriction in Remark 2 for arbitrary nonnegative data. -/
theorem exponent_two : ExponentTwo := by
  intro σ hσ F hf he hs
  exact Landau.exponent_two hσ hf he hs

/-- The same conclusion, proved via the three-factor Hölder argument. -/
theorem exponent_two_holder : ExponentTwo := by
  intro σ hσ F _ he hs
  exact Landau.Threshold.freeTail_lt_top_holder hσ he hs

/-- The positively scaled analytic data saturate both regularity thresholds. -/
theorem sharpness : Sharpness := by
  intro ε hε
  obtain ⟨he, ht, hm⟩ := Landau.exponent_two_sharp hε
  exact ⟨fun z => Landau.datum_pos hε z.1 z.2, he, ht, hm, Landau.datum_sobolev_iff hε⟩

end LandauChallenge

namespace Landau

/-- Theorem 1, Remark 2 and sharpness for (1.2) in the standalone statement. -/
theorem challenge_statement :
    LandauChallenge.KineticFocusing ∧ LandauChallenge.ExponentTwo ∧ LandauChallenge.Sharpness :=
  ⟨LandauChallenge.kinetic_focusing, LandauChallenge.exponent_two, LandauChallenge.sharpness⟩

end Landau
