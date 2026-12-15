module

public import BoltzmannBlowup.Fluid.Rough.Compatibility
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# The normed product for hypothesis (H)

For `eq:profile` and Remark 2, the ambient Banach space has the L⁶
norm of the field plus the three L² norms of its gradient columns.
We use a finite ℓ¹ sum so that the norm is the exact one used for
representatives in `Rough.size`. Testing against a smooth compactly
supported function defines a continuous linear map by Hölder.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.CompactProfile

open Rough

/-- The velocity exponent is in the normed range. -/
scoped instance six : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Three gradient columns, with the sum of their L² norms. -/
abbrev Derivatives := PiLp 1 (fun _ : Idx => Lp Vel 2 (volume : Measure Vel))

/-- The complete product before imposing the weak derivative identities. -/
abbrev Ambient :=
  WithLp 1 (Lp Vel 6 (volume : Measure Vel) × Derivatives)

/-- Pair of Lᵖ classes associated to given representatives. -/
def pair (A : Data) (ha : FiniteX A) : Ambient :=
  WithLp.toLp 1 (ha.value.toLp A.1,WithLp.toLp 1 fun i => (ha.column i).toLp (A.2 i))

/-- Equality between the norm in the product and the sum norm on representatives. -/
theorem pair_norm (A : Data) (ha : FiniteX A) : ‖pair A ha‖ = size A := by
  rw [WithLp.prod_norm_eq_of_L1,PiLp.norm_eq_of_L1]
  change ‖ha.value.toLp A.1‖ + (∑ i, ‖(ha.column i).toLp (A.2 i)‖) = _
  simp only [Lp.norm_toLp,size,grad]

/-- Equality of the actual distances before and after passing to Lᵖ classes. -/
theorem pair_dist (A B : Data) (ha : FiniteX A) (hb : FiniteX B) :
    dist (pair A ha) (pair B hb) = size (A - B) := by
  rw [dist_eq_norm_sub,← pair_norm (A-B) (ha.sub hb)]
  congr 1

/-- Continuous bilinear multiplication, vector first and scalar second. -/
def times : Vel →L[ℝ] ℝ →L[ℝ] Vel := (ContinuousLinearMap.lsmul ℝ ℝ (E := Vel)).flip

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {φ : Vel → ℝ} {u : Vel → Vel}

/-- The test product belongs to L¹ for all exponents considered here. -/
theorem product_integrable (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hu : MemLp u p volume) : Integrable (fun x => φ x • u x) := by
  have hq : MemLp φ p.conjExponent volume := hφ.memLp_of_hasCompactSupport hc
  exact memLp_one_iff_integrable.mp (times.memLp_of_bilin 1 hu hq)

/-- The weighted integral of an Lᵖ velocity is continuous and linear. -/
def test (p : ℝ≥0∞) [Fact (1 ≤ p)] (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Lp Vel p (volume : Measure Vel) →L[ℝ] Vel := by
  have : Fact (1 ≤ p.conjExponent) := ⟨le_self_add⟩
  have hq : MemLp φ p.conjExponent volume := hφ.memLp_of_hasCompactSupport hc
  exact (times.lpPairing volume p p.conjExponent).flip (hq.toLp φ)

/-- Computation of a test on a representative. -/
theorem test_pair (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hu : MemLp u p volume) : test p hφ hc (hu.toLp u) = ∫ x, φ x • u x := by
  have : Fact (1 ≤ p.conjExponent) := ⟨le_self_add⟩
  have hq : MemLp φ p.conjExponent volume := hφ.memLp_of_hasCompactSupport hc
  change times.lpPairing volume p p.conjExponent (hu.toLp u) (hq.toLp φ) = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp,hq.coeFn_toLp] with x hx hy
  rw [hx,hy]
  rfl

end BoltzmannBlowup.Fluid.CompactProfile
