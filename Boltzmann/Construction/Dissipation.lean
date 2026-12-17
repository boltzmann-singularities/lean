module

public import Boltzmann.Construction.Sample
public import Boltzmann.Construction.Barrier
public import Boltzmann.Geometry.Phi

/-!
# The vector of words and its dissipative quadratic form

The noncutoff proof of Proposition 3 (`prop:uniform`) uses a vector of scalar
words, with a finite Euclidean norm. We retain the dissipation on the whole
velocity ball of radius L/16. The smaller angular region used in (4.8) `eq:cross`
will be estimated by restriction of this positive form.

Main declarations
* `pack`
* `dissipation`
* `dissipation_nonneg`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set MeasureTheory Geometry

variable {ι : Type*} [Fintype ι] {G : ι → Vel → ℝ}

/-- Euclidean vector of the component values. -/
def pack (G : ι → Vel → ℝ) (v : Vel) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => G i v)

omit [Fintype ι] in
/-- Components of the word vector. -/
@[simp] theorem pack_apply (G : ι → Vel → ℝ) (v : Vel) (i : ι) :
    pack G v i = G i v := rfl

/-- Each component is controlled by the joint Euclidean norm. -/
theorem abs_le_pack (G : ι → Vel → ℝ) (v : Vel) (i : ι) :
    |G i v| ≤ ‖pack G v‖ := PiLp.norm_apply_le (pack G v) i

omit [Fintype ι] in
/-- Continuity of all components gives continuity of the word vector. -/
theorem continuous_pack (hG : ∀ i, Continuous (G i)) : Continuous (pack G) :=
  (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp (continuous_pi hG)

/-- Velocity jump region in the fixed product space. -/
def smallSamples (δ : ℝ) (x v : Vel) : Set Fixed.Sample :=
  {u | 0 < u.2.1 ∧ ‖u.1‖ * u.2.1 ≤ δ * L x v}

/-- Measurability of the velocity cutoff. -/
theorem measurableSet_smallSamples (δ : ℝ) (x v : Vel) :
    MeasurableSet (smallSamples δ x v) :=
  (measurableSet_lt measurable_const measurable_snd.fst).inter
    (measurableSet_le (measurable_fst.norm.mul measurable_snd.fst) measurable_const)

/-- Nonlocal dissipation on the ball, in translated collision coordinates. -/
def dissipation (γ : ℝ) (μ : Measure ℝ) (n : ℕ) (f : Vel → ℝ) (G : ι → Vel → ℝ)
    (x v : Vel) : ℝ :=
  ∫ u in smallSamples (1/16) x v, f (v+u.1) * radialApprox γ n ‖u.1‖ *
    ‖pack G (v + Fixed.offset u) - pack G v‖ ^ 2 ∂Fixed.sampleLaw μ

/-- Nonnegativity, including when no jump at the given scale contributes. -/
theorem dissipation_nonneg {n : ℕ} (hn : 0 < n) {f : Vel → ℝ} (hf : ∀ z, 0 ≤ f z)
    (γ : ℝ) (μ : Measure ℝ) (G : ι → Vel → ℝ) (x v : Vel) :
    0 ≤ dissipation γ μ n f G x v :=
  integral_nonneg fun u => mul_nonneg
    (mul_nonneg (hf _) (radialApprox_nonneg γ (Nat.cast_pos.mpr hn) (norm_nonneg u.1)))
    (sq_nonneg _)

end Boltzmann
