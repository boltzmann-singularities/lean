module

public import BoltzmannBlowup.Fluid.Expansion.Sizes

/-!
# Estimates for the approximate fluctuation

This file applies the coefficient bounds of §2 (`sec:regular`,
`eq:approx`) to the comparison equation. The estimates for the
three collision sources and the residual use `correctionBound`.
The profile bound is independent of the cutoff, and the initial
error and the squared difference from the leading fluctuation are
both of order ε².
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Expansion

open Energy BoltzmannBlowup.Fluid.Regular

namespace FixedControl

variable {S ε H : ℝ} {U : Field} {p : Scalar} {ψ : Vel → ℝ}

/-- Scale-independent bound on the comparison profile. -/
theorem profile {B : ℝ} (hc : FixedControl S U p ψ H)
    (hu : Controlled S (liftWeight (fun t x v => ⟪v, U t x⟫)) B)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hb : ε * H ≤ 1)
    (a : Amplitude) (ha : a.val ^ 2 ≤ ε) :
    Controlled S (expansion ε S U p ψ a.val) (4 * B + 6) := by
  have ht := weighted_scale hc.thermal a.val
  have hf := weighted_scale (hc.first a) ε
  have he : expansion ε S U p ψ a.val =
      liftWeight (fun t x v => (⟪v, U t x⟫ + a.val * (C v * ψ x)) +
        ε * (sample S U p ψ a.val t x).first v) := by
    funext t x v
    simp only [expansion, Jet.profile, liftWeight, weighted, Jet.zeroth, lead, sample]
    ring
  rw [he]
  exact (weighted_add (weighted_add hu ht) hf).widen
    (profile_size B hc.nonneg hε hε' hb ha)

/-- The source paired against the equilibrium is the polynomial preimage. -/
theorem source₁ (hc : FixedControl S U p ψ H) (a : Amplitude) :
    Controlled S (fun t x => (sample S U p ψ a.val t x).source₁)
      (correctionBound H) :=
  (weighted_scale (hc.second a) (-2)).widen
    (by linarith only [hc.nonneg, correctionBound_ge hc.nonneg])

/-- The second source is the first correction itself. -/
theorem source₂ (hc : FixedControl S U p ψ H) (a : Amplitude) :
    Controlled S (fun t x => (sample S U p ψ a.val t x).source₂)
      (correctionBound H) :=
  (hc.first a).widen (by linarith only [hc.nonneg, correctionBound_ge hc.nonneg])

/-- The third source pairs with the first correction to cancel all higher
quadratic collision terms. -/
theorem source₃ (hc : FixedControl S U p ψ H) (a : Amplitude)
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    Controlled S (fun t x => (sample S U p ψ a.val t x).source₃ ε)
      (correctionBound H) := by
  refine (weighted_sub (weighted_scale (hc.leading a) (-2))
    (weighted_scale (hc.first a) ε)).widen ?_
  have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε.le hε' 2) hc.nonneg
  linarith only [hs, correctionBound_ge hc.nonneg]

/-- Only the small thermal error and the order-ε time correction are left. -/
theorem remainder {W δ : ℝ} {r : Radius} (hc : FixedControl S U p (cutoff r) H)
    (hw : Controlled S (liftWeight (scaledThermal U r)) W)
    (hr : 4 * W ≤ δ * r.val ^ 2) (a : Amplitude) (ha : a.val ^ 2 ≤ ε) :
    Controlled S (fun t x => (sample S U p (cutoff r) a.val t x).remainder ε)
      (correctionBound H * ε ^ 2 + δ * a.val ^ 2) := by
  simp only [Jet.remainder, thermal_linear, thermal_quadratic S U p (cutoff r) a.val]
  exact (weighted_add (weighted_add
    (weighted_scale hw (a.val / r.val)) (weighted_scale hc.quadratic (a.val ^ 2)))
    (weighted_scale (hc.time a) ε)).widen (residual_size hc.nonneg hr ha)

/-- At time zero the two leading polynomials agree exactly. -/
theorem initial (hc : FixedControl S U p ψ H) (hS : 0 ≤ S) (ε : ℝ) (a : Amplitude) :
    InitialError (correctionBound H * ε ^ 2) (datum ε (U 0) ψ a.val)
      (expansion ε S U p ψ a.val 0) := by
  let F := liftWeight (fun t x v => ε * ((sample S U p ψ a.val t x).zeroth v ^ 2 -
    (sample S U p ψ a.val t x).first v))
  have hf : Controlled S F (ε ^ 2 * (2 * (H + H))) :=
    weighted_scale (weighted_sub (hc.square a) (hc.first a)) ε
  have he : (fun x v => datum ε (U 0) ψ a.val x v - expansion ε S U p ψ a.val 0 x v) =
      F 0 := by
    funext x v
    simp only [F, liftWeight, weighted, datum, expansion, Jet.profile, Jet.zeroth, sample]
    ring
  intro l hl
  rw [he]
  refine (hf.phase l hl 0 ⟨le_rfl, hS⟩).2.trans ?_
  rw [mul_comm (ε ^ 2)]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [hc.nonneg, correctionBound_ge hc.nonneg]) (sq_nonneg _)

/-- The approximation is close to the leading fluctuation in velocity L²,
uniformly over the space-time slab. -/
theorem slice (hc : FixedControl S U p ψ H) (ε : ℝ) (a : Amplitude)
    {t : ℝ} (ht : t ∈ Icc 0 S) (x : Vel) :
    SquareBound volume (fun v => expansion ε S U p ψ a.val t x v -
      sqrtM v * lead (U t x) (a.val * ψ x) v) (correctionBound H * ε ^ 2) := by
  have he : (fun v => expansion ε S U p ψ a.val t x v -
      sqrtM v * lead (U t x) (a.val * ψ x) v) =
      fun v => ε * liftWeight
        (fun s y w => (sample S U p ψ a.val s y).first w) t x v := by
    funext v
    simp only [liftWeight, weighted, expansion, Jet.profile, Jet.zeroth, sample]
    ring
  rw [he]
  refine ((controlled_slice (hc.first a) ht x).scale ε).widen ?_
  rw [mul_comm (ε ^ 2)]
  exact mul_le_mul_of_nonneg_right (correctionBound_slice hc.nonneg) (sq_nonneg _)

end FixedControl

end BoltzmannBlowup.Fluid.Expansion
