module

public import BoltzmannBlowup.Fluid.HeatExpansion.Point
public import BoltzmannBlowup.Fluid.Expansion.Sample
public import BoltzmannBlowup.Fluid.Thermal.Basic

/-!
# Cancellation of the order-one thermal residual

The profile of §2 (`sec:regular`, `eq:approx`) satisfies the
exact comparison equation with three explicit collision sources
and an order-ε remainder. `compatible` verifies the two pointwise
fluid identities used in the calculation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal.Profile

open Expansion BoltzmannBlowup.Fluid.Regular

namespace Point.Compatible

variable {P : Point}

/-- The first correction is polynomially bounded with all derivatives. -/
theorem first_growth (h : P.Compatible) : Function.HasTemperateGrowth P.first :=
  h.velocity.first_growth.add (linear_offset.scale (P.jet.theta ^ 2)).growth

/-- The linearised operator on the comparison profile cancels the leading transport
and the leading quadratic collision term. -/
theorem linear_profile (h : P.Compatible) (ε : ℝ) (v : Vel) :
    -2 * Γ sqrtM (P.profile ε) v =
      ε * (Γ (weighted P.jet.zeroth) (weighted P.jet.zeroth) v -
        sqrtM v * P.jet.transportZero v) := by
  have h₀ : LinearAction P.jet.zeroth (fun _ => 0) :=
    linear_lead P.jet.u P.jet.theta
  change lin (fun w => P.jet.zeroth w + ε * P.first w) v = _
  rw [lin_add (g := fun w => ε * P.first w) h₀.growth
    ((Function.HasTemperateGrowth.const ε).mul h.first_growth),
    h₀.apply,lin_scale,h.first_balance,weighted,mul_zero,zero_add]

/-- Reformulation of the order-one streaming term as a bilinear collision source. -/
theorem second_balance (h : P.Compatible) (v : Vel) :
    Γ sqrtM P.source₁ v = sqrtM v * (P.timeZero v + P.transportFirst v) := by
  have he := lin_scale (-2) P.preimage v
  rw [h.linear_preimage.apply,weighted] at he
  unfold Point.source₁
  rw [lin] at he
  linarith only [he]

/-- Full comparison equation at a point, before interpreting the transport
derivative along a free flight. -/
theorem equation (h : P.Compatible) {ε : ℝ} (hε : 0 < ε) (v : Vel) :
    P.derivative ε v =
      ε⁻¹ * Γ (P.profile ε) (P.profile ε) v +
        2 * ε⁻¹ ^ 2 * Γ sqrtM (P.profile ε) v +
        Γ sqrtM P.source₁ v + Γ P.source₂ (P.source₃ ε) v + P.remainder ε v := by
  have hΓ : Γ (P.profile ε) (P.profile ε) v + ε * Γ P.source₂ (P.source₃ ε) v =
      Γ (weighted P.jet.zeroth) (weighted P.jet.zeroth) v :=
    gamma_remainder ε (temperate_lead P.jet.u P.jet.theta) h.first_growth v
  rw [Point.derivative,Point.remainder,weighted]
  field_simp
  linear_combination h.linear_profile ε v - ε * hΓ - ε ^ 2 * h.second_balance v

end Point.Compatible

/-- Sample the given trajectory and temperature, scaling the temperature by the
chosen amplitude. -/
def value (S : ℝ) (U : Field) (p θ : ℝ → Vel → ℝ) (a t : ℝ) (x : Vel) : Point where
  jet := sample S U p (θ t) a t x
  dot := a * hydroTime S θ t x
  gradDot i := a * xDeriv [i] (hydroTime S θ t) x

/-- The actual two-term fluctuation used for the comparison theorem. -/
def approximation (ε S : ℝ) (U : Field) (p θ : ℝ → Vel → ℝ) (a : ℝ) : Gas :=
  fun t x => (value S U p θ a t x).profile ε

variable {S t : ℝ} {U : Field} {p θ : ℝ → Vel → ℝ}

/-- Both compatibility relations are valid on the closed fluid slab. -/
theorem compatible (hu : HydroSolution S U p) (h : Heat S U θ) (a : ℝ)
    (ht : t ∈ Icc 0 S) (x : Vel) : (value S U p θ a t x).Compatible := by
  refine ⟨sample_compatible hu _ a ht x,?_⟩
  have hc (i : Idx) : (value S U p θ a t x).matrix i i =
      a * (U t x i * xDeriv [i] (θ t) x - 3 * xDeriv [i,i] (θ t) x) := by
    unfold Point.matrix
    simp only [value,sample]
    ring
  simp_rw [hc,← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum]
  change a * hydroTime S θ t x = _
  linear_combination a * h.equation t ht x

end BoltzmannBlowup.Fluid.Thermal.Profile
