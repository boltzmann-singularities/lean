module

public import BoltzmannBlowup.Fluid.HeatExpansion.Flight
public import BoltzmannBlowup.Fluid.HeatExpansion.Family
public import BoltzmannBlowup.Fluid.Expansion.Sizes

/-!
# Control of all terms in the thermal profile

In §2 (`sec:regular`, `eq:approx`) one uniform squared Sobolev bound
applies to all four coefficients in `Bounds`. Its consequences are
the comparison equation with controlled sources and the squared
order-ε estimates in `Bounds.difference`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal.Profile

open Expansion Energy

/-- A common squared energy bound over the full unit range of amplitudes. -/
structure Bounds (S : ℝ) (U : Field) (p θ : ℝ → Vel → ℝ) (H : ℝ) : Prop where
  /-- Nonnegativity. -/
  nonneg : 0 ≤ H
  /-- The leading hydrodynamic coefficient. -/
  zero : ∀ a : Amplitude, Controlled S (leading U θ a.val) H
  /-- First correction. -/
  first : ∀ a : Amplitude, Controlled S
    (liftWeight (fun t x v => (value S U p θ a.val t x).first v)) H
  /-- Collision preimage of the order-one streaming. -/
  preimage : ∀ a : Amplitude, Controlled S
    (liftWeight (fun t x v => (value S U p θ a.val t x).preimage v)) H
  /-- Time derivative of the first correction. -/
  time : ∀ a : Amplitude, Controlled S
    (liftWeight (fun t x v => (value S U p θ a.val t x).timeFirst v)) H

variable {S ε H : ℝ} {U : Field} {p θ : ℝ → Vel → ℝ}

/-- Uniform control is a consequence solely of the regularity of the fluid fields. -/
theorem bounds (hu : HydroSolution S U p) (h : Heat S U θ) :
    ∃ H, Bounds S U p θ H := by
  have hf := family hu h
  obtain ⟨A,hA,ha⟩ := hf.jet.zeroth.controlled
  obtain ⟨B,hB,hb⟩ := hf.first.controlled
  obtain ⟨D,hD,hd⟩ := hf.preimage.controlled
  obtain ⟨E,hE,he⟩ := hf.timeFirst.controlled
  refine ⟨A+B+D+E,by positivity,fun a => (ha a).widen ?_,fun a => (hb a).widen ?_,
    fun a => (hd a).widen ?_,fun a => (he a).widen ?_⟩
  all_goals linarith only [hA,hB,hD,hE]

namespace Bounds

/-- Bound of the leading polynomial in the notation of the weighted estimates. -/
theorem weighted_zero (hb : Bounds S U p θ H) (a : Amplitude) :
    Controlled S (liftWeight (fun t x v => (value S U p θ a.val t x).jet.zeroth v)) H :=
  hb.zero a

/-- Uniform estimate of the thermal approximation, with only the time derivative
of the first correction entering the small remainder. -/
theorem equation (hb : Bounds S U p θ H) (hu : HydroSolution S U p) (h : Heat S U θ)
    (hε : 0 < ε) (he : ε ≤ 1) (a : Amplitude) :
    Approximation ε S (4*H) (correctionBound H) (correctionBound H * ε^2)
      (approximation ε S U p θ a.val) := by
  let P := value S U p θ a.val
  have hH := hb.nonneg
  have hV := correctionBound_ge hH
  have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε.le he 2) hH
  refine ⟨(weighted_add (hb.weighted_zero a) (weighted_scale (hb.first a) ε)).widen ?_,
    fun t x => (P t x).source₁,fun t x => (P t x).source₂,
    fun t x => (P t x).source₃ ε,fun t x => (P t x).remainder ε,
    (weighted_scale (hb.preimage a) (-2)).widen ?_,(hb.first a).widen ?_,
    (weighted_sub (weighted_scale (hb.weighted_zero a) (-2))
      (weighted_scale (hb.first a) ε)).widen ?_,
    (weighted_scale (hb.time a) ε).widen ?_,along_flight hu h hε a.val⟩
  · linarith only [hs]
  · linarith only [hH,hV]
  · linarith only [hH,hV]
  · linarith only [hs,hV]
  · rw [mul_comm (ε ^ 2)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hH,hV]) (sq_nonneg _)

/-- The difference from the leading mode is small in the full comparison norm. -/
theorem difference (hb : Bounds S U p θ H) (ε : ℝ) (a : Amplitude) :
    Controlled S (fun t x v => approximation ε S U p θ a.val t x v -
      leading U θ a.val t x v) (ε^2 * H) := by
  have he : (fun t x v => approximation ε S U p θ a.val t x v -
      leading U θ a.val t x v) =
      liftWeight (fun t x v => ε * (value S U p θ a.val t x).first v) := by
    funext t x v
    simp only [approximation,Point.profile,liftWeight,weighted,leading,Jet.zeroth,value,sample]
    ring
  rw [he]
  exact weighted_scale (hb.first a) ε

/-- Initial comparison with the leading coefficient. -/
theorem initial (hb : Bounds S U p θ H) (hS : 0 ≤ S) (ε : ℝ) (a : Amplitude) :
    SmallInitial (correctionBound H * ε^2) (approximation ε S U p θ a.val 0)
      (leading U θ a.val 0) := by
  intro l hl
  refine ((hb.difference ε a).widen ?_).phase l hl 0 ⟨le_rfl,hS⟩
  rw [mul_comm (ε^2)]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [hb.nonneg,correctionBound_ge hb.nonneg]) (sq_nonneg _)

/-- The same order of smallness holds in velocity L² at every point of the slab. -/
theorem slice (hb : Bounds S U p θ H) (ε : ℝ) (a : Amplitude) {t : ℝ}
    (ht : t ∈ Icc 0 S) (x : Vel) :
    SquareBound volume
      (fun v => approximation ε S U p θ a.val t x v - leading U θ a.val t x v)
      (correctionBound H * ε^2) := by
  refine (controlled_slice (hb.difference ε a) ht x).widen ?_
  convert! mul_le_mul_of_nonneg_right (correctionBound_slice hb.nonneg) (sq_nonneg ε)
    using 1
  ring

end Bounds

end BoltzmannBlowup.Fluid.Thermal.Profile
