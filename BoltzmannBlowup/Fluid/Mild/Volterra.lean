module

public import BoltzmannBlowup.Fluid.Mild.Transport
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Weighted Gronwall estimate along characteristics

Section 5, `sec:perturbation`. Theorem `volterra_bound` upgrades an
arbitrary finite bound using only a pointwise estimate for the source
at one time. The preliminary bound can be very large and disappears
on iteration. This is useful when comparing two different weights.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open BoltzmannBlowup.Fluid.Gain

namespace BoltzmannBlowup.Fluid.Mild

/-- A nonnegative weight comparable along free flights in the closed slab. -/
structure FlightWeight (ε U L : ℝ) (W : Gas) : Prop where
  /-- Positivity of the comparison constant. -/
  const_pos : 0 < L
  /-- Nonnegative weights. -/
  nonneg : ∀ t ∈ Icc 0 U, ∀ x v, 0 ≤ W t x v
  /-- Control of the weight earlier on the same characteristic. -/
  compare : ∀ t ∈ Icc 0 U, ∀ s ∈ Icc 0 t, ∀ x v,
    W s (freeX ε (s - t) x v) v ≤ L * W t x v

/-- The transported envelope has comparison constant one. -/
theorem envelope_flightWeight (ε T U : ℝ) : FlightWeight ε U 1 (envelope ε T) := by
  refine ⟨zero_lt_one, fun _ _ _ _ => (Gain.envelope_pos _ _ _ _ _).le, ?_⟩
  intro t _ s _ x v
  rw [envelope_flight, one_mul]

/-- The source integrated along characteristics with an exponential
weight and a time-independent comparison constant. -/
theorem response_bound {ε T U K L D : ℝ} {W S : Gas}
    (hT : 0 ≤ T) (hK : 0 ≤ K) (hD : 0 ≤ D) (hw : FlightWeight ε U L W)
    (hi : ∀ y v, IntegrableOn (fun s => S s (freeX ε s y v) v) (Icc 0 U))
    (hb : ∀ s ∈ regularTimes T U, ∀ x v,
      |S s x v| ≤ K * (D * clock T (2 * (K * L)) s) * timeWeight T s * W s x v)
    (t : ℝ) (ht : t ∈ Icc 0 U) (x v : Vel) :
    |transportIntegral ε S t x v| ≤ D / 2 * clock T (2 * (K * L)) t * W t x v := by
  have hs : IntegrableOn (fun s => S s (freeX ε (s - t) x v) v) (Icc 0 t) := by
    have h := (hi (freeX ε (-t) x v) v).mono_set (Icc_subset_Icc le_rfl ht.2)
    simpa only [freeX_add, sub_eq_add_neg] using h
  refine (clock_estimate (C := K * L) hT ht.1 (mul_nonneg hD (hw.nonneg t ht x v)) hs
    ?_).trans_eq (by ring)
  intro s hs'
  have hu : s ∈ regularTimes T U := ⟨Icc_subset_Icc le_rfl ht.2 hs'.1, hs'.2⟩
  refine (hb s hu (freeX ε (s - t) x v) v).trans ?_
  have hc := clock_pos T (2 * (K * L)) s
  have hk := timeWeight_nonneg T s
  exact (mul_le_mul_of_nonneg_left (hw.compare t ht s hs'.1 x v) (by positivity)).trans_eq
    (by ring)

/-- A characteristic integral equation with a pointwise linear growth estimate.
The derivative of the unknown or its supremum is not needed. -/
structure Volterra (ε T U A K : ℝ) (W F S : Gas) : Prop where
  /-- Integrable source along every trajectory. -/
  integrable : ∀ y v, IntegrableOn (fun s => S s (freeX ε s y v) v) (Icc 0 U)
  /-- Pointwise mild identity. -/
  mild : ∀ t ∈ Icc 0 U, ∀ y v,
    F t (freeX ε t y v) v = F 0 y v + ∫ s in Icc 0 t, S s (freeX ε s y v) v
  /-- Initial estimate. -/
  initial : ∀ x v, |F 0 x v| ≤ A * W 0 x v
  /-- At any one spacetime point, a bound on the velocity slice controls
  the source there. -/
  estimate : ∀ t ∈ regularTimes T U, ∀ x, ∀ a : ℝ, 0 ≤ a →
    (∀ z, |F t x z| ≤ a * W t x z) → ∀ v,
      |S t x v| ≤ K * a * timeWeight T t * W t x v

private theorem volterra_step {ε T U A K L D : ℝ} {W F S : Gas}
    (hT : 0 ≤ T) (hK : 0 ≤ K) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hw : FlightWeight ε U L W) (h : Volterra ε T U A K W F S)
    (hb : ∀ t ∈ Icc 0 U, ∀ x v, |F t x v| ≤ D * clock T (2 * (K * L)) t * W t x v) :
    ∀ t ∈ Icc 0 U, ∀ x v,
      |F t x v| ≤ (L * A + D / 2) * clock T (2 * (K * L)) t * W t x v := by
  intro t ht x v
  have hL := hw.const_pos
  have hW := hw.nonneg t ht x v
  have he := response_bound hT hK hD hw h.integrable
    (fun s hs y => h.estimate s hs y _ (mul_nonneg hD (clock_pos _ _ _).le) (hb s hs.1 y))
    t ht x v
  have hi := (h.initial (freeX ε (-t) x v) v).trans
    (mul_le_mul_of_nonneg_left (by
      simpa only [zero_sub] using hw.compare t ht 0 ⟨le_rfl,ht.1⟩ x v) hA)
  have hc := clock_one (show 0 ≤ 2 * (K * L) by positivity) T t
  have heq : F t x v = F 0 (freeX ε (-t) x v) v + transportIntegral ε S t x v := by
    simpa only [freeX_add, add_neg_cancel, freeX_zero, transportIntegral, sub_eq_add_neg]
      using h.mild t ht (freeX ε (-t) x v) v
  rw [heq]
  refine (abs_add_le _ _).trans ((add_le_add hi he).trans ?_)
  linarith only [le_mul_of_one_le_right (show 0 ≤ A * (L * W t x v) by positivity) hc]

/-- Gronwall estimate uniform up to the end of the slab. The input is
only required to have *some* finite bound in the comparison weight. -/
theorem volterra_bound {ε T U A K L : ℝ} {W F S : Gas}
    (hT : 0 ≤ T) (hK : 0 ≤ K) (hA : 0 ≤ A) (hw : FlightWeight ε U L W)
    (h : Volterra ε T U A K W F S) (hfinite : ∃ D : ℝ, 0 ≤ D ∧ Control U W F D) :
    Control U W F (2 * (L * A) * clock T (2 * (K * L)) U) := by
  obtain ⟨D, hD, hd⟩ := hfinite
  have hL := hw.const_pos
  have hr : 0 ≤ 2 * (K * L) := by positivity
  let E := clock T (2 * (K * L))
  have iter (n : ℕ) : ∀ t ∈ Icc 0 U, ∀ x v,
      |F t x v| ≤ (2 * (L * A) + D * (1 / 2) ^ n) * E t * W t x v := by
    induction n with
    | zero =>
      intro t ht x v
      rw [pow_zero, mul_one]
      exact (hd t ht x v).trans (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_left (by positivity : 0 ≤ 2 * (L * A))).trans
          (le_mul_of_one_le_right (by positivity) (clock_one hr T t))) (hw.nonneg t ht x v))
    | succ n ih =>
      have hstep := volterra_step hT hK hA (by positivity) hw h ih
      rw [show (2 * (L * A) + D * (1 / 2) ^ (n + 1)) =
        L * A + (2 * (L * A) + D * (1 / 2) ^ n) / 2 by rw [pow_succ]; ring]
      exact hstep
  intro t ht x v
  have hn : Tendsto (fun n : ℕ => (2 * (L * A) + D * (1 / 2) ^ n) * E t * W t x v)
      atTop (𝓝 (2 * (L * A) * E t * W t x v)) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simpa only [mul_zero, add_zero] using
      ((((hp.const_mul D).const_add (2 * (L * A))).mul_const (E t)).mul_const (W t x v))
  exact (ge_of_tendsto hn (Eventually.of_forall (fun n => iter n t ht x v))).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (clock_mono hr T ht.2) (by positivity)) (hw.nonneg t ht x v))

end BoltzmannBlowup.Fluid.Mild
