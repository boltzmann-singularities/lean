module

public import BoltzmannBlowup.Fluid.Regular.EntropyEstimate
public import BoltzmannBlowup.Fluid.Regular.ErrorSize

/-!
# A common integrable envelope for prepared data

For `sec:regular`, the initial velocity and the fixed thermal cutoff are
bounded with compact support. Their leading amplitude is controlled by a
quadratic polynomial of velocity on this common support. A fixed power
of this envelope against the Maxwellian is integrable on phase space.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Metric
open scoped RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Regular

open Expansion (lead)

/-- Common spatial support and size bounds on the two macroscopic inputs. -/
structure SeedBounds (u : Vel → Vel) (ψ : Vel → ℝ) (R L : ℝ) : Prop where
  /-- Radius of the ball containing the support. -/
  radius : 0 < R
  /-- Nonnegative velocity bound. -/
  nonneg : 0 ≤ L
  /-- Both inputs vanish beyond this radius. -/
  outside : ∀ x, R ≤ ‖x‖ → u x = 0 ∧ ψ x = 0
  /-- Uniform velocity bound. -/
  velocity : ∀ x, ‖u x‖ ≤ L
  /-- Uniform thermal bound. -/
  thermal : ∀ x, |ψ x| ≤ 1
  /-- Continuity of the initial velocity. -/
  continuous : Continuous u
  /-- Continuity of the fixed thermal cutoff. -/
  cutoff : Continuous ψ

/-- Quadratic velocity envelope for the hydrodynamic amplitude. -/
def velocityEnvelope (L : ℝ) (v : Vel) : ℝ := (L+3)*(1+‖v‖^2)

/-- Common phase majorant independent of both small parameters. -/
def seedMajorant (R L : ℝ) (z : Phase) : ℝ :=
  (closedBall (0:Vel) R).indicator (fun _ => (1:ℝ)) z.1 *
    (velocityEnvelope L z.2 ^ 6 * M z.2)

variable {u : Vel → Vel} {ψ : Vel → ℝ} {R L ε a : ℝ}

/-- Compact support and continuity give common support and norm bounds. -/
theorem seed_bounds (hu : Continuous u) (hs : HasCompactSupport u)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hb : ∀ x, |ψ x| ≤ 1) :
    ∃ R L, SeedBounds u ψ R L := by
  obtain ⟨L,hL⟩ := hs.exists_bound_of_continuous hu
  obtain ⟨r,hr⟩ := (hs.isCompact.union hc.isCompact).isBounded.subset_closedBall 0
  refine ⟨|r|+1,L,by positivity,(norm_nonneg _).trans (hL 0),?_,hL,hb,hu,hψ⟩
  intro x hx
  have h : x ∉ tsupport u ∪ tsupport ψ := by
    intro hm
    have hxr := hr hm
    rw [mem_closedBall,dist_zero_right] at hxr
    linarith only [hx,hxr,le_abs_self r]
  exact ⟨image_eq_zero_of_notMem_tsupport (fun hm => h (Or.inl hm)),
    image_eq_zero_of_notMem_tsupport (fun hm => h (Or.inr hm))⟩

/-- Integrability of the phase majorant. -/
theorem integrable_seedMajorant (R L : ℝ) :
    Integrable (seedMajorant R L) (volume.prod volume) := by
  have h₁ : Integrable ((closedBall (0:Vel) R).indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have ht : Function.HasTemperateGrowth (velocityEnvelope L) :=
    (Function.HasTemperateGrowth.const _).mul
      ((Function.HasTemperateGrowth.const _).add (Function.hasTemperateGrowth_norm_sq Vel))
  exact h₁.mul_prod (integrable_mul_M (ht.pow 6))

/-- The envelope dominates the weight of the preparation norm. -/
theorem bracket_sq_le_envelope (hL : 0 ≤ L) (v : Vel) :
    bracket v ^ (2:ℝ) ≤ velocityEnvelope L v := by
  rw [Real.rpow_two,bracket_sq,velocityEnvelope]
  exact le_mul_of_one_le_left (by positivity) (by linarith)

/-- The envelope is at least one. -/
theorem velocityEnvelope_one (hL : 0 ≤ L) (v : Vel) : 1 ≤ velocityEnvelope L v := by
  have h := bracket_sq_le_envelope hL v
  rw [Real.rpow_two,bracket_sq] at h
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans h

/-- Control of the pure velocity amplitude. -/
theorem SeedBounds.inner (hs : SeedBounds u ψ R L) (x v : Vel) :
    |⟪v,u x⟫| ≤ L * (1+‖v‖^2) := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [mul_comm]
  exact mul_le_mul (hs.velocity x) (by nlinarith [sq_nonneg (‖v‖-1)]) (norm_nonneg _) hs.nonneg

private theorem thermal_bound (v : Vel) : |Expansion.C v| ≤ 3 * (1+‖v‖^2) := by
  unfold Expansion.C
  rw [abs_le]
  constructor <;> nlinarith only [sq_nonneg ‖v‖]

/-- The leading fluctuation and its velocity part satisfy the scalar
hypotheses, uniformly over the whole preparation interval. -/
theorem SeedBounds.amplitude (hs : SeedBounds u ψ R L)
    (hε : 0 < ε) (hε' : ε ≤ 1) (ha : a ∈ parameters ε) (x v : Vel) :
    AmplitudeBounds ε (Real.sqrt ε) (velocityEnvelope L v)
      (lead (u x) (a*ψ x) v) ⟪v,u x⟫ := by
  have hr := Real.sqrt_le_one.mpr hε'
  have hθ : |a * ψ x| ≤ Real.sqrt ε := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hs.thermal x)).trans (parameter_abs ha)
  have he : |Expansion.C v * (a * ψ x)| ≤ Real.sqrt ε * (3*(1+‖v‖^2)) := by
    rw [abs_mul,mul_comm]
    exact mul_le_mul hθ (thermal_bound v) (abs_nonneg _) (Real.sqrt_nonneg _)
  have hL := hs.nonneg
  have hA : velocityEnvelope L v = L*(1+‖v‖^2) + 3*(1+‖v‖^2) := by rw [velocityEnvelope,add_mul]
  refine ⟨hε,Real.le_sqrt_of_sq_le (by nlinarith),hr,velocityEnvelope_one hL v,?_,?_,?_⟩
  · rw [lead,hA]
    exact (abs_add_le _ _).trans (add_le_add (hs.inner x v)
      (he.trans (mul_le_of_le_one_left (by positivity) hr)))
  · rw [hA]
    exact (hs.inner x v).trans (le_add_of_nonneg_right (by positivity))
  · rw [lead,add_sub_cancel_left,hA]
    exact he.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
      (Real.sqrt_nonneg _))

end BoltzmannBlowup.Fluid.Regular
