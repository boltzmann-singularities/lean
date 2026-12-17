module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Differentiating by dyadic increments

In §2.4 after `eq:product` (2.8), the regularity in Theorem 1
(`theo:main`) follows directly from mixed differences. At one base point the second
mixed differences make the dyadic slopes converge geometrically. They
also make the limit additive. The first differences bound the limit,
so it is real-linear. `linear_remainder` gives a quadratic error estimate
uniform with respect to the base point whenever the given constants are.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace BoltzmannSoft.Regular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : E → ℝ} {z : E} {A B : ℝ}

/-- The difference quotient on a phase line. -/
def quotient (G : E → ℝ) (z h : E) (r : ℝ) : ℝ :=
  r⁻¹ * (G (z + r • h) - G z)

/-- The bound on two increments at a single point. -/
def SecondBound (G : E → ℝ) (z : E) (B : ℝ) : Prop :=
  ∀ h k : E, ‖h‖ ≤ 1 → ‖k‖ ≤ 1 →
    |(G (z + h + k) - G (z + h)) - (G (z + k) - G z)| ≤ B * ‖h‖ * ‖k‖

/-- The dyadic step in the approximating sequence. -/
private def dyadic (n : ℕ) : ℝ := (1/2 : ℝ) ^ n

private theorem dyadic_pos (n : ℕ) : 0 < dyadic n := by unfold dyadic; positivity

private theorem dyadic_tendsto : Tendsto dyadic atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem eventually_small (h : E) :
    ∀ᶠ n in atTop, ‖dyadic n • h‖ ≤ 1 := by
  have hl : Tendsto (fun n => ‖dyadic n • h‖) atTop (𝓝 0) := by
    simpa using (dyadic_tendsto.smul_const h).norm
  exact (hl.eventually_lt_const zero_lt_one).mono fun _ hh => hh.le

private theorem slope_step (hs : SecondBound G z B) (h : E) (n : ℕ)
    (hh : ‖dyadic (n+1) • h‖ ≤ 1) :
    dist (quotient G z h (dyadic n)) (quotient G z h (dyadic (n+1))) ≤
      (B * ‖h‖ ^ 2 / 4) * dyadic n := by
  have hr := dyadic_pos n
  have he : dyadic (n+1) = dyadic n / 2 := by unfold dyadic; rw [pow_succ]; ring
  have hd := hs _ _ hh hh
  rw [add_assoc, ← add_smul, show dyadic (n+1) + dyadic (n+1) = dyadic n by rw [he]; ring,
    norm_smul, Real.norm_of_nonneg (dyadic_pos _).le] at hd
  rw [Real.dist_eq, quotient, quotient]
  have hi : (dyadic (n+1))⁻¹ = 2 * (dyadic n)⁻¹ := by rw [he, inv_div, div_eq_mul_inv]
  rw [hi, show (dyadic n)⁻¹ * (G (z + dyadic n • h) - G z) -
      2 * (dyadic n)⁻¹ * (G (z + dyadic (n+1) • h) - G z) =
      (dyadic n)⁻¹ * ((G (z + dyadic n • h) - G (z + dyadic (n+1) • h)) -
        (G (z + dyadic (n+1) • h) - G z)) by ring,
    abs_mul, abs_of_pos (inv_pos.mpr hr)]
  refine (mul_le_mul_of_nonneg_left hd (inv_pos.mpr hr).le).trans_eq ?_
  rw [he]
  field_simp
  ring

/-- The limiting slope on a fixed line, shown to exist in `slope_converges`. -/
private def slopeLimit (G : E → ℝ) (z h : E) : ℝ :=
  limUnder atTop fun n => quotient G z h (dyadic n)

private theorem slope_converges (hs : SecondBound G z B) (h : E) :
    Tendsto (fun n => quotient G z h (dyadic n)) atTop (𝓝 (slopeLimit G z h)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_small h)
  have hc : CauchySeq (fun n => quotient G z h (dyadic (n + N))) := by
    apply cauchySeq_of_le_geometric (1/2) (B * ‖h‖ ^ 2 / 4 * dyadic N) (by norm_num)
    intro n
    rw [Nat.add_right_comm n 1 N]
    refine (slope_step hs h (n + N) (hN _ (by omega))).trans_eq ?_
    unfold dyadic
    rw [pow_add, mul_assoc, mul_comm ((1 / 2 : ℝ) ^ N)]
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨a, (tendsto_add_atTop_iff_nat N).mp ha⟩

private theorem slope_remainder (hs : SecondBound G z B) (h : E) (hh : ‖h‖ ≤ 1) :
    |G (z+h) - G z - slopeLimit G z h| ≤ B * ‖h‖ ^ 2 / 2 := by
  have hstep (n : ℕ) : ‖dyadic (n+1) • h‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (dyadic_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans hh
  have hdist := dist_le_of_le_geometric_of_tendsto₀ (1/2) (B * ‖h‖ ^ 2 / 4)
    (by norm_num) (fun n => slope_step hs h n (hstep n)) (slope_converges hs h)
  rw [Real.dist_eq, quotient, show dyadic 0 = 1 by simp [dyadic], inv_one, one_smul, one_mul] at hdist
  exact hdist.trans_eq (by ring)

private theorem slope_add (hs : SecondBound G z B) (h k : E) :
    slopeLimit G z (h + k) = slopeLimit G z h + slopeLimit G z k := by
  have hlim := ((slope_converges hs (h+k)).sub
    ((slope_converges hs h).add (slope_converges hs k))).abs
  have hzero : Tendsto (fun n => B * ‖h‖ * ‖k‖ * dyadic n) atTop (𝓝 0) := by
    simpa using dyadic_tendsto.const_mul (B * ‖h‖ * ‖k‖)
  refine sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto hlim hzero ?_))
  filter_upwards [eventually_small h, eventually_small k] with n hh hk
  have hd := hs _ _ hh hk
  have hr := dyadic_pos n
  rw [add_assoc, ← smul_add, norm_smul, norm_smul, Real.norm_of_nonneg hr.le] at hd
  unfold quotient
  rw [show (dyadic n)⁻¹ * (G (z + dyadic n • (h+k)) - G z) -
      ((dyadic n)⁻¹ * (G (z + dyadic n • h) - G z) +
        (dyadic n)⁻¹ * (G (z + dyadic n • k) - G z)) =
      (dyadic n)⁻¹ * ((G (z + dyadic n • (h+k)) - G (z + dyadic n • h)) -
        (G (z + dyadic n • k) - G z)) by ring,
    abs_mul, abs_of_pos (inv_pos.mpr hr)]
  refine (mul_le_mul_of_nonneg_left hd (inv_pos.mpr hr).le).trans_eq ?_
  field_simp

private theorem slope_norm
    (h₁ : ∀ h : E, ‖h‖ ≤ 1 → |G (z+h) - G z| ≤ A * ‖h‖) (hs : SecondBound G z B) (h : E) :
    ‖slopeLimit G z h‖ ≤ A * ‖h‖ := by
  rw [Real.norm_eq_abs]
  refine le_of_tendsto (slope_converges hs h).abs ?_
  filter_upwards [eventually_small h] with n hn
  have hr := dyadic_pos n
  rw [quotient, abs_mul, abs_of_pos (inv_pos.mpr hr)]
  refine (mul_le_mul_of_nonneg_left (h₁ _ hn) (inv_pos.mpr hr).le).trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg hr.le]
  field_simp

/-- A quadratic estimate on mixed second increments and a first-order
bound at a single point produce a continuous linear approximation
with a quadratic remainder at that same point. -/
theorem linear_remainder
    (h₁ : ∀ h : E, ‖h‖ ≤ 1 → |G (z+h) - G z| ≤ A * ‖h‖) (hs : SecondBound G z B) :
    ∃ L : E →L[ℝ] ℝ, ∀ h : E, ‖h‖ ≤ 1 →
      |G (z+h) - G z - L h| ≤ B * ‖h‖ ^ 2 / 2 := by
  have hz := slope_add hs 0 0
  rw [add_zero] at hz
  let L : E →+ ℝ := {
    toFun := slopeLimit G z
    map_zero' := by linarith only [hz]
    map_add' := slope_add hs }
  have hc : Continuous L := AddMonoidHomClass.continuous_of_bound L A (slope_norm h₁ hs)
  exact ⟨L.toRealLinearMap hc, slope_remainder hs⟩

end BoltzmannSoft.Regular
