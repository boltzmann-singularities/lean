module

public import BoltzmannBlowup.Regularity.PhaseDyadic
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# The phase derivative from second differences

The phase translations in `sec:regular` lead to bounds on first and
second differences. From these bounds `derivative_of_increments` gives
the Fréchet derivative and a quantitative error for each line quotient.
Locally uniform convergence of the quotients in `continuous_line_deriv`
then gives joint continuity in time and phase space before the time
derivatives have been constructed.
-/

@[expose] public section
noncomputable section

open Filter Topology Set Asymptotics

namespace BoltzmannBlowup.Regular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : E → ℝ} {z : E} {A B : ℝ}

/-- The quadratic remainder gives differentiability and a uniform bound
for directional difference quotients at the base point. -/
theorem derivative_of_increments
    (h₁ : ∀ h : E, ‖h‖ ≤ 1 → |G (z+h) - G z| ≤ A * ‖h‖) (hs : SecondBound G z B) :
    DifferentiableAt ℝ G z ∧ ∀ (h : E) (r : ℝ), r ≠ 0 → ‖r • h‖ ≤ 1 →
      dist (lineDeriv ℝ G z h) (quotient G z h r) ≤ B * |r| * ‖h‖ ^ 2 / 2 := by
  obtain ⟨L,hL⟩ := linear_remainder h₁ hs
  have hd : HasFDerivAt G L z := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine IsBigO.trans_isLittleO ?_ (isLittleO_norm_pow_id (by norm_num : 1 < 2))
    refine IsBigO.of_bound (B/2) ?_
    filter_upwards [tendsto_norm_zero.eventually_lt_const (zero_lt_one : (0 : ℝ) < 1)] with h hh
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    exact (hL h hh.le).trans_eq (by ring)
  refine ⟨hd.differentiableAt, fun h r hr hh => ?_⟩
  rw [dist_comm, Real.dist_eq, quotient, (hd.hasLineDerivAt h).lineDeriv]
  have he : r⁻¹ * (G (z + r • h) - G z) - L h =
      r⁻¹ * (G (z + r • h) - G z - L (r • h)) := by
    rw [map_smul, smul_eq_mul, mul_sub _ _ (r * L h), inv_mul_cancel_left₀ hr]
  rw [he, abs_mul, abs_inv]
  refine (mul_le_mul_of_nonneg_left (hL _ hh) (inv_nonneg.mpr (abs_nonneg _))).trans_eq ?_
  rw [norm_smul, Real.norm_eq_abs]
  have hn := (abs_pos.mpr hr).ne'
  field_simp

/-- Steps on a fixed line have length at most one near the origin. -/
theorem eventually_short_step (h : E) :
    ∀ᶠ r : ℝ in 𝓝[≠] 0, ‖r • h‖ ≤ 1 := by
  have hl : Tendsto (fun r : ℝ => ‖r • h‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun r : ℝ => r) (𝓝[≠] 0) (𝓝 0)).smul_const h).norm
  exact (hl.eventually_lt_const zero_lt_one).mono fun _ hh => hh.le

/-- If the first and second increment estimates hold at every phase
point and the second bound depends continuously on the base point,
the phase derivative in a fixed direction depends jointly continuously
on the parameter and phase point. -/
theorem continuous_line_deriv {X : Type*} [TopologicalSpace X]
    {S : Set X} {F : X → E → ℝ} {b : X × E → ℝ}
    (hc : ContinuousOn (fun p : X × E => F p.1 p.2) (S ×ˢ univ))
    (hb : Continuous b)
    (hs : ∀ t ∈ S, ∀ x, SecondBound (F t) x (b (t,x)))
    (h₁ : ∀ t ∈ S, ∀ x, ∃ A : ℝ, ∀ u : E, ‖u‖ ≤ 1 →
      |F t (x+u) - F t x| ≤ A * ‖u‖) (h : E) :
    ContinuousOn (fun p : X × E => lineDeriv ℝ (F p.1) p.2 h) (S ×ˢ univ) := by
  let Q := fun (r : ℝ) (p : X × E) => quotient (F p.1) p.2 h r
  have hp (r : ℝ) : ContinuousOn (Q r) (S ×ˢ (univ : Set E)) := by
    have hs' : ContinuousOn (fun p : X × E => F p.1 (p.2 + r • h)) (S ×ˢ univ) :=
      hc.comp (f := fun p : X × E => (p.1, p.2 + r • h))
        (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
        (fun _ hx => ⟨hx.1, mem_univ _⟩)
    exact continuousOn_const.mul (hs'.sub hc)
  refine TendstoLocallyUniformlyOn.continuousOn (F := Q) (p := 𝓝[≠] (0 : ℝ))
    ?_ (Frequently.of_forall hp)
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε p _
  let U := (S ×ˢ (univ : Set E)) ∩ {q | b q < b p + 1}
  have hU : U ∈ 𝓝[S ×ˢ univ] p :=
    inter_mem self_mem_nhdsWithin
      ((hb.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const
        (show b p < b p + 1 by linarith))
  refine ⟨U,hU,?_⟩
  have hzero : Tendsto (fun r : ℝ => (b p + 1) * |r| * ‖h‖ ^ 2 / 2)
      (𝓝[≠] 0) (𝓝 0) := by
    have hl : Tendsto (fun r : ℝ => r) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (((hl.abs.const_mul (b p + 1)).mul_const (‖h‖ ^ 2)).div_const 2)
  filter_upwards [hzero.eventually_lt_const hε, eventually_short_step h,
    eventually_mem_nhdsWithin] with r hr hh hn
  intro q hq
  obtain ⟨_,ha⟩ := h₁ q.1 hq.1.1 q.2
  have hq' : b q < b p + 1 := hq.2
  refine ((derivative_of_increments ha (hs q.1 hq.1.1 q.2)).2 h r hn hh).trans_lt ?_
  refine lt_of_le_of_lt ?_ hr
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hq'.le (abs_nonneg _)) (sq_nonneg _)) (by norm_num)

end BoltzmannBlowup.Regular
