module

public import BoltzmannBlowup.Fluid.Pulse.PhysicalJets

/-!
# Transported weights on the support

A single scalar estimate gives the rate in the narrow weight for
every physical amplitude in `eq:data`. The same support constraints
hold for derivatives, including derivatives of all orders of the
simultaneous transformations in `sec:perturbation`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {ε T t d : ℝ} {n : ℕ} {S : Packets} {x v : Vel}

/-- The spatial derivative of a smooth phase density is smooth in both variables. -/
theorem dx_smooth {H : Gas} (ht : ContDiff ℝ ∞ (Function.uncurry (H t))) (i : Fin 3) :
    ContDiff ℝ ∞ (Function.uncurry (dx H i t)) := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun (p : Phase) (y : Vel) => H t y p.2)) :=
    ht.comp (show ContDiff ℝ ∞ (fun q : Phase × Vel => (q.2,q.1.2)) by fun_prop)
  exact (h.fderiv (n := ∞) contDiff_fst (by simp)).clm_apply contDiff_const

/-- A nonzero spatial derivative is supported in the active band. -/
theorem active_of_dx {i : Fin 3} (h : dx (cell ε T S d n) i t x v ≠ 0) :
    Active ε T n t x v := by
  by_contra ha
  have ht : Tendsto (fun y => (y,v)) (𝓝 x) (𝓝 (x,v)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have he := (cell_eventually_zero (S := S) (d := d) ha).comp_tendsto ht
  change (fun y => cell ε T S d n t y v) =ᶠ[𝓝 x] 0 at he
  exact h (by rw [dx, he.fderiv_eq, fderiv_zero]; rfl)

/-- Phase derivatives of the data are supported in the same band. -/
theorem active_of_initial {j : ℕ}
    (h : iteratedFDeriv ℝ j (Function.uncurry (cell ε T S d n 0)) (x,v) ≠ 0) :
    Active ε T n 0 x v := by
  by_contra ha
  exact h (jet_zero (cell_eventually_zero ha) _)

/-- The joint transformation family is smooth at finite parameter values. -/
theorem transform_smooth {H : Gas} (ht : ContDiff ℝ ∞ (Function.uncurry (H 0)))
    (ε T : ℝ) (x v : Vel) : ContDiff ℝ ∞ (transform ε T H x v) :=
  ht.comp (show ContDiff ℝ ∞ (fun q : Param =>
    (x + q.1 x - (T/ε) • q.2, v + q.1 v + q.2)) by fun_prop)

/-- Simultaneous derivatives of the data at zero have the same support. -/
theorem active_of_joint {j : ℕ}
    (h : iteratedFDeriv ℝ j (transform ε T (cell ε T S d n) x v) 0 ≠ 0) :
    Active ε T n 0 x v := by
  by_contra ha
  let f (q : Param) := (x + q.1 x - (T/ε) • q.2, v + q.1 v + q.2)
  have hf : Continuous f := by unfold f; fun_prop
  have ht : Tendsto f (𝓝 0) (𝓝 (x,v)) := by simpa [f] using hf.tendsto 0
  have he := (cell_eventually_zero (S := S) (d := d) ha).comp_tendsto ht
  change transform ε T (cell ε T S d n) x v =ᶠ[𝓝 0] 0 at he
  exact h (jet_zero he _)

/-- Positivity of the narrow weight, for any real velocity exponent. -/
theorem narrow_pos (ε T j t : ℝ) (x v : Vel) : 0 < narrow ε T j t x v :=
  mul_pos (Real.rpow_pos_of_pos (bracket_pos _) _) (Real.rpow_pos_of_pos (bracket_pos _) _)

/-- The spatial bracket in the narrow weight remains uniformly bounded
over the active shell. -/
theorem Active.narrow_length (h : Active ε T n t x v) (hε : 0 < ε) :
    bracket ((bracket v ^ transportB) • Y ε T t x v) ≤
      1 + (1+4*ε)^transportB * 8 := by
  have hb := Real.rpow_le_rpow (bracket_pos v).le (h.bracket_upper hε)
    (by norm_num [transportB] : 0 ≤ transportB)
  rw [Real.mul_rpow (by positivity) (sc_nonneg _ _), sc_rpow] at hb
  refine (bracket_le _).trans (add_le_add_right ?_ _)
  rw [norm_smul_of_nonneg (Real.rpow_nonneg (bracket_pos _).le _)]
  refine (mul_le_mul hb h.length (norm_nonneg _)
    ((Real.rpow_nonneg (bracket_pos _).le _).trans hb)).trans ?_
  rw [mul_mul_mul_comm, sc_mul]
  exact mul_le_of_le_one_right (by positivity) (sc_le_one _ (by norm_num [κ, β, transportB]))

/-- Loss in the comparison between a geometric factor and a narrow weight. -/
def narrowCost (ε j : ℝ) :=
  (1+4*ε)^j * (1+(1+4*ε)^transportB * 8)^(8:ℝ)

/-- The comparison factor is positive. -/
theorem narrowCost_pos (hε : 0 < ε) (j : ℝ) : 0 < narrowCost ε j := by
  unfold narrowCost
  positivity

/-- The basic comparison, including the precise power of the velocity scale. -/
theorem Active.narrow_bound (h : Active ε T n t x v) (hε : 0 < ε) {j : ℝ} (hj : 0 ≤ j) :
    sc n (-(1+κ)*j) ≤ narrowCost ε j * narrow ε T j t x v := by
  have hk := Real.rpow_le_rpow (bracket_pos v).le (h.bracket_upper hε) hj
  rw [Real.mul_rpow (by positivity) (sc_nonneg _ _), sc_rpow] at hk
  have hb := Real.rpow_le_rpow (bracket_pos _).le (h.narrow_length hε)
    (by norm_num : (0:ℝ) ≤ 8)
  rw [narrow, narrowCost, Real.rpow_neg (bracket_pos _).le, Real.rpow_neg (bracket_pos _).le,
    ← mul_inv, ← div_eq_mul_inv, le_div_iff₀
      (mul_pos (Real.rpow_pos_of_pos (bracket_pos _) _) (Real.rpow_pos_of_pos (bracket_pos _) _))]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hk hb
    (Real.rpow_nonneg (bracket_pos _).le _) (mul_nonneg (by positivity) (sc_nonneg _ _)))
    (sc_nonneg _ _)).trans_eq ?_
  rw [← mul_assoc, mul_left_comm (sc n _), sc_mul, neg_mul, neg_add_cancel, sc_zero, mul_one]

/-- Transfer of a general shell bound to the narrow envelope at geometric rate. -/
theorem Active.narrow_rate (h : Active ε T n t x v) (hε : 0 < ε)
    {j a b C : ℝ} (hj : 0 ≤ j) (hc : 0 ≤ C) (ha : a + (1+κ)*j ≤ b) :
    C * sc n a ≤ C * narrowCost ε j * sc n b * narrow ε T j t x v := by
  have hs : sc n a ≤ sc n b * sc n (-(1+κ)*j) := by
    rw [sc_mul]
    exact sc_le n (by linarith)
  calc
    _ ≤ C * (sc n b * (narrowCost ε j * narrow ε T j t x v)) :=
      mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left
        (h.narrow_bound hε hj) (sc_nonneg _ _))) hc
    _ = _ := by ring

end BoltzmannBlowup.Fluid.Pulse
