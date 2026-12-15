module

public import BoltzmannBlowup.Fluid.Pulse.Support

/-!
# Pullback of the two families of variations

The translations underlying `eq:data` cost one factor of the inverse
length per derivative. In the simultaneous transformation from
`sec:perturbation` the velocity translation cancels exactly in Y and
does not cost a power of velocity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

/-- Linear variation in packet coordinates for an ordinary variation of
the physical initial phase point. -/
def initialPull (ε T : ℝ) (n : ℕ) : Phase →L[ℝ] Phase where
  toFun q := (sc n 1 • (q.1 + (T/ε) • q.2), ε⁻¹ • q.2)
  map_add' := by
    intro p q
    simp only [Prod.fst_add, Prod.snd_add, smul_add, Prod.mk_add_mk]
    congr 1
    abel
  map_smul' := by
    intro a p
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Prod.smul_mk]
    congr 1 <;> module
  cont := by fun_prop

/-- Pullback of translations in position alone. -/
def spatialPull (n : ℕ) : Vel →L[ℝ] Phase :=
  sc n 1 • ContinuousLinearMap.inl ℝ Vel Vel

/-- Pullback of a simultaneous change of coordinates and velocity translation. -/
def jointPull (ε : ℝ) : Param →L[ℝ] Param :=
  (ContinuousLinearMap.fst ℝ (Vel →L[ℝ] Vel) Vel).prod
    (ε⁻¹ • ContinuousLinearMap.snd ℝ (Vel →L[ℝ] Vel) Vel)

/-- The norm bound needed in all three pullbacks. -/
def pullSize (ε T : ℝ) := 1 + |T/ε| + |ε⁻¹|

/-- This bound is strictly positive. -/
theorem pullSize_pos (ε T : ℝ) : 0 < pullSize ε T := by unfold pullSize; positivity

/-- Initial variations cost at most one factor of inverse length. -/
theorem initialPull_bound (ε T : ℝ) (n : ℕ) :
    ‖initialPull ε T n‖ ≤ pullSize ε T * sc n 1 := by
  have hh := pullSize_pos ε T
  have hs := one_le_sc n zero_le_one
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hh.le (sc_nonneg _ _)) fun q => ?_
  change max ‖sc n 1 • (q.1 + (T/ε) • q.2)‖ ‖ε⁻¹ • q.2‖ ≤ _
  rw [norm_smul_of_nonneg (sc_nonneg _ _), norm_smul, Real.norm_eq_abs]
  refine max_le ?_ ?_
  · rw [mul_comm (pullSize _ _), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sc_nonneg _ _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have hm := mul_le_mul_of_nonneg_left (norm_snd_le q) (abs_nonneg (T/ε))
    unfold pullSize
    linarith only [hm, norm_fst_le q, mul_nonneg (abs_nonneg ε⁻¹) (norm_nonneg q)]
  · refine mul_le_mul ?_ (norm_snd_le q) (norm_nonneg _) (mul_nonneg hh.le (sc_nonneg _ _))
    exact le_trans (le_add_of_nonneg_left (by positivity : 0 ≤ 1+|T/ε|))
      (le_mul_of_one_le_right hh.le hs)

/-- The spatial pullback has norm at most the inverse length. -/
theorem spatialPull_bound (n : ℕ) : ‖spatialPull n‖ ≤ 1 * sc n 1 := by
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (sc_nonneg _ _) fun q => ?_
  change ‖sc n 1 • (q, (0:Vel))‖ ≤ _
  rw [norm_smul_of_nonneg (sc_nonneg _ _), Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]

/-- Commuting variations have a pullback norm independent of the shell. -/
theorem jointPull_bound (ε T : ℝ) (n : ℕ) : ‖jointPull ε‖ ≤ pullSize ε T * sc n 0 := by
  rw [sc_zero, mul_one]
  have hh := pullSize_pos ε T
  refine ContinuousLinearMap.opNorm_le_bound _ hh.le fun q => ?_
  change max ‖q.1‖ ‖ε⁻¹ • q.2‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  refine max_le ((norm_fst_le q).trans (le_mul_of_one_le_left (norm_nonneg _) ?_))
    (mul_le_mul ?_ (norm_snd_le q) (norm_nonneg _) hh.le)
  · unfold pullSize
    linarith [abs_nonneg (T/ε), abs_nonneg ε⁻¹]
  · exact le_add_of_nonneg_left (by positivity)

/-- In packet variables the full pullback is an ordinary translation. -/
theorem chart_initial (ε T : ℝ) (n : ℕ) (p q : Phase) :
    chart ε T n 0 (p+q).1 (p+q).2 =
      shift n (chart ε T n 0 p.1 p.2) (translations (initialPull ε T n q)) := by
  have hp : initialPull ε T n q = (sc n 1 • (q.1 + (T/ε) • q.2), ε⁻¹ • q.2) := rfl
  rw [shift_translations, smallSecond_apply, hp]
  simp only [chart, Y, freeX, sub_zero, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, div_eq_mul_inv]
  congr 1 <;> module

/-- Spatial translation at an arbitrary time. -/
theorem chart_spatial (ε T : ℝ) (n : ℕ) (t : ℝ) (x v q : Vel) :
    chart ε T n t (x+q) v =
      shift n (chart ε T n t x v) (translations (spatialPull n q)) := by
  have hp : spatialPull n q = (sc n 1 • q, 0) := by
    change sc n 1 • (q, (0:Vel)) = _
    rw [Prod.smul_mk, smul_zero]
  rw [shift_translations, smallSecond_apply, hp]
  simp only [chart, Y, freeX, Prod.mk_add_mk, smul_zero, add_zero]
  congr 1
  module

/-- Exact cancellation of the shift in the transported spatial variable. -/
theorem chart_joint (ε T : ℝ) (n : ℕ) (x v : Vel) (q : Param) :
    chart ε T n 0 (x + q.1 x - (T/ε) • q.2) (v + q.1 v + q.2) =
      shift n (chart ε T n 0 x v) (joint (jointPull ε q)) := by
  have hp : jointPull ε q = (q.1, ε⁻¹ • q.2) := rfl
  rw [shift_joint, hp]
  simp only [chart, Y, freeX, sub_zero, map_add, map_smul, div_eq_mul_inv]
  congr 1 <;> module

end BoltzmannBlowup.Fluid.Pulse
