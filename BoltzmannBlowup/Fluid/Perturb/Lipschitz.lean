module

public import BoltzmannBlowup.Fluid.Perturb.Displaced

/-!
# Spatial Lipschitz bounds for collision terms

We collect the two estimates needed for the remainder in
`eq:remainder`. The density of the solution has an integrable
Lipschitz constant. The gain has a Lipschitz bound with a pure
polynomial velocity factor.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid.Perturb

open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

open Mild

variable {ε T U B c δ A C t b : ℝ} {H F : Gas} {G : ℝ → Gas} {d : Bool}

/-- A bound for the difference of any two spatial slices, on a closed interval. -/
structure SpatialBound (ε T U B A : ℝ) (F : Gas) : Prop where
  /-- Positive size bound for the solution. -/
  pos : 0 < B
  /-- A single Lipschitz constant for the slab. -/
  ge : B ≤ A
  /-- Spatial increment estimate. -/
  inc : ∀ t ∈ Icc 0 U, ∀ x y, Increment ε T t B (A * ‖y-x‖) x y (F t x) (F t y)

/-- The perturbed solution satisfies the spatial increment estimate. -/
theorem solution_bound (hG : Regular.RegularFamily ε U G) (ha : b ∈ Regular.parameters ε)
    (hT : 0 ≤ T) (hU : T ≤ U) (hδ : 0 ≤ δ) (hB : 0 < B)
    (hH : Pulse.Bounds ε T δ d H) (hF : Perturbation ε T U B c δ d (G b) H F)
    (hk : Kernel ε T U C) : ∃ A, SpatialBound ε T U B A F := by
  obtain ⟨D,hD,hd⟩ := initial_increment hG ha (hT.trans hU) hδ hB hH hF
  obtain ⟨A,hA,h⟩ := solution_increments hF hk hT hB.le hD hd
  exact ⟨A,hB,hA,h⟩

/-- The regular gas satisfies the same estimates, with a pure velocity factor for
both its values and its increments. -/
theorem background_bound (hG : Regular.RegularFamily ε U G) (ha : b ∈ Regular.parameters ε)
    (T : ℝ) :
    ∃ D > (0:ℝ), SpatialBound ε T U D D (G b) ∧ Weighted ε T U D (G b) ∧
      ∀ t ∈ Icc 0 U, ∀ x y v, |G b t x v| ≤ D * tail v ∧
        |G b t x v - G b t y v| ≤ D * ‖y-x‖ * tail v := by
  obtain ⟨D,hD,hd⟩ := regular_bounds hG
  have hw : Weighted ε T U D (G b) := by
    refine ⟨(hG.smooth b ha).continuousOn, fun t ht x v => ?_⟩
    exact (hd _ ha _ ht x v).1.trans (mul_le_mul_of_nonneg_left (power_le_envelope _ _ _ _ _) hD.le)
  have hs (t) (ht : t ∈ Icc 0 U) (x) : Slice ε T t D x (G b t x) :=
    ⟨hw.joint.measurable ht x,fun v => (hG.positive _ ha _ ht _ v).le,
      fun v => (le_abs_self _).trans (hw.bound _ ht x v)⟩
  have hpow (v) : bracket v ^ (-(9:ℝ)/2) ≤ tail v := by
    rw [tail, neg_div, neg_div]
    exact decay_mono (by norm_num) _
  have hdiff (t) (ht : t ∈ Icc 0 U) (x y v) :
      |G b t x v - G b t y v| ≤ D * ‖y-x‖ * tail v := by
    have hdif := spatial_differentiable ((hG.phase _ ha _ ht).differentiable (by simp)) v
    have hh := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hdif z) (fun z _ => (hd _ ha _ ht z v).2) (mem_univ x) (mem_univ y)
    rw [Real.norm_eq_abs, abs_sub_comm] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hpow v) hD.le) (norm_nonneg _)).trans_eq (by ring))
  refine ⟨D,hD,⟨hD,le_rfl,fun t ht x y =>
    ⟨hD.le,le_rfl,hs _ ht x, hs _ ht y, fun v => ?_⟩⟩,hw,fun t ht x y v => ⟨?_,hdiff t ht x y v⟩⟩
  · exact (hdiff t ht x y v).trans (mul_le_mul_of_nonneg_left
      ((tail_le _ _ _ x v).trans (le_add_of_nonneg_right (weight_pos _ _ _ y v).le)) (by positivity))
  · exact (hd _ ha _ ht x v).1.trans (mul_le_mul_of_nonneg_left (hpow _) hD.le)

/-- Spatial derivative estimate at the natural width of a packet. -/
theorem SpatialBound.derivative (h : SpatialBound ε T U B A F) (ht : t ∈ Icc 0 U)
    (x v : Vel) :
    ‖fderiv ℝ (fun z => F t z v) x‖ ≤ 257*A * weight ε T t x v := by
  have ha := h.pos.trans_le h.ge
  have hx := weight_pos ε T t x v
  refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
  have hc : Continuous (fun y : Vel => bracket v ^ transportB * ‖y-x‖) := by fun_prop
  filter_upwards [(hc.tendsto x).eventually (gt_mem_nhds (by simp : bracket v ^ transportB *
    ‖x-x‖ < 1))] with y hy
  rw [Real.norm_eq_abs,abs_sub_comm]
  refine ((h.inc t ht x y).diff v).trans ?_
  have h' := weight_shift (ε := ε) (T := T) (t := t) hy.le
  linarith only [mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ A*‖y-x‖)]

/-- Bounds before integration of the gain and loss in time. -/
structure Terms (T U K : ℝ) (F : Gas) : Prop where
  /-- Positive constant. -/
  pos : 0 < K
  /-- The mass estimate itself. -/
  value : ∀ t ∈ regularTimes T U, ∀ x, |rho F t x| ≤ K * timeWeight T t
  /-- The first spatial difference of the mass. -/
  density : ∀ t ∈ regularTimes T U, ∀ x y,
    |rho F t x - rho F t y| ≤ K * timeWeight T t * ‖y-x‖
  /-- The gain saves the polynomial tail B′. -/
  gain : ∀ t ∈ regularTimes T U, ∀ x y v,
    |Qplus (F t x) (F t x) v - Qplus (F t y) (F t y) v| ≤ K * timeWeight T t * ‖y-x‖ * tail v

/-- The collision estimates for any solution with a weighted spatial increment. -/
theorem SpatialBound.terms (h : SpatialBound ε T U B A F) (hk : Kernel ε T U C) :
    ∃ K, Terms T U K F := by
  have hb := h.pos
  have ha := hb.trans_le h.ge
  have hc := hk.pos
  let K := B*C + 2*A*C + 514*A*B*C
  refine ⟨K, by unfold K; positivity, fun t ht x => ?_, fun t ht x y => ?_, fun t ht x y v => ?_⟩
  · have hx := (h.inc t ht.1 x x).left
    refine (hx.mass_bound hb.le ((hk.number _ ht x).mono fun v => ?_)).2.trans ?_
    · rw [abs_of_pos (Gain.envelope_pos _ _ _ _ _)]
      exact envelope_le_weight _ _ _ _ _
    rw [← mul_assoc]
    have hl : B*C ≤ K := le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (by positivity)) (by positivity)
    exact mul_le_mul_of_nonneg_right hl (timeWeight_nonneg _ _)
  · refine (hk.mass ht (h.inc t ht.1 x y)).trans ?_
    have hl : 2*A*C ≤ K := le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity))
      (by positivity)
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hl (timeWeight_nonneg T t)) (norm_nonneg (y-x)))
  · refine (hk.plus ht (h.inc t ht.1 x y) v).trans ?_
    have hl : 514*A*B*C ≤ K := le_add_of_nonneg_left (by positivity)
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hl (timeWeight_nonneg T t)) (norm_nonneg (y-x))) (tail_pos v).le)

end BoltzmannBlowup.Fluid.Perturb
