module

public import BoltzmannBlowup.Fluid.Lift.Average
public import BoltzmannBlowup.Fluid.Pulse.Tail
public import BoltzmannBlowup.Fluid.Space.Sobolev

/-!
# The six phase derivatives of a single packet

In §3, `eq:data` (3.6), the gradient of `eq:pulse` (3.4) acts on both position
and velocity. We take its Euclidean length. This is bounded by the
operator norm of the Fréchet derivative for the product norm on phase
space. The free shear has uniformly bounded norm up to the focusing
time, so the initial estimates transfer to the moving packets.
The main estimates are `cell_jet`, `derivative_rate` and
`derivative_moment_rate`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.PhasePulse

open Pulse

/-- Euclidean length of the six coordinate derivatives in `eq:data`. -/
def gradient (H : Gas) (t : ℝ) (x v : Vel) : ℝ :=
  let L := fderiv ℝ (Function.uncurry (H t)) (x,v)
  Real.sqrt ((∑ i, L (axis i, 0) ^ 2) + ∑ i, L (0, axis i) ^ 2)

/-- Operator norm for a simultaneous position and velocity variation. -/
def derivative (H : Gas) (t : ℝ) (x v : Vel) : ℝ :=
  ‖fderiv ℝ (Function.uncurry (H t)) (x,v)‖

variable {H : Gas} {ε T t d : ℝ} {n : ℕ} {S : Packets} {x v : Vel}

/-- The phase gradient is continuous on every smooth time slice. -/
theorem gradient_continuous (h : ContDiff ℝ ∞ (Function.uncurry (H t))) :
    Continuous (Function.uncurry (gradient H t)) := by
  have hf := h.continuous_fderiv (by simp)
  unfold Function.uncurry gradient
  exact ((continuous_finsetSum _ fun _ _ => (hf.clm_apply continuous_const).pow 2).add
    (continuous_finsetSum _ fun _ _ => (hf.clm_apply continuous_const).pow 2)).sqrt

/-- The derivative norm is continuous on every smooth time slice. -/
theorem derivative_continuous (h : ContDiff ℝ ∞ (Function.uncurry (H t))) :
    Continuous (Function.uncurry (derivative H t)) :=
  (h.continuous_fderiv (by simp)).norm

private theorem coords (A : Vel →L[ℝ] ℝ) :
    ∃ y : Vel, (∑ i, A (axis i) ^ 2) = ‖y‖ ^ 2 ∧ A y = ‖y‖ ^ 2 := by
  let y : Vel := WithLp.toLp 2 fun i => A (axis i)
  have he : (∑ i, A (axis i) ^ 2) = ‖y‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rfl
  refine ⟨y, he, ?_⟩
  have hy := congrArg A (sum_axis y)
  rw [map_sum] at hy
  simp only [map_smul, smul_eq_mul] at hy
  rw [← hy, ← he]
  simp only [sq]
  rfl

/-- The Euclidean length is controlled with constant one, since the
Euclidean unit ball lies in the unit ball for the product norm. -/
theorem gradient_le_derivative (H : Gas) (t : ℝ) (x v : Vel) :
    gradient H t x v ≤ derivative H t x v := by
  let L := fderiv ℝ (Function.uncurry (H t)) (x,v)
  obtain ⟨y,hy,hy'⟩ := coords (L.comp (ContinuousLinearMap.inl ℝ Vel Vel))
  obtain ⟨w,hw,hw'⟩ := coords (L.comp (ContinuousLinearMap.inr ℝ Vel Vel))
  change (∑ i, L (axis i,0) ^ 2) = ‖y‖ ^ 2 at hy
  change (∑ i, L (0,axis i) ^ 2) = ‖w‖ ^ 2 at hw
  change L (y,0) = ‖y‖ ^ 2 at hy'
  change L (0,w) = ‖w‖ ^ 2 at hw'
  change Real.sqrt ((∑ i, L (axis i,0) ^ 2) + ∑ i, L (0,axis i) ^ 2) ≤ ‖L‖
  rw [hy, hw]
  have hm : ‖(y,w)‖ ≤ Real.sqrt (‖y‖ ^ 2 + ‖w‖ ^ 2) :=
    max_le (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))
      (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))
  have hL : L (y,w) = ‖y‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [show (y,w) = (y,0) + (0,w) by simp, map_add, hy', hw']
  have hb := (L.le_opNorm (y,w)).trans (mul_le_mul_of_nonneg_left hm (norm_nonneg L))
  rw [hL, Real.norm_of_nonneg (by positivity)] at hb
  by_contra! h
  have hp := mul_lt_mul_of_pos_right h (lt_of_le_of_lt (norm_nonneg _) h)
  rw [← sq, Real.sq_sqrt (by positivity)] at hp
  exact hp.not_ge hb

/-- A full phase derivative is supported in the same closed band as
the cell at time t, including at t = T. -/
theorem active_of_derivative (h : derivative (cell ε T S d n) t x v ≠ 0) :
    Active ε T n t x v := by
  by_contra ha
  have he := cell_eventually_zero (S := S) (d := d) ha
  exact h (by rw [derivative, he.fderiv_eq, fderiv_zero, Pi.zero_apply, norm_zero])

/-- Uniform bound at every order on a physical phase derivative of a
single transported cell on the closed interval. -/
theorem cell_jet (S : Packets) (hε : 0 < ε) (hT : 0 ≤ T)
    (hd : d ≤ 1/128) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, Ready S n → ∀ t ∈ Icc 0 T, ∀ p : Phase,
      ‖iteratedFDeriv ℝ m (Function.uncurry (cell ε T S d n t)) p‖ ≤
        C * sc n (power d m) := by
  obtain ⟨C,hC,h⟩ := S.initial_bound hε T hd m
  refine ⟨C * (1 + T/ε)^m, by positivity, fun n hn t ht p => ?_⟩
  have he : Function.uncurry (cell ε T S d n t) =
      fun z : Phase => Function.uncurry (cell ε T S d n 0) (Lift.shear 1 (t/ε) z) := by
    funext z
    unfold Function.uncurry
    rw [cell_free]
    simp only [Lift.shear_apply, inv_one, one_smul, freeX,
      neg_div, neg_smul, sub_eq_add_neg]
  have hL : ‖Lift.shear 1 (t/ε)‖ ≤ 1 + T/ε := by
    refine (Lift.norm_shear le_rfl _).trans (add_le_add_right ?_ _)
    rw [Real.norm_of_nonneg (div_nonneg ht.1 hε.le)]
    exact div_le_div_of_nonneg_right ht.2 hε.le
  rw [he]
  refine (jet_linear (hn.cell_smooth ε T d 0) _ p m).trans ?_
  rw [mul_right_comm C]
  exact mul_le_mul (h n hn _) (pow_le_pow_left₀ (norm_nonneg _) hL _)
    (by positivity) (mul_nonneg hC.le (sc_nonneg _ _))

/-- Every cell has an operator norm bound in the transported weight
of velocity order q with summable constants. -/
theorem derivative_rate (S : Packets) (hε : 0 < ε) (hT : 0 ≤ T)
    (hl : -(1:ℝ)/256 ≤ d) (hd : d ≤ 1/128) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, Ready S n → ∀ t ∈ Icc 0 T, ∀ x v,
      derivative (cell ε T S d n) t x v ≤ C * rate n * narrow ε T decayQ t x v := by
  obtain ⟨C,hC,h⟩ := cell_jet S hε hT hd 1
  have hq := narrowCost_pos hε decayQ
  refine ⟨C * narrowCost ε decayQ, mul_pos hC hq, fun n hn t ht x v => ?_⟩
  by_cases ha : derivative (cell ε T S d n) t x v = 0
  · rw [ha]
    exact mul_nonneg (mul_nonneg (mul_pos hC hq).le (rate_pos _).le) (narrow_pos _ _ _ _ _ _).le
  have hb := h n hn t ht (x,v)
  rw [norm_iteratedFDeriv_one, Nat.cast_one] at hb
  exact hb.trans ((active_of_derivative ha).narrow_rate hε
    (by norm_num [decayQ] : 0 ≤ decayQ) hC.le (margin_gradient hl))

/-- The weighted phase integral of a cell's full derivative is bounded by
a geometric sequence, uniformly in the time slice. -/
theorem derivative_moment_rate (S : Packets) (hε : 0 < ε) (hT : 0 ≤ T)
    (hl : -(1:ℝ)/256 ≤ d) (hd : d ≤ 1/128) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, Ready S n → ∀ t ∈ Icc 0 T,
      Integrable (phaseWeight (7/4) (derivative (cell ε T S d n) t)) (volume.prod volume) ∧
      phaseNorm (7/4) (derivative (cell ε T S d n) t) ≤ C * rate n := by
  obtain ⟨C,hC,h⟩ := cell_jet S hε hT hd 1
  refine ⟨C * phaseCost ε (7/4),mul_pos hC (phaseCost_pos hε _),fun n hn t ht => ?_⟩
  refine phase_bound hε (derivative_continuous (hn.cell_smooth ε T d t))
    (fun _ _ ha => active_of_derivative ha) hC (by norm_num)
    (a := power d 1) (fun x v => ?_) ?_
  · simpa only [derivative, abs_norm, norm_iteratedFDeriv_one, Nat.cast_one]
      using h n hn t ht (x,v)
  · unfold power β γ κ
    linarith

end BoltzmannBlowup.Fluid.PhasePulse
