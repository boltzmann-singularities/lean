module

public import BoltzmannSoft.Plane.Mild.General
public import BoltzmannSoft.Mild.Scalar

/-!
# The integrated equation on every line

The fixed point of `eq:map` (2.4) satisfies the integrated form of
`eq:be` (1.1) on every admissible finite interval [0,T]. The gain and the full
loss are integrable separately. The characteristic trace is absolutely
continuous even through the focusing time. We give both initial and
terminal parametrisations of the line.

Main declarations `IsMildFixedPoint.gain_integrable`, `IsMildFixedPoint.loss_integrable` and
`IsMildFixedPoint.equation_initial`.

This is the two-dimensional case of Remark 4, at the end of §2.6.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannSoft.Plane

/-- Travelling in two stages along a free line gives the direct flight. -/
theorem flight_comp (t s u : ℝ) (x v : Vel) :
    flight s u (flight t s x v) v = flight t u x v := by
  unfold flight
  module

/-- Flight on the trajectory with initial position y. -/
theorem flight_characteristic (t s : ℝ) (y v : Vel) :
    flight t s (y + t • v) v = y + s • v := by
  unfold flight
  module

/-- Free transport is constant along any one trajectory. -/
theorem free_on_line (k : Kernel) (d t s : ℝ) (x v : Vel) :
    free k d s (flight t s x v) v = free k d t x v := by
  have h : flight t s x v - s • v = x - t • v := by unfold flight; module
  simp only [free, h]

variable {k : Kernel} {d : ℝ} {a : Vel → Vel → ℝ} {f : Gas}

/-- Absolute continuity and the integrated equation on a characteristic ending
at (t,x,v), for the general data in the envelope. -/
theorem IsPositiveSolution.line (hf : IsPositiveSolution k d a f) {t : ℝ}
    (ht : 0 ≤ t) (x v : Vel) (hT : inTime k t) :
    AbsolutelyContinuousOnInterval (fun u => f u (flight t u x v) v) 0 t ∧
    f t x v = a (x - t • v) v +
      ∫ u in Icc 0 t, gain k f f u (flight t u x v) v -
        f u (flight t u x v) v * loss k f u (flight t u x v) v := by
  let F := fun u => f u (flight t u x v) v
  let l := fun u => loss k f u (flight t u x v) v
  let q := fun u => gain k f f u (flight t u x v) v
  have hl : IntegrableOn l (Icc 0 t) := hf.1.loss_line_integrable_on t t x v
  have hq : IntegrableOn q (Icc 0 t) := hf.1.gain_line_integrable_on t t x v
  have he (s : ℝ) (hs : s ∈ Icc 0 t) :
      F s = Real.exp (-(∫ r in Icc 0 s, l r)) * a (x - t • v) v +
        ∫ u in Icc 0 s, Real.exp (-(∫ r in Icc u s, l r)) * q u := by
    unfold F
    have he : flight t s x v - s • v = x - t • v := by unfold flight; module
    rw [hf.eq hs.1 _ _ (hT.mono hs.2), he]
    simp only [integratedGain, attenuation, flight_comp, l, q]
  obtain ⟨ha,hb⟩ := scalar_mild_equation ht hl hq he
  refine ⟨ha, ?_⟩
  have h : F t = f t x v := by simp [F, flight]
  exact h.symm.trans hb

/-- Absolute continuity and the integrated equation on a characteristic ending
at (t,x,v), with t no later than the end of the continuation interval. -/
theorem IsMildFixedPoint.line_global (hf : IsMildFixedPoint k d f) {t : ℝ}
    (ht : 0 ≤ t) (x v : Vel) (hT : inTime k t) :
    AbsolutelyContinuousOnInterval (fun u => f u (flight t u x v) v) 0 t ∧
    f t x v = free k d t x v +
      ∫ u in Icc 0 t, gain k f f u (flight t u x v) v -
        f u (flight t u x v) v * loss k f u (flight t u x v) v :=
  IsPositiveSolution.line (a := datum k d) hf ht x v hT

/-- Absolute continuity and the integrated equation on a characteristic ending
at (t,x,v), with t no later than the end of the continuation interval. -/
theorem IsMildFixedPoint.line (hf : IsMildFixedPoint k d f) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
    AbsolutelyContinuousOnInterval (fun u => f u (flight t u x v) v) 0 t ∧
    f t x v = free k d t x v +
      ∫ u in Icc 0 t, gain k f f u (flight t u x v) v -
        f u (flight t u x v) v * loss k f u (flight t u x v) v :=
  hf.line_global ht.1 x v ((inTime_two k).mono ht.2)

/-- The integrated equation in terminal coordinates. -/
theorem IsMildFixedPoint.equation (hf : IsMildFixedPoint k d f) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
    f t x v = free k d t x v +
      ∫ u in Icc 0 t, gain k f f u (flight t u x v) v -
        f u (flight t u x v) v * loss k f u (flight t u x v) v :=
  (hf.line ht x v).2

/-- The initial value holds at every phase point. -/
theorem IsMildFixedPoint.initial (hf : IsMildFixedPoint k d f) (x v : Vel) :
    f 0 x v = datum k d x v := by
  simpa [free] using hf.equation (show (0 : ℝ) ∈ Icc (0 : ℝ) 2 by simp) x v

/-- Absolute continuity across time one on every compact time interval. -/
theorem IsMildFixedPoint.absolutelyContinuous_on (hf : IsMildFixedPoint k d f)
    {T : ℝ} (hT : 0 ≤ T) (y v : Vel) (he : inTime k T) :
    AbsolutelyContinuousOnInterval (fun u => f u (y + u • v) v) 0 T := by
  simpa only [flight_characteristic] using (hf.line_global hT (y + T • v) v he).1

/-- Absolute continuity along each characteristic up to time two. -/
theorem IsMildFixedPoint.absolutelyContinuous (hf : IsMildFixedPoint k d f) (y v : Vel) :
    AbsolutelyContinuousOnInterval (fun u => f u (y + u • v) v) 0 2 :=
  hf.absolutelyContinuous_on (by norm_num) y v (inTime_two k)

/-- Time-integrable gain along a line with initial position y. -/
theorem IsMildFixedPoint.gain_integrable_on (T : ℝ) (hf : IsMildFixedPoint k d f) (y v : Vel) :
    IntegrableOn (fun u => gain k f f u (y + u • v) v) (Icc (0 : ℝ) T) := by
  simpa only [flight_characteristic] using hf.1.gain_line_integrable_on T T (y + T • v) v

/-- Time-integrable gain along a line with initial position y. -/
theorem IsMildFixedPoint.gain_integrable (hf : IsMildFixedPoint k d f) (y v : Vel) :
    IntegrableOn (fun u => gain k f f u (y + u • v) v) (Icc (0 : ℝ) 2) :=
  hf.gain_integrable_on 2 y v

/-- Time-integrable full loss along a line with initial position y. -/
theorem IsMildFixedPoint.loss_integrable_on (T : ℝ) (hf : IsMildFixedPoint k d f) (y v : Vel) :
    IntegrableOn (fun u => f u (y + u • v) v * loss k f u (y + u • v) v)
      (Icc (0 : ℝ) T) := by
  simpa only [flight_characteristic] using hf.1.loss_product_integrable_on T T (y + T • v) v

/-- Time-integrable full loss along a line with initial position y. -/
theorem IsMildFixedPoint.loss_integrable (hf : IsMildFixedPoint k d f) (y v : Vel) :
    IntegrableOn (fun u => f u (y + u • v) v * loss k f u (y + u • v) v)
      (Icc (0 : ℝ) 2) :=
  hf.loss_integrable_on 2 y v

/-- The integrated equation in initial coordinates. -/
theorem IsPositiveSolution.equation_initial (hf : IsPositiveSolution k d a f) {t : ℝ}
    (ht : 0 ≤ t) (y v : Vel) (hT : inTime k t) :
    f t (y + t • v) v = a y v +
      ∫ u in Icc 0 t, gain k f f u (y + u • v) v -
        f u (y + u • v) v * loss k f u (y + u • v) v := by
  simpa only [flight_characteristic, add_sub_cancel_right] using
    (hf.line ht (y + t • v) v hT).2

/-- The integrated equation in initial coordinates. -/
theorem IsMildFixedPoint.equation_initial_global (hf : IsMildFixedPoint k d f) {t : ℝ}
    (ht : 0 ≤ t) (y v : Vel) (hT : inTime k t) :
    f t (y + t • v) v = datum k d y v +
      ∫ u in Icc 0 t, gain k f f u (y + u • v) v -
        f u (y + u • v) v * loss k f u (y + u • v) v :=
  IsPositiveSolution.equation_initial (a := datum k d) hf ht y v hT

/-- The integrated equation in initial coordinates. -/
theorem IsMildFixedPoint.equation_initial (hf : IsMildFixedPoint k d f) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 2) (y v : Vel) :
    f t (y + t • v) v = datum k d y v +
      ∫ u in Icc 0 t, gain k f f u (y + u • v) v -
        f u (y + u • v) v * loss k f u (y + u • v) v :=
  hf.equation_initial_global ht.1 y v ((inTime_two k).mono ht.2)

/-- The quantitative error in (2.5) on the full interval of construction.
Both the gain and the loss contribute at most 4 C d² V⁻ᵏ W. -/
theorem IsMildFixedPoint.approximation (hf : IsMildFixedPoint k d f) {t : ℝ}
    (ht : 0 ≤ t) (x v : Vel) (hT : inTime k t) :
    |f t x v - free k d t x v| ≤
      8 * SmallData.lineConstant k * d ^ 2 * bracket v ^ (-kappa k) * envelope k t x v := by
  let q := fun u => gain k f f u (flight t u x v) v
  let l := fun u => loss k f u (flight t u x v) v
  let F := fun u => f u (flight t u x v) v
  let A := 2 * d * envelope k t x v
  have hp : 0 ≤ A := mul_nonneg hf.1.radius_nonneg (envelope_pos ..).le
  have hq : IntegrableOn q (Icc 0 t) := hf.1.gain_line_integrable_on t t x v
  have hl : IntegrableOn l (Icc 0 t) := hf.1.loss_line_integrable_on t t x v
  have hfl : IntegrableOn (fun u => F u * l u) (Icc 0 t) :=
    hf.1.loss_product_integrable_on t t x v
  have hq' := integrated_abs_gain_decay t k hf.1.1 hf.1.1 (hf.1.bound_on t) (hf.1.bound_on t)
    hf.1.radius_nonneg hf.1.radius_nonneg le_rfl le_rfl x v hT
  have hl' := integrated_abs_loss_decay t k hf.1.1 (hf.1.bound_on t) hf.1.radius_nonneg
    le_rfl le_rfl x v hT
  rw [(hf.line_global ht x v hT).2, add_sub_cancel_left]
  refine abs_integral_le_integral_abs.trans ?_
  have hi := hl.integrable.abs.const_mul A
  refine (integral_mono ((hq.integrable.sub hfl).abs) (hq.integrable.abs.add hi) ?_).trans ?_
  · intro u
    change |q u - F u * l u| ≤ |q u| + A * |l u|
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    have hb : |F u| ≤ A := by
      have hh := hf.1.abs_le u (flight t u x v) v
      simpa only [A, F, envelope, focus_on_line] using hh
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  · simp only [Pi.add_apply]
    rw [integral_add hq.integrable.abs hi, integral_const_mul]
    refine (add_le_add hq' (mul_le_mul_of_nonneg_left hl' hp)).trans_eq ?_
    unfold A
    ring

/-- The approximation in the form used for the singular profile (2.10). -/
theorem IsMildFixedPoint.approx (hf : IsMildFixedPoint k d f) (hd : 0 < d)
    (_hs : d ≤ SmallData.threshold k) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x v : Vel,
      |f t x v - free k d t x v| ≤ C * bracket v ^ (-kappa k) * envelope k t x v := by
  refine ⟨8 * SmallData.lineConstant k * d ^ 2, ?_, fun t ht x v =>
    hf.approximation ht.1 x v ((inTime_one k).mono ht.2)⟩
  have hc := SmallData.lineConstant_pos k
  positivity

end BoltzmannSoft.Plane
