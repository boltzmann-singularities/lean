module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Picard iteration with an exponential time weight

In §4, for a fixed regularisation, we localise the quadratic map in
the weighted sup norm. A change of unknowns by exp(−ct) then makes
the integral equation a contraction on the whole slab. No continuity
in time with values in the sup norm is needed. The parameter space X
will be the labels of the free characteristics.

Section 4 (`sec:construction`). See `Picard.Estimates` and `Picard.exists_state`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Picard
open MeasureTheory Set Real
open scoped NNReal

/-- Jointly continuous bounded unknown, including the exponential factor. -/
abbrev State (X : Type*) [TopologicalSpace X] := BoundedContinuousFunction (ℝ × X) ℝ

/-- Clamping time allows the use of an unrestricted function space on the line. -/
def time (t : ℝ) : ℝ := max 0 (min 2 t)

/-- Clamping time to the slab preserves continuity. -/
@[fun_prop] theorem continuous_time : Continuous time := by unfold time; fun_prop

/-- The clamped time always belongs to the closed interval. -/
theorem time_mem (t : ℝ) : time t ∈ Icc (0 : ℝ) 2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Clamping fixes times on the slab. -/
theorem time_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) : time t = t := by
  rw [time, min_eq_right ht.2, max_eq_right ht.1]

private theorem exp_estimate {c b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t)
    {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ r ∈ Icc 0 t, |f r| ≤ c * exp (c * r) * b) :
    exp (-(c * t)) * |∫ r in (0 : ℝ)..t, f r| ≤ b := by
  have hd (r : ℝ) : HasDerivAt (fun s => exp (c * s) * b) (c * exp (c * r) * b) r := by
    simpa only [mul_one, mul_comm (exp _)] using
      (((hasDerivAt_id' r).const_mul c).exp.mul_const b)
  have hi : IntervalIntegrable (fun r => c * exp (c * r) * b) volume 0 t :=
    (by fun_prop : Continuous (fun r => c * exp (c * r) * b)).intervalIntegrable _ _
  have he := (intervalIntegral.abs_integral_le_integral_abs (f := f) ht).trans
    (intervalIntegral.integral_mono_on ht (hf.abs.intervalIntegrable _ _) hi h)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) hi] at he
  rw [Real.exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  exact he.trans (sub_le_self _ (by positivity))

variable {X : Type*} [TopologicalSpace X]

/-- Joint continuity and bounds on the right-hand side expressed through
the scaled unknown. The factor exp(ct) exactly compensates the scaling. -/
structure Estimates (F : State X → ℝ × X → ℝ) (K c : ℝ) : Prop where
  /-- A fixed Lipschitz scale. -/
  pos : 0 < c
  /-- A uniform bound on the localised source. -/
  bound : ∀ u z, z.1 ∈ Icc (0 : ℝ) 2 → |F u z| ≤ K
  /-- Joint continuity along all the lines. -/
  continuous : ∀ u, ContinuousOn (F u) (Icc 0 2 ×ˢ univ)
  /-- The source has a global Lipschitz constant after localising. -/
  lip : ∀ u v z, z.1 ∈ Icc (0 : ℝ) 2 →
    |F u z - F v z| ≤ c * exp (c * z.1) * ((1/2) * dist u v)

variable {F : State X → ℝ × X → ℝ} {K c B : ℝ} {g : X → ℝ}

private theorem continuous_extension (h : Estimates F K c) (u : State X) :
    Continuous (fun z : ℝ × X => F u (time z.1,z.2)) :=
  (h.continuous u).comp_continuous (by fun_prop) fun z => ⟨time_mem _, mem_univ _⟩

private theorem continuous_source (h : Estimates F K c) (u : State X) (x : X) :
    Continuous (fun r => F u (time r,x)) :=
  (continuous_extension h u).comp (show Continuous (fun r : ℝ => (r,x)) by fun_prop)

private def step (F : State X → ℝ × X → ℝ) (g : X → ℝ) (c : ℝ)
    (u : State X) (z : ℝ × X) : ℝ :=
  exp (-(c * time z.1)) * (g z.2 + ∫ r in (0 : ℝ)..time z.1, F u (time r,z.2))

private theorem continuous_step (h : Estimates F K c) (hg : Continuous g) (u : State X) :
    Continuous (step F g c u) := by
  have hm : Continuous (fun z : ℝ × X =>
      ∫ r in (0 : ℝ)..time z.1, F u (time r,z.2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (z : ℝ × X) r => F u (time r,z.2))
      ((continuous_extension h u).comp (show Continuous
        (fun z : (ℝ × X) × ℝ => (z.2,z.1.2)) by fun_prop)) (by fun_prop)
  unfold step
  fun_prop

private theorem step_bound (h : Estimates F K c) (hK : 0 ≤ K)
    (hb : ∀ x, |g x| ≤ B) (u : State X) (z : ℝ × X) :
    ‖step F g c u z‖ ≤ B + K * 2 := by
  have ht := time_mem z.1
  have he : exp (-(c * time z.1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg h.pos.le ht.1))
  have hi : ‖∫ r in (0 : ℝ)..time z.1, F u (time r,z.2)‖ ≤ K * |time z.1 - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun _ _ => h.bound _ _ (time_mem _)
  rw [sub_zero, abs_of_nonneg ht.1] at hi
  rw [step, norm_mul, Real.norm_of_nonneg (exp_pos _).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) he).trans ((norm_add_le _ _).trans
    (add_le_add (hb _) (hi.trans (mul_le_mul_of_nonneg_left ht.2 hK))))

private theorem step_contraction (h : Estimates F K c) (g : X → ℝ)
    (u v : State X) (z : ℝ × X) :
    dist (step F g c u z) (step F g c v z) ≤ (1/2 : ℝ) * dist u v := by
  have hu := continuous_source h u z.2
  have hv := continuous_source h v z.2
  have ht := time_mem z.1
  rw [Real.dist_eq, step, step, ← mul_sub, add_sub_add_left_eq_sub, abs_mul,
    abs_of_pos (exp_pos _), ← intervalIntegral.integral_sub
      (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _)]
  refine exp_estimate (by positivity) ht.1 (hu.sub hv) fun r hr => ?_
  have he := time_eq (show r ∈ Icc (0 : ℝ) 2 from ⟨hr.1, hr.2.trans ht.2⟩)
  simpa only [he] using h.lip u v (time r,z.2) (time_mem _)

/-- Existence of a joint continuous solution for a globally bounded source
with the stated Lipschitz estimate. The returned function has to be
multiplied by exp(ct) to recover the ordinary unknown. -/
theorem exists_state (h : Estimates F K c) (hK : 0 ≤ K)
    (hg : Continuous g) (hb : ∀ x, |g x| ≤ B) :
    ∃ u : State X, (∀ x, u (0,x) = g x) ∧ ∀ t ∈ Icc (0 : ℝ) 2, ∀ x,
      HasDerivWithinAt (fun r => exp (c * r) * u (r,x)) (F u (t,x)) (Icc 0 2) t := by
  let Φ : State X → State X := fun u =>
    BoundedContinuousFunction.ofNormedAddCommGroup _ (continuous_step h hg u)
      _ (step_bound h hK hb u)
  have hΦ : ContractingWith (⟨1/2, by norm_num⟩ : ℝ≥0) Φ := by
    refine ⟨by change (1/2 : ℝ) < 1; norm_num, lipschitzWith_iff_dist_le_mul.mpr fun u v => ?_⟩
    change dist (Φ u) (Φ v) ≤ (1/2 : ℝ) * dist u v
    exact (BoundedContinuousFunction.dist_le (by positivity)).mpr (step_contraction h g u v)
  let u := ContractingWith.fixedPoint Φ hΦ
  have hu : Φ u = u := hΦ.fixedPoint_isFixedPt
  have he (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 2) (x : X) :
      exp (c * r) * u (r,x) = g x + ∫ s in (0 : ℝ)..r, F u (time s,x) := by
    have hx : u (r,x) = step F g c u (r,x) :=
      congrArg (fun v : State X => v (r,x)) hu.symm
    rw [hx]
    simp only [step, time_eq hr, ← mul_assoc, ← Real.exp_add, add_neg_cancel, exp_zero, one_mul]
  refine ⟨u, fun x => by simpa using he 0 (by simp) x, fun t ht x => ?_⟩
  have hc := continuous_source h u x
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  rw [time_eq ht] at hd
  exact (hd.const_add (g x)).hasDerivWithinAt.congr_of_mem (fun r hr => he r hr x) ht

end Boltzmann.Picard
