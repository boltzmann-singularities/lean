module

public import Landau.Bernstein.Maximum
public import Landau.Conventions
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The logarithmic Bernstein barrier

This is the scalar comparison after `eq:comm` and `eq:prod` in §§3.2–3.3.
The primitive `logTime` is bounded by two uniformly up to time one.
The barrier only has to dominate the running maximum at a first contact,
so the same argument works in the presence of a time delay.

* `compare_log_barrier` takes the initial height of the barrier to zero.
* `bootstrap_order_two` gives the linear bound in the amplitude and the
  uniform bootstrap with a numerical threshold.
* `bound_higher_order` gives the bound without a smallness restriction.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
namespace Landau.Bernstein

/-- The integral of Λ(1-r) from zero to t. -/
def logTime (t : ℝ) : ℝ := 2 * t + (1 - t) * Real.log (1 - t)

/-- The initial value of the primitive. -/
@[simp] theorem logTime_zero : logTime 0 = 0 := by simp [logTime]

/-- The logarithmic factor stays above one on the time interval of interest. -/
theorem one_le_lambda_time {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : 1 ≤ Lambda (1 - t) := by
  have hs := sub_pos.mpr ht.2
  rw [Lambda, Real.log_div (Real.exp_pos 1).ne' hs.ne', Real.log_exp]
  linarith [Real.log_nonpos hs.le (sub_le_self _ ht.1)]

/-- Derivative of the exact primitive of the logarithmic loss. -/
theorem hasDerivAt_logTime {t : ℝ} (ht : t < 1) :
    HasDerivAt logTime (Lambda (1 - t)) t := by
  have hs := sub_pos.mpr ht
  have hmul := (Real.hasDerivAt_mul_log hs.ne').comp t ((hasDerivAt_id' t).const_sub 1)
  rw [Lambda, Real.log_div (Real.exp_pos 1).ne' hs.ne', Real.log_exp]
  convert ((hasDerivAt_id' t).const_mul 2).add hmul using 1
  · rfl
  · ring

/-- Monotonicity permits comparison of the delayed input to the current barrier. -/
theorem logTime_mono : MonotoneOn logTime (Ico 0 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico _ _) (f' := fun t => Lambda (1 - t))
    (fun _ ht => (hasDerivAt_logTime ht.2).continuousAt.continuousWithinAt) ?_ ?_
  · exact fun _ ht => (hasDerivAt_logTime (interior_subset ht).2).hasDerivWithinAt
  · exact fun _ ht => zero_le_one.trans (one_le_lambda_time (interior_subset ht))

/-- Nonnegativity of the primitive on the physical time interval. -/
theorem logTime_nonneg {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : 0 ≤ logTime t := by
  rw [← logTime_zero]
  exact logTime_mono ⟨le_rfl, zero_lt_one⟩ ht ht.1

/-- The entire logarithmic loss costs at most two. -/
theorem logTime_le_two {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : logTime t ≤ 2 := by
  have hs := sub_nonneg.mpr ht.2.le
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hs
    (Real.log_nonpos hs (sub_le_self _ ht.1)))).trans (by linarith [ht.2])

/-- The comparison height with coefficient c and positive initial height δ. -/
def height (c δ t : ℝ) : ℝ := (1 + δ) * Real.exp (c * logTime t) - 1

/-- Initial value of the comparison height. -/
@[simp] theorem height_zero (c δ : ℝ) : height c δ 0 = δ := by simp [height]

/-- The bound increases along each characteristic in time. -/
theorem height_mono {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) :
    MonotoneOn (height c δ) (Ico 0 1) := by
  intro x hx y hy hxy
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (logTime_mono hx hy hxy) hc))
    (by positivity : 0 ≤ 1 + δ)) 1

/-- The height stays positive before the limiting argument. -/
theorem height_pos {c δ t : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (ht : t ∈ Ico (0 : ℝ) 1) :
    0 < height c δ t := by
  have h := height_mono hc hδ.le ⟨le_rfl, zero_lt_one⟩ ht ht.1
  rw [height_zero] at h
  exact hδ.trans_le h

/-- Global upper bound for the comparison height. -/
theorem height_le {c δ t : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) (ht : t ∈ Ico (0 : ℝ) 1) :
    height c δ t ≤ (1 + δ) * Real.exp (2 * c) - 1 := by
  have h : c * logTime t ≤ 2 * c := by
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (logTime_le_two ht) hc
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr h) (by positivity : 0 ≤ 1 + δ)) 1

/-- The barrier solves the ODE in §3.2. -/
theorem hasDerivAt_height (c δ : ℝ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (height c δ) (c * Lambda (1 - t) * (1 + height c δ t)) t := by
  convert ((((hasDerivAt_logTime ht).const_mul c).exp).const_mul (1 + δ)).sub_const 1 using 1
  · rfl
  · unfold height
    ring

/-- The derivative of the squared barrier has the extra factor two needed at contact. -/
theorem hasDerivAt_sq_height (c δ : ℝ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun r => height c δ r ^ 2)
      (2 * (c * Lambda (1 - t) * (height c δ t ^ 2 + height c δ t))) t := by
  convert (hasDerivAt_height c δ ht).pow 2 using 1
  norm_num
  ring

section Comparison

variable {E : Type*} [TopologicalSpace E] [T2Space E]

/-- A continuous energy density starting at zero and supported in a common compact
set on the time slab. -/
structure CompactEnergy (T : ℝ) (S : ℝ → E → ℝ) : Prop where
  /-- Joint continuity up to the two time faces. -/
  continuous : ContinuousOn (fun z : ℝ × E => S z.1 z.2) (Icc 0 T ×ˢ univ)
  /-- The perturbation has zero initial value. -/
  initial : ∀ x, S 0 x = 0
  /-- One compact set works for the entire slab. -/
  support : ∃ K : Set E, IsCompact K ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∉ K, S t x = 0

/-- The scalar differential inequality at a running maximum of height `a^2`.
Only maxima with `a ≤ m` have to be tested. In particular m can be the bootstrap
threshold while c includes the amplitude. -/
def AtPeak (T c m : ℝ) (S : ℝ → E → ℝ) : Prop :=
  ∀ t ∈ Ioc (0 : ℝ) T, ∀ x a, 0 < a → a ≤ m → S t x = a ^ 2 →
    (∀ r ∈ Icc (0 : ℝ) t, ∀ y, S r y ≤ a ^ 2) →
    ∃ d, HasDerivWithinAt (fun r => S r x) d (Icc 0 T) t ∧
      d ≤ c * Lambda (1 - t) * (a ^ 2 + a)

/-- Comparison with strictly positive initial height. -/
theorem below_sq_height {S : ℝ → E → ℝ} {T c m δ : ℝ} (hT : T < 1)
    (hc : 0 < c) (hδ : 0 < δ) (hm : (1 + δ) * Real.exp (2 * c) - 1 ≤ m)
    (hS : CompactEnergy T S) (hp : AtPeak T c m S) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x, S t x < height c δ t ^ 2 := by
  let u (t : ℝ) (x : E) := S t x - height c δ t ^ 2
  have htime (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : t ∈ Ico (0 : ℝ) 1 :=
    ⟨ht.1, ht.2.trans_lt hT⟩
  have hcont : ContinuousOn (height c δ) (Icc 0 T) :=
    fun _ ht => (hasDerivAt_height c δ (ht.2.trans_lt hT)).continuousAt.continuousWithinAt
  have hu : ContinuousOn (fun z : ℝ × E => u z.1 z.2) (Icc 0 T ×ˢ univ) :=
    hS.continuous.sub ((hcont.comp (show ContinuousOn Prod.fst (Icc (0 : ℝ) T ×ˢ (univ : Set E)) from continuousOn_fst) (fun _ hz => hz.1)).pow 2)
  have hi (x : E) : u 0 x < 0 := by
    simp only [u, hS.initial, height_zero, sub_neg]
    positivity
  obtain ⟨K, hK, hsup⟩ := hS.support
  have ho (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : E) (hx : x ∉ K) : u t x < 0 := by
    have hh := height_pos hc.le hδ (htime t ht)
    unfold u
    rw [hsup t ht x hx, sub_neg]
    positivity
  by_contra! hfail
  obtain ⟨t₀, ht₀, x₀, hbad⟩ := hfail
  obtain ⟨t, ht, x, hx, hpre⟩ := exists_first_contact hK hu hi ho
    ⟨t₀, ht₀, x₀, sub_nonneg.mpr hbad⟩
  have ht' := htime t ⟨ht.1.le, ht.2⟩
  have ha := height_pos hc.le hδ ht'
  have hbound (r : ℝ) (hr : r ∈ Icc (0 : ℝ) t) (y : E) : S r y ≤ height c δ t ^ 2 := by
    have hr' := htime r ⟨hr.1, hr.2.trans ht.2⟩
    exact (sub_nonpos.mp (hpre r hr y)).trans
      (pow_le_pow_left₀ (height_pos hc.le hδ hr').le (height_mono hc.le hδ.le hr' ht' hr.2) 2)
  obtain ⟨d, hd, hle⟩ := hp t ht x (height c δ t) ha
    ((height_le hc.le hδ.le ht').trans hm) (sub_eq_zero.mp hx) hbound
  have hnonneg := derivative_nonneg_at_contact ht (u := fun r => u r x)
    (fun r hr => (hpre r hr x).trans (le_of_eq hx.symm))
    (hd.sub (hasDerivAt_sq_height c δ ht'.2).hasDerivWithinAt)
  have hl := zero_lt_one.trans_le (one_le_lambda_time ht')
  have hpos : 0 < c * Lambda (1 - t) * (height c δ t ^ 2 + height c δ t) := by positivity
  linarith only [hpos, hle, hnonneg]

/-- Sending δ to zero gives the uniform bound in §3.2, independent of the
time cutoff and of the size of the spatial support. -/
theorem compare_log_barrier {S : ℝ → E → ℝ} {T c m : ℝ} (hT : T < 1)
    (hc : 0 < c) (hm : Real.exp (2 * c) - 1 < m)
    (hS : CompactEnergy T S) (hp : AtPeak T c m S) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x, S t x ≤ (Real.exp (2 * c) - 1) ^ 2 := by
  have hlim : Tendsto (fun δ => (1 + δ) * Real.exp (2 * c) - 1) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.exp (2 * c) - 1)) := by
    have hcont : Continuous (fun δ : ℝ => (1 + δ) * Real.exp (2 * c) - 1) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  intro t ht x
  refine ge_of_tendsto (hlim.pow 2) ?_
  filter_upwards [self_mem_nhdsWithin, hlim.eventually_lt_const hm] with δ hδ hδm
  have htime : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_lt hT⟩
  exact (below_sq_height hT hc hδ hδm.le hS hp t ht x).le.trans
    (pow_le_pow_left₀ (height_pos hc.le hδ htime).le (height_le hc.le (le_of_lt hδ) htime) 2)

/-- The numerical amplitude restriction `16 * C * ε ≤ 1` suffices to keep
the exponential correction below the bootstrap threshold one half. -/
theorem small_exponential {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hsmall : 16 * C * ε ≤ 1) :
    Real.exp (2 * (C * ε)) - 1 ≤ 4 * C * ε ∧ Real.exp (2 * (C * ε)) - 1 < 1 / 2 := by
  have hx : |2 * (C * ε)| ≤ 1 := by rw [abs_of_pos (by positivity)]; linarith
  have he := (le_abs_self _).trans (Real.abs_exp_sub_one_le hx)
  rw [abs_of_pos (by positivity : 0 < 2 * (C * ε))] at he
  constructor <;> linarith

/-- Closure of the order-two bootstrap in `eq:norm`. The bound on the square
retains the factor ε². -/
theorem bootstrap_order_two {S : ℝ → E → ℝ} {T C ε : ℝ} (hT : T < 1)
    (hC : 0 < C) (hε : 0 < ε) (hsmall : 16 * C * ε ≤ 1)
    (hS : CompactEnergy T S) (hp : AtPeak T (C * ε) (1 / 2) S) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x, S t x ≤ (4 * C * ε) ^ 2 := by
  obtain ⟨he, hm⟩ := small_exponential hC hε hsmall
  have hn : 0 ≤ Real.exp (2 * (C * ε)) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  exact fun t ht x => (compare_log_barrier hT (mul_pos hC hε) hm hS hp t ht x).trans
    (pow_le_pow_left₀ hn he 2)

/-- The higher-order estimate in §3.3. Once the lower orders are bounded
the peak estimate has no cap, and no further smallness is used. -/
theorem bound_higher_order {S : ℝ → E → ℝ} {T c : ℝ} (hT : T < 1)
    (hc : 0 < c) (hS : CompactEnergy T S)
    (hp : ∀ m : ℝ, AtPeak T c m S) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x, S t x ≤ (Real.exp (2 * c) - 1) ^ 2 :=
  compare_log_barrier hT hc (sub_lt_self _ zero_lt_one) hS (hp _)

end Comparison
end Landau.Bernstein
