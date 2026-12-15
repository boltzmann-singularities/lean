module

public import BoltzmannBlowup.Fluid.LerayEntropy.Compact

/-!
# Linear tests for quadratic energy bounds

Remark 4, `sec:conclude`. The supporting line to the squared norm
at the limit is an admissible test for weak convergence. Theorem
`Convergence.cumulative_test` applies it to the collision dissipation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

open Energy

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {e : ℕ → ℝ} {F : ℕ → Gas} {h : Gas} {q : Rate} {t : ℝ}

/-- The supporting line to the square at b, evaluated at a. -/
def sqTest (a b : ℝ) := 2*a*b - b^2

/-- The square dominates all its supporting lines. -/
theorem sqTest_le (a b : ℝ) : sqTest a b ≤ a^2 := by
  unfold sqTest
  linarith only [sq_nonneg (a-b)]

/-- There is equality at the chosen point. -/
theorem sqTest_self (b : ℝ) : sqTest b b = b^2 := by unfold sqTest; ring

/-- The supporting line is integrable whenever both arguments are L². -/
theorem sqTest_int {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun z => sqTest (f z) (g z)) μ :=
  ((hf.const_mul 2).integrable_mul hg).sub hg.integrable_sq

/-- An integrated supporting line can always replace the integrated square. -/
theorem sqTest_bound {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ z, sqTest (f z) (g z) ∂μ) ≤ ∫ z, f z ^ 2 ∂μ :=
  integral_mono (sqTest_int hf hg) hf.integrable_sq (fun _ => sqTest_le _ _)

/-- Evaluation of the integrated supporting line. -/
theorem sqTest_integral {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ z, sqTest (f z) (g z) ∂μ) =
      2 * (∫ z, f z * g z ∂μ) - ∫ z, g z ^ 2 ∂μ := by
  simp only [sqTest,mul_assoc]
  have hi : Integrable (fun z => f z * g z) μ := hf.integrable_mul hg
  rw [integral_sub (hi.const_mul 2) hg.integrable_sq,integral_const_mul]

/-- Weak convergence is sufficient on the supporting lines. -/
theorem Weak.quadratic {f : ℕ → X → ℝ} {g b : X → ℝ} (hw : Weak μ f g)
    (hb : MemLp b 2 μ) :
    Tendsto (fun i => ∫ z, sqTest (f i z) (b z) ∂μ) atTop
      (𝓝 (∫ z, sqTest (g z) (b z) ∂μ)) := by
  simp_rw [sqTest_integral hw.limit hb,sqTest_integral (hw.seq _) hb]
  exact ((hw.test b hb).const_mul _).sub_const _

/-- Unweighted collision dissipation accumulated through time t. -/
def cumulative (q : Rate) (t : ℝ) :=
  ∫ z, flatten q z ^ 2 ∂window collisionVolume t

/-- Its linear lower test at a fixed limiting rate q. -/
def cumulativeTest (r q : Rate) (t : ℝ) :=
  ∫ z, sqTest (flatten r z) (flatten q z) ∂window collisionVolume t

/-- The lower tests of collision dissipation converge at every time. -/
theorem Convergence.cumulative_test (hc : Convergence e F h q) (ht : 0 ≤ t) :
    Tendsto (fun i => cumulativeTest (rate (e i) (F i)) q t)
      atTop (𝓝 (cumulative q t)) := by
  have hw := hc.pair _ ht
  simpa only [sqTest_self,cumulativeTest,cumulative] using hw.quadratic hw.limit

/-- Collision dissipation controls a lower test at any earlier time. -/
theorem Convergence.test_before (hc : Convergence e F h q) {s : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (i : ℕ) :
    cumulativeTest (rate (e i) (F i)) q s ≤ cumulative (rate (e i) (F i)) t := by
  have hw := hc.pair _ hs
  have hi := ((hc.pair t (hs.trans hst)).seq i).integrable_sq
  refine (sqTest_bound (hw.seq i) hw.limit).trans ?_
  unfold cumulative
  rw [window_eq s,window_eq t]
  rw [window_eq t] at hi
  exact setIntegral_mono_set hi (ae_of_all _ fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ hz => ⟨Icc_subset_Icc le_rfl hst hz.1,hz.2⟩)

end BoltzmannBlowup.Fluid.LerayEntropy
