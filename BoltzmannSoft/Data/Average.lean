module

public import BoltzmannSoft.Data.Moments
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# A spatial averaging inequality

For Remark 2 (`rem:data`, §1.2), a higher-order difference
controls the error in recovering a function value from nearby translates.
Averaging the resulting estimate over the ball of increments gives a
pointwise bound in terms of the spatial integral and a bound on the
highest derivative. The main result is `Initial.spatial_average`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Set Filter

namespace BoltzmannSoft.Initial

section Difference

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Forward differences with one common step, iterated from order zero. -/
def forward (f : E → ℝ) (h : E) : ℕ → E → ℝ
  | 0 => f
  | n + 1 => fun x => forward f h n (x + h) - forward f h n x

private theorem forward_smooth {f : E → ℝ} {j : ℕ} (hf : ContDiff ℝ j f)
    (h : E) (n : ℕ) : ContDiff ℝ j (forward f h n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact (ih.comp (contDiff_id.add contDiff_const)).sub ih

private theorem forward_derivative {f : E → ℝ} {j : ℕ} (hf : ContDiff ℝ j f)
    {M : ℝ} (hM : ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ M)
    (h : E) (n i : ℕ) (hij : i + n = j) (x : E) :
    ‖iteratedFDeriv ℝ i (forward f h n) x‖ ≤ M * ‖h‖ ^ n := by
  induction n generalizing i x with
  | zero =>
    rw [Nat.add_zero] at hij
    rw [forward, hij, pow_zero, mul_one]
    exact hM x
  | succ n ih =>
    have hi : (i : WithTop ℕ∞) < j := by exact_mod_cast (show i < j by omega)
    have hd := forward_smooth hf h n
    have hd' : ContDiff ℝ i (fun y => forward f h n (y + h)) :=
      (hd.comp (contDiff_id.add contDiff_const)).of_le hi.le
    have hb (y : E) (_ : y ∈ univ) :
        ‖fderiv ℝ (iteratedFDeriv ℝ i (forward f h n)) y‖ ≤ M * ‖h‖ ^ n := by
      rw [norm_fderiv_iteratedFDeriv]
      exact ih (i+1) (by omega) y
    have hm := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hd.differentiable_iteratedFDeriv hi y) hb (mem_univ x) (mem_univ (x+h))
    change ‖iteratedFDeriv ℝ i ((fun y => forward f h n (y+h)) - forward f h n) x‖ ≤ _
    rw [iteratedFDeriv_sub hd' (hd.of_le hi.le), Pi.sub_apply, iteratedFDeriv_comp_add_right]
    simpa only [add_sub_cancel_left, pow_succ, mul_assoc] using hm

/-- Mean-value estimate for a forward difference of the same order
as the highest derivative controlled. -/
theorem forward_bound {f : E → ℝ} {j : ℕ} (hf : ContDiff ℝ j f)
    {M : ℝ} (hM : ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ M) (h x : E) :
    |forward f h j x| ≤ M * ‖h‖ ^ j := by
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
    forward_derivative hf hM h j 0 (zero_add j) x

omit [NormedSpace ℝ E] in
/-- Invert the successive differences at x. Every value in the sum
is translated at least once, which allows spatial averaging. -/
theorem forward_recovery (f : E → ℝ) (h x : E) (j : ℕ) :
    |f x| ≤ |forward f h j x| + ∑ n ∈ Finset.range j, |forward f h n (x+h)| := by
  induction j with
  | zero => simp [forward]
  | succ j ih =>
    rw [forward, Finset.sum_range_succ]
    have ht := abs_sub_le (forward f h j x) (forward f h j (x+h)) 0
    rw [sub_zero, sub_zero, abs_sub_comm] at ht
    linarith only [ht, ih]

end Difference

private theorem shifted_integral {f : Vel → ℝ} (hf : Integrable f) (hn : ∀ x, 0 ≤ f x)
    (x : Vel) (n m : ℕ) (hm : 1 ≤ m) :
    Integrable (fun h => forward f h n (x + (m : ℝ) • h)) ∧
      (∫ h, |forward f h n (x + (m : ℝ) • h)|) ≤ 2 ^ n * ∫ y, f y := by
  induction n generalizing m with
  | zero =>
    have h₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hp : 0 < (m : ℝ) := by linarith
    simp only [forward, abs_of_nonneg (hn _), pow_zero, one_mul]
    refine ⟨(integrable_comp_smul_iff volume _ hp.ne').2 (hf.comp_add_left x), ?_⟩
    rw [Measure.integral_comp_smul volume (fun y => f (x+y)), integral_add_left_eq_self,
      show Module.finrank ℝ Vel = 3 by simp [Vel], smul_eq_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (integral_nonneg hn) (inv_le_one_of_one_le₀ (one_le_pow₀ h₁))
  | succ n ih =>
    obtain ⟨hi₁, hb₁⟩ := ih (m+1) (by omega)
    obtain ⟨hi₂, hb₂⟩ := ih m hm
    let a := fun h => forward f h n (x + ((m+1 : ℕ) : ℝ) • h)
    let b := fun h => forward f h n (x + (m : ℝ) • h)
    have he : (fun h => forward f h (n+1) (x + (m : ℝ) • h)) = a - b := by
      ext h
      simp only [a, b, Pi.sub_apply, forward, Nat.cast_add, Nat.cast_one, add_smul,
        one_smul, add_assoc]
    have hi : Integrable (fun h => forward f h (n+1) (x + (m : ℝ) • h)) := by
      rw [he]
      exact hi₁.sub hi₂
    refine ⟨hi, ?_⟩
    apply (integral_mono hi.abs (hi₁.abs.add hi₂.abs) (fun h => ?_)).trans
    · simp only [Pi.add_apply]
      rw [integral_add hi₁.abs hi₂.abs, pow_succ]
      linarith only [hb₁, hb₂]
    · change |forward f h (n+1) (x + (m : ℝ) • h)| ≤ |a h| + |b h|
      rw [congrFun he h]
      exact abs_sub _ _


/-- The averaging constant in three spatial dimensions. -/
def averageConstant (j : ℕ) : ℝ := 2 ^ j / (Real.pi * 4 / 3)

/-- The averaging constant is positive at every order. -/
theorem averageConstant_pos (j : ℕ) : 0 < averageConstant j := by
  unfold averageConstant
  positivity

/-- Average the translates on a ball of radius R to estimate a spatial
slice by its mass and a bound on the j-th spatial derivative. -/
theorem spatial_average {f : Vel → ℝ} {j : ℕ} (hf : ContDiff ℝ j f)
    (hi : Integrable f) (hn : ∀ x, 0 ≤ f x) {M : ℝ}
    (hM : ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ M) (x : Vel) {R : ℝ} (hR : 0 < R) :
    f x ≤ M * R ^ j + averageConstant j * (∫ y, f y) / R ^ 3 := by
  have hM₀ := (norm_nonneg _).trans (hM x)
  let F := fun n (h : Vel) => |forward f h n (x+h)|
  have hF (n : ℕ) : Integrable (F n) ∧ (∫ h, F n h) ≤ 2 ^ n * ∫ y, f y := by
    obtain ⟨ha,hb⟩ := shifted_integral hi hn x n 1 le_rfl
    simpa only [F, Nat.cast_one, one_smul] using And.intro ha.abs hb
  have hFi := integrable_finsetSum (Finset.range j) (f := F) (fun n _ => (hF n).1)
  have hbound (h : Vel) (hh : h ∈ ball (0 : Vel) R) :
      f x - M * R ^ j ≤ ∑ n ∈ Finset.range j, F n h := by
    have hb := (forward_bound hf hM h x).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hh).le j) hM₀)
    have ha := (le_abs_self (f x)).trans (forward_recovery f h x j)
    unfold F
    linarith only [ha, hb]
  have hs := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hFi.integrableOn
    measurableSet_ball hbound
  have hu := hs.trans (setIntegral_le_integral hFi
    (Eventually.of_forall fun h => Finset.sum_nonneg fun _ _ => abs_nonneg _))
  rw [setIntegral_const, smul_eq_mul, Measure.real, EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
    ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity),
    integral_finsetSum _ (f := F) (fun n _ => (hF n).1)] at hu
  have ht := hu.trans (Finset.sum_le_sum (s := Finset.range j) fun n _ => (hF n).2)
  rw [← Finset.sum_mul, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)] at ht
  have hin : 0 ≤ ∫ y, f y := integral_nonneg hn
  have hp := Real.pi_pos
  rw [← sub_le_iff_le_add', averageConstant, div_mul_eq_mul_div, le_div_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  nlinarith only [ht, hin]

end BoltzmannSoft.Initial
