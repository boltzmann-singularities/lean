module

public import BoltzmannBlowup.Fluid.TruncatedJets.Growth

/-!
# Polynomial interpolation for phase derivatives

§5.2, `eq:control`. Use the quadratic Taylor remainder at a scale decreasing
polynomially in the phase radius. Rapid decay at order zero and mild
polynomial growth at every higher order give rapid decay of every jet.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open BoltzmannBlowup.Fluid.Classical (jet Quadratic)
namespace BoltzmannBlowup.Fluid.TruncatedJets


/-- A derivative estimate by a finite difference and a quadratic Taylor remainder.
Both endpoints lie in the same unit ball. -/
theorem first_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Phase → E} {D : Phase →L[ℝ] E} {z : Phase} {A B r : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r) (hr' : r ≤ 1) (hq : Quadratic f D z B)
    (h : ∀ y ∈ Metric.closedBall z 1, ‖f y‖ ≤ A) : ‖D‖ ≤ 2*A/r + B*r := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun d hd => ?_
  have hs : ‖r • d‖ = r := by rw [norm_smul,Real.norm_of_nonneg hr.le,hd,mul_one]
  have hm : z + r • d ∈ Metric.closedBall z 1 := by
    rwa [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,hs]
  have hu := (norm_sub_le _ _).trans
    (add_le_add (h _ hm) (h z (Metric.mem_closedBall_self zero_le_one)))
  have hv := hq (r • d) (hs.le.trans hr')
  rw [hs] at hv
  have he := (norm_sub_le (f (z + r • d) - f z)
    (f (z + r • d) - f z - D (r • d))).trans (add_le_add hu hv)
  rw [sub_sub_cancel, map_smul, norm_smul, Real.norm_of_nonneg hr.le] at he
  refine (mul_le_mul_iff_right₀ hr).mp (he.trans_eq ?_)
  field_simp
  ring

private theorem local_power {y z : Phase} (hy : y ∈ Metric.closedBall z 1) (m : ℕ) :
    (1 + ‖y‖)^m ≤ 2^m * (1 + ‖z‖)^m := by
  rw [← mul_pow]
  rw [Metric.mem_closedBall,dist_eq_norm] at hy
  exact pow_le_pow_left₀ (by positivity) (by
    linarith only [hy,norm_nonneg z,norm_le_norm_sub_add y z]) _

private theorem local_decay {f : Phase → ℝ} {A : ℝ} (n m : ℕ)
    (ha : ∀ y : Phase, (1 + ‖y‖)^n * ‖iteratedFDeriv ℝ m f y‖ ≤ A) (z : Phase) :
    ∀ y ∈ Metric.closedBall z 1,
      ‖iteratedFDeriv ℝ m f y‖ ≤ 2^n*A/(1 + ‖z‖)^n := by
  intro y hy
  have hy' : z ∈ Metric.closedBall y 1 := by rwa [Metric.mem_closedBall,dist_comm,
    ← Metric.mem_closedBall]
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine (mul_le_mul_of_nonneg_right (local_power hy' n) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha y) (by positivity)

/-- Local Taylor bound from a polynomial estimate on the derivative two orders higher. -/
theorem polynomial_taylor {f : Phase → ℝ} {B : ℝ} (hf : ContDiff ℝ ∞ f) (hB : 0 ≤ B) (m : ℕ)
    (hb : ∀ y : Phase, ‖iteratedFDeriv ℝ (m+2) f y‖ ≤ B * (1 + ‖y‖)^(m+2)) (z : Phase) :
    Quadratic (iteratedFDeriv ℝ m f) (fderiv ℝ (iteratedFDeriv ℝ m f) z) z
      (B * 2^(m+2) * (1 + ‖z‖)^(m+2)) := by
  have hs (k : ℕ) : Differentiable ℝ (iteratedFDeriv ℝ k f) :=
    hf.differentiable_iteratedFDeriv (m := k) (by exact_mod_cast WithTop.coe_lt_top k)
  refine Quadratic.of_second (hs m) (hs (m+1)) fderiv_iteratedFDeriv (by positivity) ?_
  intro y hy
  rw [norm_fderiv_iteratedFDeriv,mul_assoc]
  exact (hb y).trans (mul_le_mul_of_nonneg_left (local_power hy _) hB)

private theorem weighted_first {A B w : ℝ} (hw : 0 < w) (d k : ℕ) :
    w^k * (2*(A/w^(d+k+k))/(w^(d+k))⁻¹ + B*w^d*(w^(d+k))⁻¹) = 2*A+B := by
  rw [pow_add w (d+k),pow_add w d]
  field_simp

/-- Propagate rapid decay from values to all derivatives using only phase smoothness
and preliminary growth bounds, with no assumption about joint derivatives. -/
theorem interpolate {U : ℝ} {F : Gas}
    (hs : ∀ t ∈ Icc 0 U, ContDiff ℝ ∞ (Function.uncurry (F t)))
    (hb : ∀ m, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 U, ∀ z : Phase,
      ‖jet m F t z‖ ≤ C * (1 + ‖z‖)^m)
    (hv : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 U, ∀ z : Phase,
      (1 + ‖z‖)^k * |F t z.1 z.2| ≤ C) (m : ℕ) :
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 U, ∀ z : Phase, (1 + ‖z‖)^k * ‖jet m F t z‖ ≤ C := by
  induction m with
  | zero =>
    intro k
    obtain ⟨C,hC,h⟩ := hv k
    refine ⟨C,hC,fun t ht z => ?_⟩
    rw [jet,norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    exact h t ht z
  | succ m ih =>
    intro k
    obtain ⟨B,hB,h⟩ := hb (m+2)
    obtain ⟨A,hA,ha⟩ := ih (m+2+k+k)
    refine ⟨2*(2^(m+2+k+k)*A)+B*2^(m+2),by positivity,fun t ht z => ?_⟩
    have hw : 0 < 1 + ‖z‖ := by positivity
    have hr : (1 + ‖z‖)^ (m+2+k) ≥ 1 := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
    have hq := polynomial_taylor (hs t ht) hB m (h t ht) z
    have he := first_bound (by positivity) (by positivity) (inv_pos.mpr (zero_lt_one.trans_le hr))
      (inv_le_one_of_one_le₀ hr) hq
      (local_decay (f := Function.uncurry (F t)) _ m (ha t ht) z)
    rw [jet, ← norm_fderiv_iteratedFDeriv]
    exact (mul_le_mul_of_nonneg_left he (pow_pos hw k).le).trans_eq
      (weighted_first hw (m+2) k)


/-- The same interpolation applied to a difference, such as an exact solution
minus its regular background. -/
theorem Growth.sub_decay {U : ℝ} {F G : Gas} (hf : Growth U F) (hg : Classical.Slab U G)
    (hv : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 U, ∀ z : Phase,
      (1 + ‖z‖)^k * |(F-G) t z.1 z.2| ≤ C) (m k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 U, ∀ z : Phase,
      (1 + ‖z‖)^k * ‖jet m (F-G) t z‖ ≤ C := by
  refine interpolate (F := F-G) (fun t ht => (hf.phase t ht).sub (hg.smooth t ht)) ?_ hv m k
  intro j
  obtain ⟨A,hA,ha⟩ := hf.growth j
  obtain ⟨B,hB,hb⟩ := hg.bound j 0
  refine ⟨A+B,add_nonneg hA hB,fun t ht z => ?_⟩
  have he := hb t ht z
  rw [pow_zero,one_mul] at he
  change ‖iteratedFDeriv ℝ j (Function.uncurry (F t) - Function.uncurry (G t)) z‖ ≤ _
  rw [iteratedFDeriv_sub_apply ((hf.phase t ht).of_le (by simp)).contDiffAt
    ((hg.smooth t ht).of_le (by simp)).contDiffAt,add_mul]
  exact (norm_sub_le ..).trans (add_le_add (ha t ht z)
    (he.trans (le_mul_of_one_le_right hB (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z))))))

end BoltzmannBlowup.Fluid.TruncatedJets
