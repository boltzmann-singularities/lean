module

public import BoltzmannBlowup.Fluid.LerayEntropy.Center

/-!
# Renormalized source at one collision

For Remark 4 in `sec:conclude` the linear source is the collision
rate paired with a product of square roots of the Maxwellian.
The remainder contains only quadratic terms controlled by the entropy
and the production, with a small coefficient.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy.Leading

open Energy Expansion Averaging

/-- The first particle's source factor absorbs its square root density. -/
def absorbed (v : Vel) (a : ℝ) := gamma (a/M v) * Real.sqrt a

/-- The absorbed factor has Gaussian decay uniformly in the gas. -/
theorem absorbed_bound {a : ℝ} (ha : 0 ≤ a) (v : Vel) :
    |absorbed v a| ≤ 2 * sqrtM v := by
  have h := gamma_root _ (ratio_nonneg a v)
  rw [ratio_square ha,← mul_div_assoc,abs_div,abs_of_pos (sqrtM_pos _)] at h
  exact (div_le_iff₀ (sqrtM_pos _)).mp h

/-- Lipschitz estimate of the absorbed factor at the background Maxwellian. -/
theorem absorbed_error {a : ℝ} (ha : 0 ≤ a) (v : Vel) :
    |absorbed v a - sqrtM v| ≤ 4 * |Real.sqrt a - sqrtM v| := by
  have h := gamma_error _ (ratio_nonneg a v)
  have hs := (sqrtM_pos v).ne'
  rw [ratio_square ha,← mul_div_assoc,div_sub_one hs,div_sub_one hs,
    abs_div,abs_div,← mul_div_assoc] at h
  exact (div_le_div_iff_of_pos_right (abs_pos.mpr hs)).mp h

/-- Renormalized source before evaluating the partner and direction integrals. -/
def pairSource (ε : ℝ) (F : Gas) (t : ℝ) (x : Vel) (p : Pair) :=
  gamma (F t x p.1/M p.1) *
    ((QplusTerm (F t x) (F t x) p.1 p.2 - F t x p.1 * F t x p.2.1)/ε^2)

/-- Leading test factor in the same variables. -/
def pairLinear (r : Pair → ℝ) (p : Pair) := 2 * r p * (sqrtM p.1 * sqrtM p.2.1)

variable {ε t : ℝ} {F : Gas} {x : Vel} {p : Pair}

/-- Quadratic expansion of the gain minus the loss. -/
theorem pair_expand (hε : 0 < ε) (hv : 0 ≤ F t x p.1) (hw : 0 ≤ F t x p.2.1)
    (hp : 0 ≤ QplusTerm (F t x) (F t x) p.1 p.2) :
    pairSource ε F t x p =
      gamma (F t x p.1/M p.1) * (ε^2 * rate ε F t x p ^ 2) +
      2 * rate ε F t x p * (absorbed p.1 (F t x p.1) * Real.sqrt (F t x p.2.1)) := by
  have he {A a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 ≤ A) (γ : ℝ) :
      γ * ((A - a*b)/ε^2) =
        γ * (ε^2 * ((Real.sqrt A - Real.sqrt (a*b))/ε^2)^2) +
        2 * ((Real.sqrt A - Real.sqrt (a*b))/ε^2) * (γ * Real.sqrt a * Real.sqrt b) := by
    rw [mul_assoc γ,← Real.sqrt_mul ha]
    field_simp
    ring_nf
    simp only [Real.sq_sqrt hA,Real.sq_sqrt (mul_nonneg ha hb)]
    ring
  exact he hv hw hp _

private theorem abs_aux {a s r A B : ℝ} (ha : |a| ≤ A) (hs : |s| ≤ B) :
    |2*r*(a*s)| ≤ 2*|r| * (A*B) := by
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul ha hs (abs_nonneg _) ((abs_nonneg _).trans ha))
    (by positivity)

private theorem root_distance (hε : 0 < ε) (F : Gas) (t : ℝ) (x v : Vel) :
    |Real.sqrt (F t x v) - sqrtM v| = ε * |fluct ε F t x v| := by
  rw [fluct,abs_div,abs_of_pos hε,mul_div_cancel₀ _ hε.ne']

private theorem first_error (hε : 0 < ε) (hv : 0 ≤ F t x p.1) (r : ℝ) :
    |2*r*(absorbed p.1 (F t x p.1) * (Real.sqrt (F t x p.2.1) - sqrtM p.2.1))| ≤
      2 * ε * (r^2 + M p.1 * fluct ε F t x p.2.1 ^ 2) := by
  refine (abs_aux (r := r) (absorbed_bound hv p.1)
    (root_distance hε F t x p.2.1).le).trans ?_
  have h := sq_nonneg (|r| - sqrtM p.1 * |fluct ε F t x p.2.1|)
  rw [sub_sq,sq_abs,mul_pow,sq_abs,sqrtM_sq] at h
  nlinarith only [mul_nonneg hε.le h]

private theorem second_error (hε : 0 < ε) (hv : 0 ≤ F t x p.1) (r : ℝ) :
    |2*r*((absorbed p.1 (F t x p.1) - sqrtM p.1) * sqrtM p.2.1)| ≤
      4 * ε * (r^2 + M p.2.1 * fluct ε F t x p.1 ^ 2) := by
  have ht := absorbed_error hv p.1
  rw [root_distance hε] at ht
  refine (abs_aux (r := r) ht (abs_of_pos (sqrtM_pos p.2.1)).le).trans ?_
  have h := sq_nonneg (|r| - sqrtM p.2.1 * |fluct ε F t x p.1|)
  rw [sub_sq,sq_abs,mul_pow,sq_abs,sqrtM_sq] at h
  nlinarith only [mul_nonneg hε.le h]

/-- Integrable pointwise control of the error in the linearized source. -/
def errorCost (ε : ℝ) (h : Vel → ℝ) (r : Pair → ℝ) (p : Pair) :=
  ε * ((4*ε+6) * r p ^ 2 +
    2 * (M p.1 * h p.2.1 ^ 2) + 4 * (h p.1 ^ 2 * M p.2.1))

/-- Entropy and production suffice to control the source error. -/
theorem pair_error (hε : 0 < ε) (hv : 0 ≤ F t x p.1) (hw : 0 ≤ F t x p.2.1)
    (hp : 0 ≤ QplusTerm (F t x) (F t x) p.1 p.2) :
    |pairSource ε F t x p - pairLinear (rate ε F t x) p| ≤
      errorCost ε (fluct ε F t x) (rate ε F t x) p := by
  let r := rate ε F t x p
  let a := gamma (F t x p.1/M p.1) * (ε^2 * r^2)
  let b := 2*r*(absorbed p.1 (F t x p.1) * (Real.sqrt (F t x p.2.1) - sqrtM p.2.1))
  let c := 2*r*((absorbed p.1 (F t x p.1) - sqrtM p.1) * sqrtM p.2.1)
  have ha : |a| ≤ 4 * (ε^2 * r^2) := by
    have hh := gamma_bound (Real.sqrt (F t x p.1)/sqrtM p.1)
    rw [ratio_square hv] at hh
    unfold a
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ε^2*r^2)]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  have he : pairSource ε F t x p - pairLinear (rate ε F t x) p = a+b+c := by
    rw [pair_expand hε hv hw hp]
    unfold a b c r pairLinear
    ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add ha (first_error (p := p) hε hv r))
    (second_error (p := p) hε hv r)).trans_eq ?_
  unfold errorCost r
  ring

end BoltzmannBlowup.Fluid.LerayEntropy.Leading
