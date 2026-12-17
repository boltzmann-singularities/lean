module

public import Landau.Singularity.MovingHessian
public import Landau.Data.MixedTrace

/-!
# The coefficient of the singular laws

Section 4.3, `eq:curv`. The coefficient is the negative limiting
second derivative in a single moving velocity direction. Uniform
convergence of the pure Z words, symmetry, and the unscaled
bounds identify the full limiting Y Hessian. The spatial point
may approach the centre independently of the time.
-/

@[expose] public section
noncomputable section

open Real Set Filter Topology

namespace Landau.Singularity

/-- The coefficient cε from the solution, without any sign convention
on the incoming error term. -/
def c (g : ℝ → Phase → ℝ) : ℝ := -mixedTrace (zz 0 0) g 0

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}
variable {α : Type*} {l : Filter α} {t : α → ℝ} {x : α → Vel}

/-- The reference diagonal component converges to −cε. -/
theorem tendsto_zz_center (hg : Controlled ε C g) :
    Tendsto (fun r => mixed (zz 0 0) 1 (g r) 0) (𝓝[<] 1) (𝓝 (-c g)) := by
  rw [c, neg_neg]
  exact (hg.mixedTrace_tendsto _ (by simp)).tendsto_at 0

/-- Quantitative O(ε) control of the coefficient by its incoming value. -/
theorem c_close (hg : Controlled ε C g) : |c g + deriv B 1| ≤ 3 * C 2 * ε := by
  have h := le_of_tendsto ((tendsto_zz_center hg).sub_const (deriv B 1)).abs
    (b := 3 * C 2 * ε) (by
      filter_upwards [eventually_preFocus] with r hr
      have h₀ := hg.crude_zero (zz 0 0) (by simp) r hr 0
      simp only [initial_zz, Prod.fst_zero, Prod.snd_zero, bracket_zero, one_rpow, mul_one,
        P_zero_left] at h₀
      exact h₀.trans (mul_le_of_le_one_right
        (mul_nonneg (mul_nonneg (by norm_num) (hg.const_pos _).le) hg.pos.le) (B_le_one le_rfl)))
  rw [show -c g - deriv B 1 = -(c g + deriv B 1) by ring, abs_neg] at h
  exact h

/-- The threshold for positivity is strictly positive. -/
theorem c_threshold_pos (hg : Controlled ε C g) : 0 < -deriv B 1 / (6 * C 2) :=
  div_pos (neg_pos.mpr (deriv_B_neg zero_lt_one)) (mul_pos (by norm_num) (hg.const_pos 2))

/-- Strict positivity at every amplitude below the numerical threshold. -/
theorem c_pos (hg : Controlled ε C g) (hε : ε ≤ -deriv B 1 / (6 * C 2)) : 0 < c g := by
  have h := (le_div_iff₀ (mul_pos (by norm_num) (hg.const_pos 2))).mp hε
  linarith only [(abs_le.mp (c_close hg)).1, h, deriv_B_neg zero_lt_one]

/-- All components of the limiting Z Hessian. -/
theorem zz_limit (hg : Controlled ε C g) (hr : RotationInvariant g) (i j : Fin 3) :
    mixedTrace (zz i j) g 0 = if i = j then -c g else 0 := by
  have h := (hg.mixedTrace_tendsto (zz i j) (by simp)).tendsto_at 0
  refine tendsto_nhds_unique h ?_
  by_cases he : i = j
  · rw [ite_eq_left he]
    refine (tendsto_zz_center hg).congr' ?_
    filter_upwards [eventually_preFocus] with r ht
    exact ((zz_scalar hg hr ht i j).trans (ite_eq_left he)).symm
  · rw [ite_eq_right he]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_preFocus] with r ht
    exact ((zz_scalar hg hr ht i j).trans (ite_eq_right he)).symm

/-- Full Y Hessian convergence for any joint approach to (time one,
space zero) at zero velocity, as in `eq:curv`. -/
theorem tendsto_Y2 (hg : Controlled ε C g) (hr : RotationInvariant g)
    (ht : Tendsto t l (𝓝[<] 1)) (hx : Tendsto x l (𝓝 0)) (i j : Fin 3) :
    Tendsto (fun a => Y2 (1 - t a) (g (t a)) i j (x a, 0)) l
      (𝓝 (if i = j then -c g else 0)) := by
  have hq : Tendsto (fun a => (x a, (0 : Vel))) l (𝓝 (0 : Phase)) :=
    hx.prodMk_nhds tendsto_const_nhds
  have h := (hg.mixedTrace_joint (zz i j) (by simp) 0).comp (ht.prodMk hq)
  rw [zz_limit hg hr] at h
  have h₁ := (tendsto_Y2_sub_zz hg ht x i j).add h
  simpa only [Function.comp_apply, zero_add, sub_add_cancel] using h₁

end Landau.Singularity
