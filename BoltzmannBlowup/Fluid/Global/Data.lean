module

public import BoltzmannBlowup.Fluid.Global.Basic
public import BoltzmannBlowup.Fluid.Capped.Spatial
public import BoltzmannBlowup.Fluid.Moments.Logarithm

/-!
# Restart data with a compact perturbation of equilibrium

Remark 4 (`sec:conclude`). We can approach any continuous, strictly
positive gas of finite relative entropy by data
that agree with it on larger and larger phase balls. The supporting
line inequality for the entropy ensures the approximations never cost
more entropy than the original datum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

namespace Global

open Moments

/-- Regularity and positivity of the trace used for restarting the evolution. -/
structure Restart (f : Vel → Vel → ℝ) : Prop where
  /-- Joint continuity in the phase variables. -/
  continuous : Continuous (Function.uncurry f)
  /-- Strict positivity at every phase point. -/
  positive : ∀ x v, 0 < f x v
  /-- Finite entropy relative to the Maxwellian. -/
  integrable : Integrable (fun z : Phase => entropyTerm z.2 (f z.1 z.2)) (volume.prod volume)

variable {f g : Vel → Vel → ℝ} {R : ℝ}

/-- A continuous positive gas identical to equilibrium outside a ball
dominates a multiple of equilibrium. The multiple may depend on the ball. -/
theorem lower_of_compact (hg : Continuous (Function.uncurry g)) (hp : ∀ x v, 0 < g x v)
    (hr : ∀ z : Phase, R ≤ ‖z‖ → g z.1 z.2 = M z.2) :
    ∃ c > (0:ℝ), ∀ x v, c * M v ≤ g x v := by
  have h : Continuous (fun z : Phase => M z.2 / Function.uncurry g z) :=
    (continuous_M.comp continuous_snd).div hg fun z => (hp z.1 z.2).ne'
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Phase) R).bddAbove_image h.continuousOn
  have hc : 0 < max 1 C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨_, inv_pos.mpr hc, fun x v => ?_⟩
  rw [inv_mul_le_iff₀ hc, ← div_le_iff₀ (hp x v)]
  by_cases hx : R ≤ ‖(x,v)‖
  · rw [show g x v = M v from hr (x,v) hx, div_self (M_pos v).ne']
    exact le_max_left _ _
  refine le_trans (hC ⟨(x,v), ?_, rfl⟩) (le_max_right _ _)
  simpa using (not_le.mp hx).le

private theorem maxwell_decay : ∃ D : ℝ, ∀ v, bracket v ^ 12 * M v ≤ D := by
  obtain ⟨q,hq⟩ := schwartz_M
  have h (v : Vel) := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (12,0)) le_rfl le_rfl q v
  simp only [norm_iteratedFDeriv_zero,hq,Real.norm_eq_abs,abs_of_pos (M_pos _)] at h
  exact ⟨_,fun v => (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (bracket_pos _).le
    (BoltzmannBlowup.Regular.bracket_le_norm _) 12) (M_pos v).le).trans (h v)⟩

private theorem decay_of_compact (hg : Continuous (Function.uncurry g))
    (hr : ∀ z : Phase, R ≤ ‖z‖ → g z.1 z.2 = M z.2) :
    ∃ B > (0:ℝ), ∀ x v, g x v ≤ B * bracket v ^ (-(12:ℝ)) := by
  obtain ⟨D,hD⟩ := maxwell_decay
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Phase) R).bddAbove_image
    ((((bracket_contDiff.continuous.comp continuous_snd).pow 12).mul hg).continuousOn)
  refine ⟨max 1 (max C D),lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun x v => ?_⟩
  have hp := bracket_pos v
  rw [Real.rpow_neg hp.le,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  rw [show bracket v ^ (12:ℝ) = bracket v ^ (12:ℕ) by norm_num]
  refine le_trans ?_ (le_max_right 1 (max C D))
  by_cases hx : R ≤ ‖(x,v)‖
  · rw [hr (x,v) hx]
    exact (hD _).trans (le_max_right _ _)
  exact le_trans (hC ⟨(x,v),by simpa only [Metric.mem_closedBall,dist_zero_right]
    using (lt_of_not_ge hx).le,rfl⟩) (le_max_left _ _)


private theorem reduce_entropy {v : Vel} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : M v ≤ b ∧ b ≤ a ∨ a ≤ b ∧ b ≤ M v) :
    entropyTerm v b ≤ entropyTerm v a := by
  apply sub_nonpos.mp
  refine (entropy_support v hb ha).trans ?_
  rcases h with ⟨hm,hb'⟩ | ⟨ha',hm⟩
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb')
      (Real.log_nonneg ((one_le_div (M_pos v)).mpr hm))
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha')
      (Real.log_nonpos (div_pos hb (M_pos v)).le ((div_le_one (M_pos v)).mpr hm))

/-- Cut the fluctuation off over a unit transition layer in phase space. -/
def trimmed (f : Vel → Vel → ℝ) (R : ℝ) (x v : Vel) :=
  M v + min 1 (max 0 (R+1-‖(x,v)‖)) * (f x v - M v)

/-- Agreement on the inner phase ball. -/
theorem trimmed_inside {x v : Vel} (hf : ‖x‖ ≤ R) (hg : ‖v‖ ≤ R) :
    trimmed f R x v = f x v := by
  have hx : 1 ≤ R+1-‖(x,v)‖ := by rw [Prod.norm_def]; linarith only [max_le hf hg]
  rw [trimmed,min_eq_left (hx.trans (le_max_right _ _)),one_mul,add_sub_cancel]

/-- Agreement with equilibrium outside the larger ball. -/
theorem trimmed_outside (z : Phase) (hz : R+1 ≤ ‖z‖) :
    trimmed f R z.1 z.2 = M z.2 := by
  rw [trimmed,Prod.mk.eta,max_eq_left (sub_nonpos.mpr hz),
    min_eq_right zero_le_one,zero_mul,add_zero]

private theorem trimmed_between (f : Vel → Vel → ℝ) (R : ℝ) (x v : Vel) :
    M v ≤ trimmed f R x v ∧ trimmed f R x v ≤ f x v ∨
    f x v ≤ trimmed f R x v ∧ trimmed f R x v ≤ M v := by
  let q := min 1 (max 0 (R+1-‖(x,v)‖))
  have hq : 0 ≤ q := le_min zero_le_one (le_max_left _ _)
  have h : q ≤ 1 := min_le_left _ _
  change _ ≤ M v + q * (f x v - M v) ∧ M v + q * (f x v - M v) ≤ _ ∨
    _ ≤ M v + q * (f x v - M v) ∧ M v + q * (f x v - M v) ≤ _
  rcases le_total (M v) (f x v) with hl|hl
  · exact .inl ⟨le_add_of_nonneg_right (mul_nonneg hq (sub_nonneg.mpr hl)),
      by linarith only [mul_le_of_le_one_left (sub_nonneg.mpr hl) h]⟩
  exact .inr ⟨by linarith only [mul_le_of_le_one_left (sub_nonneg.mpr hl) h],
    add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hq (sub_nonpos.mpr hl))⟩



/-- A compactly perturbed equilibrium suitable for the capped equation. -/
theorem Restart.trimmed_data (h : Restart f) (R : ℝ) :
    Capped.Data (trimmed f R) ∧ Capped.Spatial (trimmed f R) := by
  have hc : Continuous (Function.uncurry (trimmed f R)) := by
    have hf := h.continuous
    have hm := continuous_M
    change Continuous (fun z : Phase => M z.2 + min 1 (max 0 (R+1-‖z‖)) *
      (Function.uncurry f z - M z.2))
    fun_prop
  have hd : Capped.Data (trimmed f R) := by
    refine ⟨hc,decay_of_compact hc (trimmed_outside (R := R)),
      lower_of_compact hc ?_ (trimmed_outside (R := R))⟩
    intro x v
    rcases trimmed_between f R x v with h₁ | h₁
    · exact (M_pos v).trans_le h₁.1
    exact (h.positive x v).trans_le h₁.1
  exact ⟨hd,hd.spatial (R := R+1) fun x v hx =>
    trimmed_outside (x,v) (hx.trans (le_max_left _ _))⟩


/-- The compact approximation cannot raise the initial relative entropy. -/
theorem Restart.trimmed_entropy (h : Restart f) (R : ℝ) :
    entropy (trimmed f R) ≤ entropy f := by
  obtain ⟨hd,_⟩ := h.trimmed_data R
  obtain ⟨c,hc,hl⟩ := hd.lower
  have hv (x v : Vel) := (mul_pos hc (M_pos v)).trans_le (hl x v)
  have he (z : Phase) : entropyTerm z.2 (trimmed f R z.1 z.2) ≤
      entropyTerm z.2 (f z.1 z.2) :=
    reduce_entropy (h.positive _ _) (hv _ _) (trimmed_between _ _ _ _)
  refine integral_mono (h.integrable.mono' ?_ ?_) h.integrable he
  · change AEStronglyMeasurable (fun z : Phase =>
      entropyTerm z.2 (Function.uncurry (trimmed f R) z)) _
    have hg := hd.continuous.measurable
    have hm := continuous_M.measurable
    unfold entropyTerm
    exact Measurable.aestronglyMeasurable (by fun_prop)
  exact .of_forall fun z => by
    rw [Real.norm_of_nonneg (entropyTerm_nonneg _ (hv _ _))]
    exact he z

end Global

end BoltzmannBlowup.Fluid
