module

public import BoltzmannBlowup.Fluid.PacketJets.Generator

/-!
# Local coordinates adapted to the two packet estimates

For `eq:liftdecay` (3.2) apply translations before joint linear changes.
In these coordinates, varying one parameter block at a time always
gives either pure ordinary or pure joint derivatives. Near the origin
the inverse change of parameters is smooth and independent of the phase
point. Hence `pull_bound` transfers finite derivative bounds back to
the affine perturbation used for products of generators.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.PacketJets

/-- First translate, then perform the same linear change on both variables. -/
def move (p : Phase) (q : Param) : Phase := diagonal (1 + q.1) (p + q.2)

/-- Polynomial dependence on the parameters. -/
theorem move_smooth (p : Phase) : ContDiff ℝ ∞ (move p) := by
  unfold move diagonal
  fun_prop

/-- A small perturbation of the identity is invertible. -/
theorem change_unit {M : LinearPart} (hM : ‖M‖ ≤ 1/2) : IsUnit (1+M) := by
  have h : ‖-M‖ < 1 := by rw [norm_neg]; linarith
  simpa only [sub_neg_eq_add] using IsUnit.one_sub_of_norm_lt_one h

/-- The inverse has norm at most two on the parameter ball. -/
theorem change_lower {M : LinearPart} (hM : ‖M‖ ≤ 1/2) (v : Vel) :
    ‖v‖ ≤ 2 * ‖(1+M) v‖ := by
  have h := norm_sub_le (v + M v) (M v)
  rw [add_sub_cancel_right] at h
  rw [add_apply,one_apply_eq_self]
  linarith only [h,(M.le_opNorm v).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))]

/-- A uniform operator bound for the inverse linear change. -/
theorem change_inverse {M : LinearPart} (hM : ‖M‖ ≤ 1/2) :
    ‖Ring.inverse (1+M)‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  have h := change_lower hM (Ring.inverse (1+M) v)
  rwa [← mul_apply_eq_comp,Ring.mul_inverse_cancel _ (change_unit hM),
    one_apply_eq_self] at h

/-- Change of parameter from the affine perturbation to translation first. -/
def adjust (q : Param) : Param := (q.1,diagonal (Ring.inverse (1 + q.1)) q.2)

/-- The new coordinates fix the origin. -/
theorem adjust_zero : adjust 0 = 0 := by
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> simp [adjust,diagonal]

/-- Smoothness on the open parameter ball follows from smooth inversion
at units in the Banach algebra of linear endomorphisms. -/
theorem adjust_smooth : ContDiffOn ℝ ∞ adjust {q | ‖q‖ < 1/2} := by
  intro q hq
  have hu := change_unit ((norm_fst_le q).trans (le_of_lt hq))
  have hi : ContDiffAt ℝ ∞ Ring.inverse (1+q.1) := by
    simpa only [hu.unit_spec] using contDiffAt_ringInverse ℝ (n := ∞) hu.unit
  have ha : ContDiffAt ℝ ∞ (fun a : Param => Ring.inverse (1+a.1)) q :=
    hi.comp q (contDiff_const.add contDiff_fst).contDiffAt
  refine ContDiffAt.contDiffWithinAt ?_
  exact contDiff_fst.contDiffAt.prodMk
    ((ha.clm_apply (contDiff_fst.comp contDiff_snd).contDiffAt).prodMk
      (ha.clm_apply (contDiff_snd.comp contDiff_snd).contDiffAt))

/-- The affine perturbation is recovered exactly by a change independent of p. -/
theorem move_adjust (p : Phase) {q : Param} (hq : ‖q‖ ≤ 1/2) :
    move p (adjust q) = p + variation p q := by
  have hu := change_unit ((norm_fst_le q).trans hq)
  have hi (v : Vel) : (1+q.1) (Ring.inverse (1+q.1) v) = v := by
    rw [← mul_apply_eq_comp,Ring.mul_inverse_cancel _ hu,
      one_apply_eq_self]
  apply Prod.ext <;>
    simp only [move,adjust,diagonal,Prod.fst_add,Prod.snd_add,map_add,hi,variation_apply] <;>
    simp only [add_apply,one_apply_eq_self,add_assoc]

/-- Transfer a bound through order m back to the original parameters,
with a fixed constant independent of the phase point and function. -/
theorem pull_bound (m : ℕ) :
    ∃ C > (0:ℝ), ∀ f : Phase → ℝ, ContDiff ℝ ∞ f → ∀ p B, 0 ≤ B →
      Through (f ∘ move p) 0 m B → ‖iteratedFDeriv ℝ m (pull f p) 0‖ ≤ C * B := by
  let s := {q : Param | ‖q‖ < 1/2}
  have hs : IsOpen s := isOpen_lt continuous_norm continuous_const
  have hz : (0 : Param) ∈ s := by simp [s]
  obtain ⟨D,hD,hd⟩ := common (fun i => ‖iteratedFDeriv ℝ i adjust 0‖) m
  refine ⟨(m.factorial:ℝ) * (1+D)^m,by positivity,fun f hf p B _ hb => ?_⟩
  have he : pull f p =ᶠ[𝓝 0] (f ∘ move p) ∘ adjust := by
    filter_upwards [hs.mem_nhds hz] with q hq
    exact congrArg f (move_adjust p (le_of_lt hq)).symm
  rw [(he.iteratedFDeriv ℝ m).eq_of_nhds,← iteratedFDerivWithin_of_isOpen m hs hz,
    mul_right_comm]
  refine norm_iteratedFDerivWithin_comp_le (hf.comp (move_smooth p)).contDiffOn
    adjust_smooth (by simp) uniqueDiffOn_univ hs.uniqueDiffOn (fun _ _ => mem_univ _) hz
    ?_ ?_
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i isOpen_univ (mem_univ _),adjust_zero]
    exact hb i hi
  · intro i hi him
    rw [iteratedFDerivWithin_of_isOpen i hs hz]
    have h := pow_le_pow_right₀ (le_add_of_nonneg_right hD.le : 1 ≤ 1+D) hi
    rw [pow_one] at h
    exact (hd i him).trans ((le_add_of_nonneg_left zero_le_one).trans h)

end BoltzmannBlowup.Fluid.PacketJets
