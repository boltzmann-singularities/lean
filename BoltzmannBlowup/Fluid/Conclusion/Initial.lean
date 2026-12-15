module

public import BoltzmannBlowup.Fluid.Regular.Through
public import BoltzmannBlowup.Fluid.Mild.Basic
public import BoltzmannBlowup.Fluid.Gain.Weights

/-!
# Regularity of the compensated datum

For `eq:datum`, the smooth regular part has global velocity decay.
The initial pulse is locally supported in velocity, so all derivatives
have rapid decay on a fixed spatial ball. Uniform boundedness through
order three uses the separate packet estimates in `eq:data`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid

open BoltzmannBlowup.Fluid.Regular

variable {ε T U δ B c a : ℝ} {b : Bool} {u : Field} {G : ℝ → Gas} {H F : Gas}

/-- The local velocity support at time zero controls phase derivatives of every order. -/
theorem Pulse.Output.rapid (h : Pulse.Output ε T u b δ H) (hT : 0 < T)
    (m k : ℕ) (R : ℝ) : ∃ C : ℝ, ∀ x v : Vel, ‖x‖ ≤ R →
      bracket v ^ k * ‖iteratedFDeriv ℝ m (Function.uncurry (H 0)) (x,v)‖ ≤ C := by
  obtain ⟨L,hL⟩ := h.velocity_support _ hT (R+1)
  let j (z : Phase) := iteratedFDeriv ℝ m (Function.uncurry (H 0)) z
  have hd : Continuous j := (h.smooth 0).continuous_iteratedFDeriv (by simp : (m:ℕ∞ω) ≤ ∞)
  have hb : Continuous (fun z : Phase => bracket z.2 ^ k * ‖j z‖) :=
    ((bracket_contDiff.continuous.comp continuous_snd).pow k).mul hd.norm
  obtain ⟨D,hD⟩ := ((isCompact_closedBall (0:Vel) R).prod
    (isCompact_closedBall (0:Vel) L)).bddAbove_image hb.continuousOn
  refine ⟨max D 0,fun x v hx => ?_⟩
  by_cases hv : ‖v‖ ≤ L
  · refine le_trans (hD ⟨(x,v),⟨?_,?_⟩,rfl⟩) (le_max_left _ _)
    · simpa only [Metric.mem_closedBall,dist_zero_right] using hx
    · simpa only [Metric.mem_closedBall,dist_zero_right] using hv
  have hn : Function.uncurry (H 0) =ᶠ[𝓝 (x,v)] (0 : Phase → ℝ) := by
    filter_upwards [(continuous_fst.norm.continuousAt (x := (x,v))).eventually
      (gt_mem_nhds (show ‖x‖ < R + 1 by linarith)),
      (continuous_snd.norm.continuousAt (x := (x,v))).eventually (lt_mem_nhds (lt_of_not_ge hv))]
      with z hz hv'
    exact hL _ _ (le_of_lt hz) (le_of_lt hv')
  rw [(hn.iteratedFDeriv ℝ m).eq_of_nhds,iteratedFDeriv_zero,Pi.zero_apply,norm_zero,mul_zero]
  exact le_max_right _ _


/-- Every singular perturbation has smooth positive initial data satisfying the decay bounds. -/
theorem perturbed_initial (hT : 0 < T) (hU : T ≤ U)
    (h : RegularFamily ε U G) (ha : a ∈ parameters ε)
    (hp : Pulse.Output ε T u b δ H)
    (hf : Mild.Perturbation ε T U B c δ b (G a) H F) : Initial F := by
  have hg := h.initial (hT.le.trans hU) ha
  let q := Real.exp (T / ε^2)
  have he : Function.uncurry (F 0) = Function.uncurry (G a 0) + q • Function.uncurry (H 0) :=
    funext fun z => hf.initial z.1 z.2
  have hd : ContDiff ℝ ∞ (q • Function.uncurry (H 0)) := (hp.smooth 0).const_smul q
  have hj (m : ℕ) (z : Phase) :
      ‖iteratedFDeriv ℝ m (Function.uncurry (F 0)) z‖ ≤
        ‖iteratedFDeriv ℝ m (Function.uncurry (G a 0)) z‖ +
        ‖q‖ * ‖iteratedFDeriv ℝ m (Function.uncurry (H 0)) z‖ := by
    rw [he,iteratedFDeriv_add_apply (hg.smooth.of_le (by simp)).contDiffAt
      (hd.of_le (by simp)).contDiffAt,iteratedFDeriv_const_smul_apply
      ((hp.smooth 0).of_le (by simp)).contDiffAt,← norm_smul]
    exact norm_add_le _ _
  refine ⟨hf.positive _ ⟨le_rfl,hT.le.trans hU⟩,by rw [he]; exact hg.smooth.add hd,?_,?_⟩
  · intro m hm
    obtain ⟨D,hD⟩ := hg.bounded m hm
    obtain ⟨E,_,hE⟩ := hp.bounded_three m hm
    exact ⟨D+‖q‖*E,fun z => (hj m z).trans
      (add_le_add (hD z) (mul_le_mul_of_nonneg_left (hE z) (norm_nonneg _)))⟩
  · intro m k R
    obtain ⟨D,hD⟩ := hg.rapid m k R
    obtain ⟨E,hE⟩ := hp.rapid hT m k R
    refine ⟨D+‖q‖*E,fun x v hx => ?_⟩
    refine (mul_le_mul_of_nonneg_left (hj m (x,v)) (pow_nonneg (bracket_pos v).le k)).trans ?_
    rw [mul_add,mul_left_comm _ ‖q‖]
    exact add_le_add (hD x v hx) (mul_le_mul_of_nonneg_left (hE x v hx) (norm_nonneg _))

end BoltzmannBlowup.Fluid
