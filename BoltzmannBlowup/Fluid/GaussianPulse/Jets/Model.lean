module

public import BoltzmannBlowup.Fluid.GaussianPulse.Jets.Smooth

/-!
# Uniform bounds for local models of the Gaussian factors

In the estimate after `eq:data` (3.6), take a small affine increment
at the scale of each phase point. The ratios to the base values of the
Gaussian and the algebraic weights are smooth functions of bounded
parameters and of this increment. The lemma `model_bound` passes the
compact estimate to derivatives of the original factors.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.GaussianPulse.Jets

open Pulse Lift

/-- A smooth extension of the inverse twelfth power from a neighbourhood
of one, defined and positive on the entire real line. -/
def inverse12 (x : ℝ) : ℝ :=
  ((x + Real.smoothTransition (2-4*x) * (1-x))^12)⁻¹

/-- Smoothness of the auxiliary extension. -/
theorem inverse12_smooth : ContDiff ℝ ∞ inverse12 := by
  have hs : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (2-4*x)) :=
    Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => 2-4*x))
  have hp (x : ℝ) : 0 < x + Real.smoothTransition (2-4*x) * (1-x) := by
    rcases le_total x (1/4) with h|h
    · rw [Real.smoothTransition.one_of_one_le (by linarith)]
      linarith
    rcases le_total x (1/2) with k|k
    · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg
        (Real.smoothTransition.nonneg _) (by linarith))
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
      linarith
  exact ((contDiff_id.add (hs.mul (contDiff_const.sub contDiff_id))).pow 12).inv
    (fun x => (pow_pos (hp x) 12).ne')

/-- Near a point where the denominator is one, the extension agrees
with the genuine inverse twelfth power. -/
theorem inverse12_eventually {g : Phase → ℝ} (hg : Continuous g) (h : g 0 = 1) :
    ∀ᶠ q in 𝓝 0, inverse12 (g q) = ((g q)^12)⁻¹ := by
  filter_upwards [(hg.tendsto 0).eventually (lt_mem_nhds
    (show 1/2 < g 0 by rw [h]; norm_num))] with q hq
  change 1/2 < g q at hq
  rw [inverse12,Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul,add_zero]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A uniform derivative estimate from one smooth local model on a
bounded parameter set. Only the germ in the increment matters. -/
theorem model_bound {G : E × Phase → ℝ} (hG : ContDiff ℝ ∞ G) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ p : E, ‖p‖ ≤ 4 → ∀ f : Phase → ℝ, ∀ B : ℝ, 0 ≤ B →
      (f =ᶠ[𝓝 0] fun q => B * G (p,q)) → ∀ i ≤ m, ‖iteratedFDeriv ℝ i f 0‖ ≤ C*B := by
  obtain ⟨C,hC,hc⟩ := jet_ball hG m 4
  let L := ContinuousLinearMap.inr ℝ E Phase
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
    change ‖((0:E),a)‖ ≤ _
    rw [Prod.norm_def,norm_zero,one_mul]
    exact max_le (norm_nonneg _) le_rfl
  refine ⟨C,hC,fun p hp f B hB he i hi => ?_⟩
  have hu : ‖(p,(0:Phase))‖ ≤ 4 := by rw [Prod.norm_def,norm_zero]; exact max_le hp (by norm_num)
  have hh : ContDiff ℝ ∞ (fun q : Phase => G (p,q)) :=
    hG.comp (contDiff_const.prodMk contDiff_id)
  have hb := jet_affine hG L (p,0) i
  have ha : (fun q : Phase => G ((p,0)+L q)) = fun q => G (p,q) := by
    funext q
    congr 1
    apply Prod.ext <;> simp [L]
  rw [ha] at hb
  rw [(he.iteratedFDeriv ℝ i).eq_of_nhds,jet_mul_const hh hB,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hb.trans ((mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hL)).trans (hc _ hu i hi))) hB

end BoltzmannBlowup.Fluid.GaussianPulse.Jets
