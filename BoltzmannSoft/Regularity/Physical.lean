module

public import BoltzmannSoft.Regularity.ExactProduct
public import BoltzmannSoft.Regularity.Smooth

/-!
# Phase derivative bounds in physical coordinates

For §2.4, before and after `eq:product` (2.8), `free_phase_bound_uniform`
gives the estimate for free transport. The solution and its full collision
operator obey the same order-j bounds by `PreFocus.solution_phase_bound`
and `PreFocus.collision_phase_bound`. We use the operator norm of the Fréchet
derivative to include all mixed partial derivatives with one constant.
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

namespace BoltzmannSoft.Regular

variable {k : Kernel} {d T t : ℝ} {f : Gas}

/-- At fixed time the inverse free-transport shear is a linear map. -/
def backward (t : ℝ) : Phase →L[ℝ] Phase :=
  (ContinuousLinearMap.fst ℝ Vel Vel - t • ContinuousLinearMap.snd ℝ Vel Vel).prod
    (ContinuousLinearMap.snd ℝ Vel Vel)

/-- The shear sends a phase point to its initial position and velocity. -/
theorem backward_apply (t : ℝ) (z : Phase) : backward t z = (z.1 - t • z.2,z.2) := rfl

/-- The shear is uniformly bounded up to time one. -/
theorem backward_norm (ht : t ∈ Icc (0 : ℝ) 1) : ‖backward t‖ ≤ 2 := by
  refine (backward t).opNorm_le_bound (by norm_num) fun z => ?_
  rw [backward_apply, Prod.norm_def]
  apply max_le
  · refine (norm_sub_le z.1 (t • z.2)).trans ?_
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    linarith only [norm_fst_le z,norm_snd_le z,mul_le_of_le_one_left (norm_nonneg z.2) ht.2]
  · exact (norm_snd_le z).trans (by linarith only [norm_nonneg z])

/-- Each phase derivative costs a factor at most two when returning
to the physical coordinates. -/
theorem iteratedFDeriv_backward {G : Phase → ℝ} (hG : ContDiff ℝ ∞ G)
    (ht : t ∈ Icc (0 : ℝ) 1) (j : ℕ) (z : Phase) :
    ‖iteratedFDeriv ℝ j (G ∘ backward t) z‖ ≤
      ‖iteratedFDeriv ℝ j G (backward t z)‖ * 2 ^ j := by
  rw [(backward t).iteratedFDeriv_comp_right hG _ (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (backward_norm ht) j)
    (norm_nonneg _)

/-- All derivatives of the free solution satisfy the weight in (2.8),
uniformly in the amplitude and soft exponent. -/
theorem free_phase_bound_uniform (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Kernel, ∀ d : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (fun w : Phase => free k d t w.1 w.2) z‖ ≤
        C * |d| * paperWeight k j t z.1 z.2 := by
  obtain ⟨C,hC,h⟩ := datum_op_norm_uniform j
  refine ⟨C * 2 ^ j,by positivity,fun k d t ht z =>
    (iteratedFDeriv_backward (datum_smooth k d) ht j z).trans ?_⟩
  have hz : Z k j 1 (backward t z) ≤ paperWeight k j t z.1 z.2 := by
    change Z k j 1 (backward t z) ≤ Z k j (1/2) (backward t z)
    unfold Z
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (orderWeight_pos ..).le
    linarith only [sq_nonneg ‖Y (backward t z)‖]
  have hh := (h k d (backward t z)).trans (mul_le_mul_of_nonneg_left hz (by positivity))
  exact (mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 2 ^ j)).trans_eq (by ring)

private theorem physical_bound {G : Field} (hG : PhaseBounds k G T 0)
    (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (G t ∘ backward t) z‖ ≤ C * paperWeight k j t z.1 z.2 := by
  obtain ⟨C,hC,h⟩ := hG.frechet_bound j
  refine ⟨C * 2 ^ j,by positivity,fun t ht z => ?_⟩
  refine (iteratedFDeriv_backward (hG.contDiff ht) ⟨ht.1,ht.2.trans hT.le⟩ j z).trans ?_
  refine (mul_le_mul_of_nonneg_right (h t ht (backward t z)) (by positivity :
    (0:ℝ) ≤ 2 ^ j)).trans_eq ?_
  rw [backward_apply,paperWeight]
  ring

/-- All phase derivatives of the solution satisfy the sharp bound of §2.4. -/
theorem PreFocus.solution_phase_bound (hf : PreFocus k d f) (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (fun w : Phase => f t w.1 w.2) z‖ ≤
        C * paperWeight k j t z.1 z.2 := by
  have hb : PhaseBounds k (moving f) T 0 := by
    simpa only [PhaseBounds,zero_add] using phase_difference_bound hf hT
  simpa only [Function.comp_def,moving,backward_apply,sub_add_cancel] using physical_bound hb hT j

/-- Bounded mixed differences of the collision term, obtained from the
estimates for the solution with the regularisation parameter set to zero. -/
theorem PreFocus.collision_phase_bounds (hf : PreFocus k d f) (hT : T < 1) :
    PhaseBounds k (collision k (moving f)) T 0 := by
  intro j
  rw [zero_add]
  obtain ⟨B,hB,hb⟩ := lower_estimate (n := j) (le_refl (1/2 : ℝ)) (by norm_num)
    (fun i _ => good_all hf hT i)
  obtain ⟨D,hD,hd⟩ := phase_difference_bound hf hT j
  obtain ⟨C,hC,hc⟩ := collision_estimate hf hT (le_refl (1/2 : ℝ)) j hB
  refine ⟨C * (D+B),by positivity,fun t ht => ?_⟩
  have he : Estimate k (moving f) j (1/2) 0 D t := by
    simpa only [Estimate,add_zero] using hd t ht
  simpa only [add_zero] using hc t ht (hb t ht) 0 D le_rfl hD he

/-- The same physical phase estimate holds for the full right-hand
side of the Boltzmann equation. -/
theorem PreFocus.collision_phase_bound (hf : PreFocus k d f) (hT : T < 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (fun w : Phase =>
        gain k f f t w.1 w.2 - f t w.1 w.2 * loss k f t w.1 w.2) z‖ ≤
        C * paperWeight k j t z.1 z.2 := by
  obtain ⟨C,hC,h⟩ := physical_bound (hf.collision_phase_bounds hT) hT j
  refine ⟨C,hC,fun t ht z => ?_⟩
  have he : (fun w : Phase => gain k f f t w.1 w.2 - f t w.1 w.2 * loss k f t w.1 w.2) =
      collision k (moving f) t ∘ backward t := by
    funext w
    have hi := integrable_pair hf ⟨ht.1,ht.2.trans_lt hT⟩ (backward t w) incoming
    simp only [Function.comp_apply,collision,Pi.sub_apply,outgoing_eq,
      incoming_eq k f f t (backward t w) hi]
    simp only [moving,backward_apply,sub_add_cancel]
  rw [he]
  exact h t ht z

end BoltzmannSoft.Regular
