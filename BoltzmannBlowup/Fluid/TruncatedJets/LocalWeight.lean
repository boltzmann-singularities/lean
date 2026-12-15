module

public import BoltzmannBlowup.Fluid.TruncatedJets.Stability

/-!
# Variation of the stronger envelope on short phase segments

§5.2, `eq:control`. For a phase displacement at most the reciprocal position bracket,
the transported narrow peak is stable by a fixed factor throughout a shorter
time slab. This is the scale at which one position power per derivative is
compatible with interpolation in the stronger envelope.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket bracket_le_norm)
open BoltzmannBlowup.Fluid.Gain
namespace BoltzmannBlowup.Fluid.TruncatedJets


variable {ε T S c t : ℝ} {x v y u : Vel}

private theorem near_bracket (h : ‖x-y‖ ≤ 1) : bracket y ≤ 2 * bracket x := by
  rw [two_mul]
  exact (bracket_triangle y x).trans (add_le_add (h.trans (bracket_one x)) le_rfl)

private theorem near_width (h : ‖v-u‖ ≤ 1) :
    bracket v ^ transportB ≤ 2 * bracket u ^ transportB := by
  have h₁ : bracket v ≤ 2 * bracket u := near_bracket (by rwa [norm_sub_rev])
  have h₂ := Real.rpow_le_rpow (bracket_pos _).le h₁ transportB_pos.le
  rw [Real.mul_rpow zero_le_two (bracket_pos _).le] at h₂
  refine h₂.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (bracket_pos _).le _))
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    transportB_lt_one.le).trans_eq (Real.rpow_one _)

private theorem near_Y (hε : 0 < ε) (ht : t ∈ Icc 0 S) (hST : S < T)
    (hx : ‖x-y‖ ≤ (bracket x)⁻¹) (hv : ‖v-u‖ ≤ (bracket x)⁻¹) :
    ‖Y ε T t x v‖ ≤ ‖Y ε T t y u‖ + (1+T/ε) * (bracket x)⁻¹ := by
  have he : Y ε T t x v - Y ε T t y u = (x-y) + ((T-t)/ε) • (v-u) := by
    rw [Y,Y,freeX,freeX,smul_sub,add_sub_add_comm]
  refine (norm_le_norm_sub_add (Y ε T t x v) (Y ε T t y u)).trans ?_
  rw [he,add_comm]
  apply add_le_add le_rfl
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr (ht.2.trans hST.le)) hε.le),
    add_mul,one_mul]
  exact add_le_add hx (mul_le_mul (div_le_div_of_nonneg_right (sub_le_self T ht.1) hε.le)
    hv (norm_nonneg _) (div_nonneg (ht.1.trans (ht.2.trans hST.le)) hε.le))

private theorem speed_near (hε : 0 < ε) (ht : t ∈ Icc 0 S)
    (hc : 0 < c) (hgap : 2*c ≤ (T-S)/ε)
    (hx : ‖x-y‖ ≤ 1) (hv : ‖v-u‖ ≤ 1) :
    bracket v ^ transportB * (bracket x)⁻¹ ≤
      (2 * ((2*c + 3)/(2*c))) * bracket ((bracket u ^ transportB) • Y ε T t y u) := by
  have hx₁ := bracket_one x
  have hx' := bracket_pos x
  have h₁ : bracket v ^ transportB ≤ 2 * bracket u :=
    (Real.rpow_le_rpow_of_exponent_le (bracket_one v) transportB_lt_one.le).trans
      ((Real.rpow_one _).le.trans (near_bracket (by rwa [norm_sub_rev])))
  have h₂ := Classical.local_velocity hε ht hc hgap
    ((norm_le_bracket y).trans (near_bracket hx)) u
  rw [abs_of_nonneg (by positivity : 0 ≤ 2 * bracket x)] at h₂
  have h₃ : (2*c + 1 + 2*bracket x)/(2*c) ≤ (2*c + 3)/(2*c) * bracket x := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by
      linarith only [hx₁,le_mul_of_one_le_right hc.le hx₁]) (by positivity)
  rw [mul_inv_le_iff₀ hx']
  exact (h₁.trans (mul_le_mul_of_nonneg_left (h₂.trans
    (mul_le_mul h₃ (bracket_le_narrow_bracket ..) (bracket_pos _).le
      (by positivity))) zero_le_two)).trans_eq (by ring)

private theorem narrow_radius (hε : 0 < ε) (ht : t ∈ Icc 0 S) (hST : S < T)
    (hc : 0 < c) (hgap : 2*c ≤ (T-S)/ε)
    (hx : ‖x-y‖ ≤ (bracket x)⁻¹) (hv : ‖v-u‖ ≤ (bracket x)⁻¹) :
    bracket ((bracket v ^ transportB) • Y ε T t x v) ≤
      (3 + (1+T/ε) * (2 * ((2*c + 3)/(2*c)))) *
        bracket ((bracket u ^ transportB) • Y ε T t y u) := by
  let L := bracket ((bracket u ^ transportB) • Y ε T t y u)
  have hv' := hv.trans (inv_le_one_of_one_le₀ (bracket_one _))
  have hx' := hx.trans (inv_le_one_of_one_le₀ (bracket_one _))
  have hT := ht.1.trans (ht.2.trans hST.le)
  have hw := Real.rpow_pos_of_pos (bracket_pos v) transportB
  have h₁ : bracket v ^ transportB * ‖Y ε T t y u‖ ≤ 2 * L := by
    have h := norm_le_bracket ((bracket u ^ transportB) • Y ε T t y u)
    rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg (bracket_pos _).le _)] at h
    refine (mul_le_mul_of_nonneg_right (near_width hv') (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h zero_le_two
  have h₂ := mul_le_mul_of_nonneg_left (speed_near hε ht hc hgap hx' hv')
    (by positivity : 0 ≤ 1+T/ε)
  refine (bracket_le_norm _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg hw.le]
  refine (add_le_add (bracket_one ((bracket u ^ transportB) • Y ε T t y u))
    (mul_le_mul_of_nonneg_left (near_Y hε ht hST hx hv) hw.le)).trans ?_
  rw [mul_add, mul_left_comm (bracket v ^ transportB) (1+T/ε)]
  exact (add_le_add le_rfl (add_le_add h₁ h₂)).trans_eq (by unfold L; ring)

/-- Uniform comparability of W∗ over phase balls of radius X⁻¹. -/
theorem short_compare (hε : 0 < ε) (hS : 0 ≤ S) (hST : S < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 S, ∀ z : Phase, ∀ w ∈ Metric.closedBall z (bracket z.1)⁻¹,
      bracket w.1 ≤ 2 * bracket z.1 ∧
      Classical.weight ε T t w.1 w.2 ≤ C * Classical.weight ε T t z.1 z.2 := by
  obtain ⟨c,hc,hgap⟩ := Classical.cone_parameter hε hST
  let L := 3 + (1+T/ε) * (2 * ((2*c+3)/(2*c)))
  have hT := hS.trans hST.le
  have hL : 0 < L := by unfold L; positivity
  let C := 2^decayP * L^(8:ℝ)
  let D := (2:ℝ) ^ ((11:ℝ)/2)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨max C D,lt_max_of_lt_left hC,fun t ht z w hw => ?_⟩
  rw [Metric.mem_closedBall,dist_comm,dist_eq_norm] at hw
  have hx : ‖z.1-w.1‖ ≤ (bracket z.1)⁻¹ := (norm_fst_le (z-w)).trans hw
  have hv : ‖z.2-w.2‖ ≤ (bracket z.1)⁻¹ := (norm_snd_le (z-w)).trans hw
  have hi := inv_le_one_of_one_le₀ (bracket_one z.1)
  have he : bracket z.2 ≤ 2 * bracket w.2 := near_bracket (by rw [norm_sub_rev]; exact hv.trans hi)
  refine ⟨near_bracket (hx.trans hi),?_⟩
  rw [Classical.weight,Classical.weight,mul_add,neg_div]
  apply add_le_add
  · have h := decay_compare (bracket_pos _) (bracket_pos _) zero_lt_two
      (by norm_num [decayP] : 0 ≤ decayP) he
    have h' := decay_compare (bracket_pos _) (bracket_pos _) hL
      (by norm_num : (0:ℝ) ≤ 8) (narrow_radius hε ht hST hc hgap hx hv)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left C D) (narrow_pos ..).le)
    exact (mul_le_mul h h' (Real.rpow_nonneg (bracket_pos _).le _)
      (mul_nonneg (by positivity) (Real.rpow_nonneg (bracket_pos _).le _))).trans_eq
      (by unfold C narrow; ring)
  · exact (decay_compare (bracket_pos _) (bracket_pos _) zero_lt_two (by norm_num : (0:ℝ) ≤ 11/2) he).trans
      (mul_le_mul_of_nonneg_right (le_max_right C D) (Real.rpow_nonneg (bracket_pos _).le _))

end BoltzmannBlowup.Fluid.TruncatedJets
