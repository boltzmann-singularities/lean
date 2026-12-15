module

public import BoltzmannBlowup.Fluid.PacketJets.Move
public import BoltzmannBlowup.Fluid.Pulse.Geometry

/-!
# Stability of the two decay weights on the parameter ball

In `eq:liftdecay` (3.2) a velocity translation alters the orthogonal
projection of large positions. The resulting cost is at most one
additional factor of the scaled position weight on the support of
the translated packet. The lemma `weight_move` pays for the whole
ball with decay order twice as large.
-/

@[expose] public section
noncomputable section

open scoped RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.PacketJets

open Lift

private theorem distance_move (p : Phase) {q : Param} (hq : ‖q‖ ≤ 1/2) (t : ℝ) :
    ‖p.1 - t • p.2‖ ≤ 2 * ‖(move p q).1 - t • (move p q).2‖ + (1 + |t|) := by
  let u := p.1 - t • p.2
  let a := q.2.1 - t • q.2.2
  have hs : ((1+q.1) (u+a)) = (move p q).1 - t • (move p q).2 := by
    simp only [move,diagonal,Prod.fst_add,Prod.snd_add,u,a,map_add,map_sub,map_smul,smul_add]
    abel
  have hi := change_lower ((norm_fst_le q).trans hq) (u+a)
  rw [hs] at hi
  have hx : ‖q.2‖ ≤ 1 := (norm_snd_le q).trans (by linarith)
  have ha : ‖a‖ ≤ 1 + |t| := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    exact add_le_add ((norm_fst_le _).trans hx)
      (mul_le_of_le_one_right (abs_nonneg _) ((norm_snd_le _).trans hx))
  have hh := norm_sub_le (u+a) a
  rw [add_sub_cancel_right] at hh
  exact hh.trans (add_le_add hi ha)

private theorem slope_le {K : ℝ} (hK : 1 ≤ K) {z : Vel} (hz : K ≤ ‖z‖) (y : Vel) :
    |⟪y,z⟫ / ‖z‖^2| ≤ ‖K⁻¹ • y‖ := by
  have hp := zero_lt_one.trans_le hK
  have h := hp.trans_le hz
  rw [abs_div,abs_of_nonneg (sq_nonneg ‖z‖),norm_smul_of_nonneg (by positivity),
    mul_comm,← div_eq_mul_inv]
  refine le_trans ?_ (div_le_div_of_nonneg_left (norm_nonneg y) hp hz)
  rw [div_le_iff₀ (by positivity : 0 < ‖z‖^2),sq,← mul_assoc,div_mul_cancel₀ _ h.ne']
  exact abs_real_inner_le_norm _ _

private def span (K : ℝ) (p : Phase) :=
  bracket (transverse p.2 p.1) * bracket (K⁻¹ • p.1)

private theorem span_pos (K : ℝ) (p : Phase) : 0 < span K p :=
  mul_pos (bracket_pos _) (bracket_pos _)

private theorem span_move {K : ℝ} (hK : 1 ≤ K) (p : Phase) {q : Param}
    (hq : ‖q‖ ≤ 1/2) (hz : K ≤ ‖(move p q).2‖) :
    span K p ≤ 20 * span K (move p q)^2 := by
  let y := (move p q).1
  let z := (move p q).2
  let t := ⟪y,z⟫ / ‖z‖^2
  let S := span K (move p q)
  have hp := zero_lt_one.trans_le hK
  have hT : bracket (transverse z y) ≤ S :=
    le_mul_of_one_le_right (bracket_pos _).le (Pulse.one_le_bracket _)
  have hB : bracket (K⁻¹ • y) ≤ S :=
    le_mul_of_one_le_left (bracket_pos _).le (Pulse.one_le_bracket _)
  have hS := (Pulse.one_le_bracket _).trans hT
  have hb := (Pulse.norm_le_bracket _).trans hB
  have ht : |t| ≤ S := (slope_le hK hz y).trans hb
  have h₁ : bracket (transverse p.2 p.1) ≤ 5 * S := by
    have hu : ‖transverse p.2 p.1‖ ≤ ‖p.1 - t • p.2‖ := by
      by_cases h : p.2 = 0
      · simp [transverse,h]
      · exact transverse_le (norm_pos_iff.mpr h) _ _
    have hh : ‖(move p q).1 - t • (move p q).2‖ ≤ S := (Pulse.norm_le_bracket _).trans hT
    refine (Pulse.bracket_le _).trans ?_
    linarith only [hu,distance_move p hq t,hh,ht,hS]
  have h₂ : bracket (K⁻¹ • p.1) ≤ 4 * S := by
    have hu : ‖p.1‖ ≤ 2 * ‖y‖ + 1 := by simpa [y] using distance_move p hq 0
    rw [norm_smul_of_nonneg (by positivity : 0 ≤ K⁻¹)] at hb
    refine (Pulse.bracket_le _).trans ?_
    rw [norm_smul_of_nonneg (by positivity : 0 ≤ K⁻¹)]
    linarith only [hb,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ K⁻¹),
      inv_le_one_of_one_le₀ hK,hS]
  have h := mul_le_mul h₁ h₂ (bracket_pos _).le (by linarith only [hS])
  exact h.trans_eq (show 5*S*(4*S) = 20*S^2 by ring)

private theorem weight_eq (K : ℝ) (L : ℕ) (p : Phase) :
    weight K L p = K^(-4:ℝ) / span K p ^ L := by
  rw [weight,span,Real.rpow_neg (bracket_pos (transverse p.2 p.1)).le,
    Real.rpow_neg (bracket_pos (K⁻¹ • p.1)).le,Real.rpow_natCast,Real.rpow_natCast,
    div_eq_mul_inv,mul_pow,mul_inv,mul_assoc]

/-- Uniform comparison at every parameter whose moved velocity is
in the support shell. No scale loss is needed. -/
theorem weight_move {K : ℝ} (hK : 1 ≤ K) (L : ℕ) (p : Phase) {q : Param}
    (hq : ‖q‖ ≤ 1/2) (hz : K ≤ ‖(move p q).2‖) :
    weight K (2*L) (move p q) ≤ 20^L * weight K L p := by
  have hp := zero_lt_one.trans_le hK
  have hs := pow_le_pow_left₀ (span_pos K p).le (span_move hK p hq hz) L
  have h := pow_pos (span_pos K p) L
  have h' := pow_pos (span_pos K (move p q)) (2*L)
  rw [mul_pow,← pow_mul] at hs
  rw [weight_eq,weight_eq,← mul_div_assoc,div_le_div_iff₀ h' h,mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

end BoltzmannBlowup.Fluid.PacketJets
