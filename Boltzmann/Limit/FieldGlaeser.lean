module

public import Boltzmann.Construction.Glaeser
public import Boltzmann.Construction.Orders
public import Boltzmann.Fast.Similarity

/-!
# Glaeser estimate along the transport fields

For §4, between `eq:principal` and `eq:cross`, a step of a field on the
focusing coordinate Y has the same form as a step on velocity. This gives
a common local envelope for all second derivatives along a flow.

Equation (4.7) (`eq:principal`). See `field_weight` and `field_glaeser`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Fast Set
open scoped ContDiff

/-- A spatial translation and a boost translate Y by the same amount. -/
private def focusField : TransportField → TransportField
  | .space i => .boost i
  | Z => Z

private theorem flow_focus (Z : TransportField) (t a : ℝ) (x v : Vel) :
    Y t (flow Z t a (x, v)).1 (flow Z t a (x, v)).2 =
      (flow (focusField Z) t a (x, Y t x v)).2 := by
  cases Z <;> simp only [Y, flow, focusField, map_add, map_smul] <;> module

/-- Local comparison of the polynomial weight with its pullback by any field.
The comparison is uniform in time. -/
theorem field_weight {p : ℝ} (hp : 0 ≤ p) (Z : TransportField) (t : ℝ)
    {a : ℝ} (ha : |a| ≤ 1) (x v : Vel) :
    pull Z a (W p) t x v ≤ 7 ^ p * 7 ^ m p * W p t x v := by
  have hm : 0 ≤ m p := by unfold m; linarith
  have hV := inverse_bracket hp (by norm_num : (0 : ℝ) < 7) (flow_bracket_le Z t ha x v)
  have hH := inverse_bracket hm (by norm_num : (0 : ℝ) < 7)
    (flow_bracket_le (focusField Z) t ha x (Y t x v))
  unfold pull W H
  rw [flow_focus]
  apply (mul_le_mul hV hH (Real.rpow_nonneg (bracket_pos _).le _)
    (mul_nonneg (by positivity) (Real.rpow_nonneg (bracket_pos _).le _))).trans_eq
  ring

/-- First-order words obey the weighted Glaeser estimate in §4. Both
bounds use the same constant, including for the undifferentiated term. -/
theorem field_glaeser {p : ℝ} (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M t : ℝ} {f : Gas}, 0 < M → t ∈ Icc (0:ℝ) 2 →
      ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2) →
      (∀ x v, 0 ≤ f t x v) → SliceThrough p t M 2 f →
      ∀ I : List TransportField, I.length ≤ 1 → ∀ x v,
        |word I f t x v| ≤ C * M * W p t x v ∧
        word I f t x v ^ 2 ≤ C * M * W p t x v * f t x v := by
  let K : ℝ := 1 + 7 ^ p * 7 ^ m p
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨4 * K, by linarith, ?_⟩
  intro M t f hM _ht hf hn hb I hI x v
  have hW := W_pos p t x v
  have hB : |word I f t x v| ≤ 4 * K * M * W p t x v :=
    (hb I (hI.trans (by decide)) x v).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hM.le (by linarith)) hW.le)
  refine ⟨hB, ?_⟩
  cases I with
  | nil =>
    rw [word_nil, pow_two]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hB) (hn x v)
  | cons Z I =>
    have hnil : I = [] := List.length_eq_zero_iff.mp (by simpa using hI)
    subst I
    let F (b : ℝ) := pull Z b f t x v
    have hd (a : ℝ) : HasDerivAt F (pull Z a (Z.act f) t x v) a :=
      hasDerivAt_pull Z a hf x v
    have he : deriv F = (fun a => pull Z a (Z.act f) t x v) := funext fun a => (hd a).deriv
    have hd₂ (a : ℝ) : HasDerivAt (deriv F) (pull Z a (Z.act (Z.act f)) t x v) a := by
      rw [he]
      exact hasDerivAt_pull Z a (word_contDiff hf [Z]) x v
    have hbound (a : ℝ) (ha : a ∈ Icc (-1 : ℝ) 1) :
        |deriv (deriv F) a| ≤ K * M * W p t x v := by
      rw [(hd₂ a).deriv]
      refine (hb [Z, Z] (by simp) (flow Z t a (x, v)).1 (flow Z t a (x, v)).2).trans ?_
      refine (mul_le_mul_of_nonneg_left (field_weight hp Z t (abs_le.mpr ha) x v) hM.le).trans ?_
      rw [← mul_assoc, mul_comm M]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hM.le) hW.le
    have hzero : F 0 ≤ K * M * W p t x v := by
      simp only [F, pull_zero]
      exact (le_abs_self _).trans ((hb [] (by simp) x v).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hM.le hK) hW.le))
    have hs := local_glaeser (fun a _ => (hd a).differentiableAt)
      (fun a _ => (hd₂ a).differentiableAt) (fun a _ => hn _ _) hbound hzero
    rw [(hd 0).deriv, pull_zero, show F 0 = f t x v by simp [F]] at hs
    simpa only [word_cons, word_nil, mul_assoc] using hs

end Boltzmann
