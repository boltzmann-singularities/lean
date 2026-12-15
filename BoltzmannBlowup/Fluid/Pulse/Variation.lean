module

public import BoltzmannBlowup.Fluid.Pulse.Cutoff
public import BoltzmannBlowup.Fluid.Pulse.Jet
public import Mathlib.Tactic.Module

/-!
# Derivatives of the compact gate under changes of phase coordinates

In `sec:perturbation` infinitesimal joint rotations, scalings and
velocity shifts are needed to every order. For the cutoff in
`eq:pulse` we allow an arbitrary simultaneous linear transformation.
Subtracting a fixed axial multiple of the velocity before differentiating
brings the transformed coordinates into a bounded set. The scalar
multiple is allowed to depend on the point where we take derivatives.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

/-- Parameters comprising a simultaneous linear perturbation, a spatial
translation, and a velocity translation. -/
abbrev Variation := (Vel →L[ℝ] Vel) × Phase

/-- Action of the parameters in packet coordinates. The velocity translation
has size r because packet velocities are scaled by r/ε. -/
def shift (n : ℕ) (p : Phase) (q : Variation) : Phase :=
  (p.1 + q.1 p.1 + q.2.1, p.2 + q.1 p.2 + sc n (-1) • q.2.2)

/-- The unperturbed packet is recovered at zero. -/
theorem shift_zero (n : ℕ) (p : Phase) : shift n p 0 = p := by
  simp [shift]

/-- Smoothness in the parameters. -/
theorem shift_smooth (n : ℕ) (p : Phase) : ContDiff ℝ ∞ (shift n p) := by
  unfold shift
  fun_prop

private abbrev Point := Vel × Phase

private def model (q : Point) : ℝ :=
  axial q.1 * (annulus q.2.1 * radial (wedge q.2.1 q.2.2))

private theorem model_smooth : ContDiff ℝ ∞ model := by
  have h : ContDiff ℝ ∞ (fun v : Phase => annulus v.1 * radial (wedge v.1 v.2)) :=
    (annulus_smooth.comp contDiff_fst).mul (radial.contDiff.comp wedge_smooth)
  exact (axial.contDiff.comp contDiff_fst).mul (h.comp contDiff_snd)

private def anchor (n : ℕ) (p : Phase) (a : ℝ) : Point :=
  (sc n (-β) • p.1, normal n p.2, sc n (-γ) • p.1 - a • normal n p.2)

private theorem gate_model (n : ℕ) (p : Phase) (a : ℝ) :
    gate n p = model (anchor n p a) := by
  simp only [gate, anchor, model, longitudinal, lateral, wedge_sub_smul, wedge_smul]

private theorem anchor_exists {n : ℕ} {p : Phase} (hp : p ∈ band n) :
    ∃ a : ℝ, ‖anchor n p a‖ ≤ 8 ∧ |a * sc n (-κ-1)| ≤ 16 := by
  let w := normal n p.2
  let x := sc n (-γ) • p.1
  let a := ⟪x,w⟫ / ‖w‖^2
  obtain ⟨hy, hl, hu, hw⟩ := hp
  change 1/2 ≤ ‖w‖ at hl
  change ‖w‖ ≤ 4 at hu
  change ‖wedge w p.1‖ ≤ _ at hw
  have hn : 0 < ‖w‖ := by linarith
  have hs : ‖sc n (-β) • p.1‖ ≤ 8 := by
    rw [norm_smul_of_nonneg (sc_nonneg _ _), ← sc_inv, ← div_eq_inv_mul, div_le_iff₀ (sc_pos _ _)]
    exact hy
  have ht : ‖Lift.transverse w x‖ ≤ 8 := by
    have h : ‖wedge w x‖ ≤ 2 := by
      rw [show x = _ by rfl, wedge_smul, norm_smul_of_nonneg (sc_nonneg _ _),
        ← sc_inv, ← div_eq_inv_mul, div_le_iff₀ (sc_pos _ _)]
      exact hw
    rw [norm_wedge] at h
    have hlo := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hl 2
    linarith only [mul_le_mul_of_nonneg_right hlo (norm_nonneg (Lift.transverse w x)), h]
  refine ⟨a, max_le hs (max_le (hu.trans (by norm_num)) ht), ?_⟩
  have hxy : ‖x‖ ≤ ‖p.1‖ := by
    unfold x
    rw [norm_smul_of_nonneg (sc_nonneg _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sc_le_one _ (by norm_num [γ]))
  have ha : |a| ≤ 16 * sc n β := by
    have hi := norm_inner_le_norm (𝕜 := ℝ) x w
    rw [Real.norm_eq_abs] at hi
    unfold a
    rw [abs_div, abs_of_pos (by positivity : 0 < ‖w‖^2), div_le_iff₀ (by positivity),
      sq, ← mul_assoc]
    refine hi.trans (mul_le_mul_of_nonneg_right ?_ hn.le)
    linarith only [hxy, hy, mul_le_mul_of_nonneg_left hl (sc_nonneg n β)]
  rw [abs_mul, abs_of_pos (sc_pos _ _)]
  refine (mul_le_mul_of_nonneg_right ha (sc_nonneg _ _)).trans ?_
  rw [mul_assoc, sc_mul]
  exact mul_le_of_le_one_right (by norm_num) (sc_le_one _ (by norm_num [κ, β]))

private def slope (n : ℕ) (b : Point) (a : ℝ) : Variation →L[ℝ] Point where
  toFun q := (q.1 b.1 + sc n (-β) • q.2.1, q.1 b.2.1 + sc n (-κ-1) • q.2.2,
    q.1 b.2.2 + sc n (-γ) • q.2.1 - (a * sc n (-κ-1)) • q.2.2)
  map_add' := by
    intro x y
    simp only [Prod.fst_add, Prod.snd_add, add_apply, smul_add, Prod.mk_add_mk]
    congr 1
    · abel
    · congr 1 <;> abel
  map_smul' := by
    intro c x
    simp only [Prod.smul_fst, Prod.smul_snd, smul_apply,
      RingHom.id_apply, Prod.smul_mk]
    congr 1
    · module
    · congr 1 <;> module
  cont := by fun_prop

private theorem slope_bound {n : ℕ} {b : Point} {a : ℝ}
    (hb : ‖b‖ ≤ 8) (ha : |a * sc n (-κ-1)| ≤ 16) : ‖slope n b a‖ ≤ 25 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun q => ?_
  have hm (x : Vel) (hx : ‖x‖ ≤ 8) : ‖q.1 x‖ ≤ 8 * ‖q‖ := by
    rw [mul_comm]
    exact (q.1.le_opNorm x).trans (mul_le_mul (norm_fst_le _) hx (norm_nonneg _) (norm_nonneg _))
  have hs {x : Vel} (hx : ‖x‖ ≤ ‖q‖) {r : ℝ} (hr : r ≤ 0) : ‖sc n r • x‖ ≤ ‖q‖ := by
    rw [norm_smul_of_nonneg (sc_nonneg _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sc_le_one n hr)).trans hx
  have hx := (norm_fst_le q.2).trans (norm_snd_le q)
  have hv := (norm_snd_le q.2).trans (norm_snd_le q)
  have ht : ‖(a * sc n (-κ-1)) • q.2.2‖ ≤ 16 * ‖q‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ha hv (norm_nonneg _) (by norm_num)
  have h₁ := hm _ ((norm_fst_le b).trans hb)
  have h₂ := hm _ ((norm_fst_le b.2).trans ((norm_snd_le b).trans hb))
  have h₃ := hm _ ((norm_snd_le b.2).trans ((norm_snd_le b).trans hb))
  have hq := norm_nonneg q
  refine max_le ?_ (max_le ?_ ?_)
  · exact (norm_add_le _ _).trans (by linarith only [h₁, hs hx (by norm_num [β] : -β ≤ 0), hq])
  · exact (norm_add_le _ _).trans
      (by linarith only [h₂, hs hv (by norm_num [κ] : -κ-1 ≤ 0), hq])
  · exact (norm_sub_le _ _).trans
      ((add_le_add (norm_add_le _ _) ht).trans
        (by linarith only [h₃, hs hx (by norm_num [γ] : -γ ≤ 0)]))

private theorem anchor_shift (n : ℕ) (p : Phase) (a : ℝ) (q : Variation) :
    anchor n (shift n p q) a = anchor n p a + slope n (anchor n p a) a q := by
  have h : sc n (-κ-1) = sc n (-κ) * sc n (-1) := by rw [sc_mul, sub_eq_add_neg]
  have hs (b : Point) : slope n b a q =
      (q.1 b.1 + sc n (-β) • q.2.1, q.1 b.2.1 + sc n (-κ-1) • q.2.2,
        q.1 b.2.2 + sc n (-γ) • q.2.1 - (a * sc n (-κ-1)) • q.2.2) := rfl
  rw [hs]
  simp only [anchor, shift, normal, Prod.mk_add_mk, map_sub, map_smul, h]
  congr 1
  · module
  · congr 1 <;> module

/-- Uniform bounds on the gate under the combined parameters, through every
specified order, in particular for all the commuting derivatives. -/
theorem gate_jet (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ n p, ∀ j ≤ m,
    ‖iteratedFDeriv ℝ j (fun q => gate n (shift n p q)) 0‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := jet_ball model_smooth m 8
  refine ⟨C * 25^m, by positivity, fun n p j hj => ?_⟩
  by_cases hp : p ∈ band n
  · obtain ⟨a,hb,ha⟩ := anchor_exists hp
    let b := anchor n p a
    have he : (fun q => gate n (shift n p q)) = fun q => model (b + slope n b a q) := by
      funext q
      rw [gate_model _ _ a, anchor_shift]
    rw [he]
    refine (jet_affine model_smooth (slope n b a) b j).trans ?_
    exact mul_le_mul (h b hb j hj)
      ((pow_le_pow_left₀ (norm_nonneg _) (slope_bound hb ha) _).trans
        (pow_le_pow_right₀ (by norm_num) hj)) (by positivity) hC.le
  · have he := (gate_eventually_zero hp).comp_tendsto
      (show Tendsto (shift n p) (𝓝 0) (𝓝 p) from by
        simpa only [shift_zero] using (shift_smooth n p).continuous.tendsto 0)
    change (fun q => gate n (shift n p q)) =ᶠ[𝓝 0] 0 at he
    rw [jet_zero he j]
    exact le_trans (le_of_eq (norm_zero (E := Variation [×j]→L[ℝ] ℝ))) (by positivity)

end BoltzmannBlowup.Fluid.Pulse
