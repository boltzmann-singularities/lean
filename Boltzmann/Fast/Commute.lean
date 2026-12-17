module

public import Boltzmann.Fast.Control

/-!
# Commuting transport fields with the limiting collision operator

In `eq:commute` in §§4–5, the pure power kernel gives coefficient 3 + γ
for dilation and zero for the remaining fields. We prove this directly
for the singular integral. The power left by the derivatives through
order k − 1 suffices for dominated differentiation even at time one.

Equation (4.3) (`eq:commute`). See `Fast.pair_smooth` and `Fast.pair_commutes`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast

open Set Filter Topology MeasureTheory
open scoped ContDiff

/-- The complete gain-minus-loss expression is homogeneous in the kernel. -/
theorem carleman_scale (c : ℝ) (b : ℝ → ℝ) (μ : Measure ℝ) (g h : Vel → ℝ) (v : Vel) :
    carleman (fun r => c * b r) μ g h v = c * carleman b μ g h v := by
  unfold carleman
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [mul_left_comm c, ← integral_const_mul c]
  congr 1
  apply integral_congr_ae
  filter_upwards with ρ
  ring

/-- Multiplying all relative speeds by the dilation contributes the
Jacobian and the homogeneity of the pure radial power. -/
theorem pull_pair (Z : TransportField) (a γ : ℝ) (μ : Measure ℝ) (f g : Gas) :
    pull Z a (pair γ μ f g) = Real.exp (((3 + γ) * degree Z) * a) •
      pair γ μ (pull Z a f) (pull Z a g) := by
  have hb : (fun r : ℝ => (Real.exp (degree Z * a) * r) ^ γ) =
      fun r => Real.exp (degree Z * a) ^ γ * r ^ γ := by
    funext r
    have h := Real.exp_pos (degree Z * a)
    rcases le_or_gt 0 r with hr | hr
    · exact Real.mul_rpow h.le hr
    rw [Real.rpow_def_of_neg (mul_neg_of_pos_of_neg h hr),
      Real.rpow_def_of_pos h, Real.rpow_def_of_neg hr, Real.log_mul h.ne' hr.ne,
      add_mul, Real.exp_add, mul_assoc]
  have hc : Real.exp (degree Z * a) ^ 3 * Real.exp (degree Z * a) ^ γ =
      Real.exp (((3 + γ) * degree Z) * a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (Real.exp_pos _),
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    push_cast
    ring_nf
  funext t x v
  change collision γ μ (f t (flow Z t a (x,v)).1) (g t (flow Z t a (x,v)).1)
      (flow Z t a (x,v)).2 = Real.exp (((3 + γ) * degree Z) * a) *
        collision γ μ (pull Z a f t x) (pull Z a g t x) v
  rw [← carleman_power, carleman_flow, hb, carleman_scale, carleman_power, ← mul_assoc, hc]

variable {α : Type*} {ε : α → ℝ} {F G : α → Gas} {i j : ℕ}
  {p γ s t : ℝ} {N : Bool}

/-- The pulled-back, translated velocity profile has uniform jet control
for all steps in the unit neighbourhood. -/
theorem Control.path (hf : Control (timeWeight p i ε) F)
    (hp : Parameters p γ s N) (hi : i < k p γ s) (hε : ∀ a, 0 ≤ ε a)
    (a : α) (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) (Z : TransportField) :
    ∃ M M', Path (residue p γ s) M M' (Ioo (-1) 1)
      (fun u => view (pull Z u (F a)) (t,x,v))
      (fun u => view (pull Z u (Z.act (F a))) (t,x,v)) := by
  obtain ⟨C, hC⟩ := hf.velocityJet hp hi hε a
  obtain ⟨D, hD⟩ := (hf.act Z).velocityJet hp hi hε a
  have hq := (residue_pos hp).le
  have hb {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le, hu.2.le⟩
  let A := fun m : ℝ => m * 7 ^ residue p γ s * 7 ^ 2 *
    (1 + ‖v‖) ^ residue p γ s * (1 + ‖v‖) ^ 2
  refine ⟨A C, A D, ⟨fun u hu => ?_, fun u hu => ?_, fun u _ w => ?_⟩⟩
  · exact (velocityJet_pull (f := F a) Z t (hb hu) x hq (hC t ht)).shift hq (le_refl ‖v‖)
  · exact (velocityJet_pull (f := Z.act (F a)) Z t (hb hu) x hq (hD t ht)).shift hq (le_refl ‖v‖)
  · exact hasDerivAt_pull (f := F a) (t := t) Z u (hf.smooth a t ht) x (v+w)

/-- Smoothness on arbitrary phase slices, including the focus. -/
theorem pair_smooth (hp : Parameters p γ s N) (L : AngularLaw s N)
    (hi : i < k p γ s) (hj : j < k p γ s) (hε : ∀ a, 0 ≤ ε a)
    (hf : Control (timeWeight p i ε) F) (hg : Control (timeWeight p j ε) G) :
    PhaseSmooth (fun a => pair γ L.μ (F a) (G a)) :=
  fun a t ht => (jets_pair L hp (hf.at_time hp hi hε a ht) (hg.at_time hp hj hε a ht)).smooth
    t (mem_singleton _)

/-- Commutation with the actual limiting operator for the four types of
field. Dilation differentiates the homogeneous kernel; translation, boost
and rotation have no extra term. -/
theorem pair_commutes (hp : Parameters p γ s N) (L : AngularLaw s N)
    (hi : i < k p γ s) (hj : j < k p γ s) (hε : ∀ a, 0 ≤ ε a)
    (hf : Control (timeWeight p i ε) F) (hg : Control (timeWeight p j ε) G)
    (a : α) (ht : t ∈ Icc (0 : ℝ) 2) (Z : TransportField) :
    Z.act (pair γ L.μ (F a) (G a)) t =
      (pair γ L.μ (Z.act (F a)) (G a) + pair γ L.μ (F a) (Z.act (G a)) +
        ((3 + γ) * degree Z) • pair γ L.μ (F a) (G a)) t := by
  funext x v
  obtain ⟨_, _, h₁⟩ := hf.path hp hi hε a ht x v Z
  obtain ⟨_, _, h₂⟩ := hg.path hp hj hε a ht x v Z
  have hd := hasDerivAt_pair L hp h₁ h₂ isOpen_Ioo
    (show (0 : ℝ) ∈ Ioo (-1) 1 by norm_num)
  simp only [← pair_eq, pull_zero, jointGas] at hd
  let d := (3 + γ) * degree Z
  have he := ((hasDerivAt_id' (0 : ℝ)).const_mul d).exp
  have hr := he.mul hd
  have hs := hasDerivAt_pull (f := pair γ L.μ (F a) (G a)) (t := t)
    Z 0 (pair_smooth hp L hi hj hε hf hg a t ht) x v
  simp only [pull_zero] at hs hr
  have heq := hs.unique (hr.congr_of_eventuallyEq (by
    filter_upwards with u
    rw [pull_pair]
    rfl))
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [mul_zero, mul_one, Real.exp_zero, one_mul, d] at heq
  exact heq.trans (add_comm _ _)

end Boltzmann.Fast
