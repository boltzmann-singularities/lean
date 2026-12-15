module

public import BoltzmannBlowup.Fluid.UniformPerturb.Initial
public import BoltzmannBlowup.Fluid.UniformPerturb.Source
public import BoltzmannBlowup.Fluid.UniformPerturb.Clock

/-!
# Spatially localized difference estimate on the closed interval

Combine the velocity-dependent comparison estimate with the data
of `eq:datum`. The estimate retains both the narrow packet and the
two broad spatial weights, including at the focusing time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

namespace BoltzmannBlowup.Fluid.UniformPerturb

open Mild Perturb
open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Regular (bracket_one norm_le_bracket)

variable {ε T U B D C A a : ℝ} {G : ℝ → Gas} {F H : Gas}


namespace Fast

variable {K P L t : ℝ} {x y v : Vel}

private theorem regular_increment (h : Family ε T U B D G) :
    ∃ E > (0:ℝ), ∀ a ∈ Regular.parameters ε, ∀ x y : Vel, ‖y-x‖ ≤ 1 → ∀ v,
      |G a 0 x v - G a 0 y v| ≤ E*‖y-x‖ * tails x v := by
  obtain ⟨E,hE,he⟩ := background_gradient h.regular
  have ht : (0:ℝ) ∈ Icc 0 U := ⟨le_rfl,h.focus.le.trans h.reach⟩
  refine ⟨2*E,by positivity,fun a ha x y hxy v => ?_⟩
  have hd := spatial_differentiable ((h.regular.phase a ha 0 ht).differentiable (by simp)) v
  have hg (z : Vel) (hz : z ∈ Metric.closedBall x ‖y-x‖) :
      ‖fderiv ℝ (fun w => G a 0 w v) z‖ ≤ E*(2*tails x v) := by
    rw [Metric.mem_closedBall,dist_eq_norm] at hz
    exact (he a ha 0 ht z v).trans (mul_le_mul_of_nonneg_left
      ((show critical z v ≤ tails z v from le_add_of_nonneg_right (broad_pos ..).le).trans
        (tails_shift (hz.trans hxy) _)) hE.le)
  have hi := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) hg (Metric.mem_closedBall_self (norm_nonneg _))
    (by rw [Metric.mem_closedBall,dist_eq_norm])
  rw [Real.norm_eq_abs,abs_sub_comm] at hi
  exact hi.trans_eq (by ring)

private theorem tails_le (hK : 1 ≤ K) (ε T t : ℝ) (x v : Vel) :
    tails x v ≤ localWeight ε T K t x v :=
  (le_mul_of_one_le_left (tails_pos ..).le hK).trans (le_add_of_nonneg_left (narrow_pos ..).le)

private theorem narrow_local (hK : 1 ≤ K) (ε T t : ℝ) (x v : Vel) :
    narrow ε T decayQ t x v ≤ localWeight ε T K t x v :=
  le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hK) (tails_pos ..).le)

private theorem initial (h : Family ε T U B D G) (hK : 1 ≤ K) :
    ∃ J > (0:ℝ), ∀ {a H F}, Member ε T U B D G a H F → ∀ x y : Vel, ‖y-x‖ ≤ 1 → ∀ v,
      |F 0 x v - F 0 y v| ≤ J*‖y-x‖ * both ε T K 0 x y v := by
  obtain ⟨E,hE,he⟩ := regular_increment h
  let L := Real.exp (T/ε^2)
  have hL : 0 < L := Real.exp_pos _
  have hD := h.size
  refine ⟨E+L*(768*D),by positivity,?_⟩
  rintro a H F ⟨ha,c,δ,d,hδ,hd,hh,hf⟩ x y hxy v
  rw [hf.initial,hf.initial,add_sub_add_comm,← mul_sub,add_mul,add_mul]
  refine (abs_add_le ..).trans (add_le_add ((he a ha x y hxy v).trans ?_) ?_)
  · exact mul_le_mul_of_nonneg_left ((tails_le hK ..).trans (le_add_of_nonneg_right
      (localWeight_pos (zero_le_one.trans hK) ..).le)) (by positivity)
  · rw [abs_mul,abs_of_pos hL,mul_assoc L,mul_assoc L]
    refine mul_le_mul_of_nonneg_left ((free_increment hδ hh 0 x y v).trans ?_) hL.le
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd (by norm_num)) (norm_nonneg _))
      (add_le_add (narrow_local hK ..) (narrow_local hK ..))
      (add_nonneg (narrow_pos ..).le (narrow_pos ..).le) (by positivity)

/-- Preliminary bound with no displacement factor, obtained by
subtracting the spatially constant Maxwellian from the solution. -/
theorem preliminary (h : Family ε T U B D G) (hK : 1 ≤ K)
    (hm : Member ε T U B D G a H F) (z : Vel) :
    ∃ M ≥ 0, Control U (summed (localWeight ε T K) z) (inc z F) M := by
  obtain ⟨E,hE,he⟩ := h.profiles
  have hB := h.radius
  have hD := h.size
  have hf (t) (ht : t ∈ Icc 0 U) (x v) :
      |F t x v - M v| ≤ (E+B*D) * localWeight ε T K t x v := by
    rw [add_mul]
    refine (he hm t ht x v).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hE.le)
      (mul_le_mul_of_nonneg_left ((narrow_p_le_q ..).trans (narrow_local hK ..))
        (by positivity)))
    exact (le_add_of_nonneg_left (show 0 ≤ critical x v from (broad_pos ..).le)).trans
      (tails_le hK ..)
  refine ⟨E+B*D,by positivity,fun t ht x v => ?_⟩
  rw [inc,summed,mul_add,← sub_sub_sub_cancel_right (F t x v) (F t (x+z) v) (M v)]
  exact (abs_sub ..).trans (add_le_add (hf _ ht ..) (hf _ ht ..))

/-- A refinement of the spatial derivative bound (5.3) on small
increments, retaining the decay in position of each profile. -/
theorem increments (h : Family ε T U B D G) :
    ∃ K ≥ (1:ℝ), ∃ L > (0:ℝ), ∀ {a H F}, Member ε T U B D G a H F →
      ∀ t ∈ Icc 0 U, ∀ x y : Vel, ‖y-x‖ ≤ 1 → ∀ v,
      |F t x v - F t y v| ≤ L*‖y-x‖ * both ε T K t x y v := by
  obtain ⟨P,hP,hp⟩ := localWeight_flight h.knudsen (h.focus.le.trans h.reach) T
  obtain ⟨E,_,he⟩ := rate_mass h.knudsen
  obtain ⟨A,hA,ha⟩ := collision h.knudsen h.focus.le h.upper h.radius
  let K := max 1 (4*P*A*E)
  have hK : 1 ≤ K := le_max_left _ _
  obtain ⟨C,hC,hc⟩ := ha K hK
  obtain ⟨J,hJ,hj⟩ := initial h hK
  have hP' := zero_lt_one.trans_le hP
  have hr := clock_pos T (4*P*C) U
  refine ⟨K,hK,2*(J*P)*clock T (4*P*C) U,by positivity,?_⟩
  intro a H F hm t ht x y hxy v
  let z := y-x
  have hi := hj hm
  have hf₀ := preliminary h hK hm z
  obtain ⟨_,_,_,_,_,_,_,hf⟩ := hm
  have hs : Evolution ε U F (Perturb.signed ε F) := ⟨hf.integrable,hf.mild⟩
  have hw : Relation ε T U K A C (J*‖z‖) (summed (localWeight ε T K) z)
      (inc z F) (inc z (Perturb.signed ε F)) := by
    refine ⟨hs.shift z,fun w u => ?_,?_⟩
    · simpa only [inc,summed,both,add_sub_cancel_left] using
        hi w (w+z) (by rw [add_sub_cancel_left];exact hxy) u
    intro s hu w b hb hd
    exact hc s hu w (w+z) (by rw [norm_sub_rev,add_sub_cancel_left]; exact hxy)
      (solution_slice hf hu.1 _) (solution_slice hf hu.1 _) b hb hd
  have hu := hw.bound h.focus.le hC.le (by positivity) hA.le hK (le_max_right ..)
    (he T) (summed_flight (hp (zero_le_one.trans hK)) z) hf₀ t ht x v
  rw [inc,summed,show x+z=y by unfold z;abel] at hu
  exact hu.trans_eq (by unfold both z;ring)

end Fast

end BoltzmannBlowup.Fluid.UniformPerturb
