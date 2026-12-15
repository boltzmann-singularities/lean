module

public import BoltzmannBlowup.Fluid.UniformMoment.Control

/-!
# Spatial increments of the signed collision term

In Section 5, just above `eq:integrated`, one factor carries the
derivative and the other supplies either a pointwise mass or a weighted
phase norm. `collision_increment` keeps the two contributions separate.
`rate` fixes the Gronwall coefficient simultaneously for all gases
obeying the same phase and increment estimates.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.UniformMoment

open Moments BoltzmannBlowup.Fluid.Regular

variable {ε T U B c D L : ℝ} {F : Gas}

/-- The signed estimate for finite spatial differences, with a local mass
estimate on each input and the homogeneous equilibrium subtracted before
taking a global norm. -/
theorem collision_increment {t r A X Y : ℝ} {i : Fin 3}
    (hf : Measurable (Function.uncurry (F t)))
    (hg : Bound (7 / 4) (F t - equilibrium) D) (hm : ∀ x, VBound 0 (F t x) A)
    (hd : Bound (7 / 4) (increment i r F t) X)
    (hl : ∀ x, VBound 0 (increment i r F t x) Y) :
    Bound (7 / 4) (increment i r (fun s => collision (F s) (F s)) t)
      (2 * ((A + A + (moment 2 M + moment 2 M)) * X + Y * (D + D))) := by
  let R := (fun x v => (F t - equilibrium) (x + r • axis i) v) + (F t - equilibrium)
  have hr : Bound (7 / 4) R (D + D) := (hg.translate _).add hg
  have hs : Measurable (Function.uncurry (shifted i r F t)) :=
    hf.comp (show Measurable (fun z : Phase => (z.1 + r • axis i,z.2)) by fun_prop)
  have he : VBound (7 / 4) M (moment 2 M) := equilibrium_moment.lower (by norm_num)
  have hsplit : shifted i r F t + F t = R + (equilibrium + equilibrium) := by
    funext x v
    simp only [R,shifted,Pi.add_apply,Pi.sub_apply,equilibrium]
    ring
  change Bound _ (shifted i r F t - F t) X at hd
  exact hd.difference hr hs hf (fun x => hm (x + r • axis i)) hm hl
    (fun _ => he.add he) hsplit (by norm_num) (by norm_num)

/-- A common rate for the spatial differences of the normalized source. -/
theorem rate (hε : 0 < ε) (hT : 0 ≤ T) (hTU : T ≤ U) (hU : U ≤ T + 1)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {c : ℝ} {F : Gas}, Control ε T U B c D F →
      IncrementMass T L F → IncrementRate ε T K F := by
  obtain ⟨C,hC⟩ := Mild.kernel_bounds hε hT hU
  let m := moment 2 M
  have hn : 0 ≤ m := equilibrium_moment.nonneg
  have hc := hC.pos
  let P := 2 * (B*C + B*C + (m+m) + L*(D+D))
  refine ⟨(ε^2)⁻¹ * P, by unfold P; positivity, fun {c F} h hm i r hr t ht X hX => ?_⟩
  have ht' : t ∈ Mild.regularTimes T U := ⟨⟨ht.1,ht.2.le.trans hTU⟩,ht.2.ne⟩
  have hq := collision_increment (h.joint.phase ht'.1).measurable
    ((h.phase t ht'.1).lower (by norm_num)) (weighted_mass hC hB h.toSolution.weighted ht')
    hX (hm i r hr t ht)
  have hi : increment i r (Mild.signed ε F) t = fun x v => (ε^2)⁻¹ *
      increment i r (fun s => collision (F s) (F s)) t x v := by
    funext x v
    simp only [increment, Mild.signed, mul_sub]
    rfl
  rw [hi]
  refine (hq.scale _).widen ?_
  rw [abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ε)), mul_assoc ((ε^2)⁻¹ * P),
    mul_assoc ((ε^2)⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hk := Gain.timeWeight_one ht.2.ne
  have hk' := zero_le_one.trans hk
  have hx := hX.nonneg
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hn) hx
  have h₂ : 0 ≤ B * C * timeWeight T t * r := by positivity
  have h₃ : 0 ≤ m * timeWeight T t * r := by positivity
  have h₄ : 0 ≤ L * D * timeWeight T t * X := by positivity
  unfold P m at *
  linarith only [h₁,h₂,h₃,h₄]

end BoltzmannBlowup.Fluid.UniformMoment
