module

public import BoltzmannBlowup.Fluid.GaussianPulse.Floor.Comparison
public import BoltzmannBlowup.Fluid.Conclusion.Zero

/-!
# Uniform positivity at the centre on the final portion of the slab

In `sec:conclude`, the curvature estimate following `eq:diff` gains the
factor $\varepsilon^{-2}$ from the loss. A uniform lower bound on the gas
at zero position and velocity retains this factor for small Knudsen
numbers. The comparison here uses only a velocity $L^1$ neighbourhood
of the Maxwellian along that one line.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannBlowup.Fluid.GaussianPulse

/-- An integrating factor for the scalar differential inequality
$\varepsilon^2 y'\ge a-2y$ gives a uniform bound after time $\varepsilon^2$. -/
theorem Floor.scalar {ε T a : ℝ} {y : ℝ → ℝ}
    (hε : 0 < ε) (hT : ε^2 ≤ T/2) (ha : 0 < a)
    (hy : ContinuousOn y (Ico 0 T)) (h₀ : 0 ≤ y 0)
    (hd : ∀ t ∈ Ioo 0 T, ∃ z : ℝ,
      (ε^2)⁻¹ * (a-2*y t) ≤ z ∧ HasDerivAt y z t) :
    ∀ t ∈ Ico (T/2) T, a/4 ≤ y t := by
  let k := 2 * (ε^2)⁻¹
  let g := fun t => (y t-a/2) * Real.exp (k*t)
  have hD (t) (ht : t ∈ Ioo 0 T) : DifferentiableAt ℝ g t ∧ 0 ≤ deriv g t := by
    obtain ⟨z,hz,h⟩ := hd t ht
    have h' := (h.sub_const (a/2)).mul (((hasDerivAt_id' t).const_mul k).exp)
    refine ⟨h'.differentiableAt,?_⟩
    have hp : 0 ≤ z + (y t - a/2)*k := by
      unfold k
      linarith only [hz]
    refine le_trans ?_ h'.deriv.symm.le
    exact (mul_nonneg hp (Real.exp_pos (k*t)).le).trans_eq (by ring)
  have hm : MonotoneOn g (Ico 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico ..)
      ((hy.sub continuousOn_const).mul (by fun_prop)) ?_ ?_
    · rw [interior_Ico]
      exact fun t ht => (hD t ht).1.differentiableWithinAt
    · rw [interior_Ico]
      exact fun t ht => (hD t ht).2
  have hp : 0 < T/2 := (sq_pos_of_pos hε).trans_le hT
  intro t ht
  have ht' : t ∈ Ico 0 T := ⟨hp.le.trans ht.1,ht.2⟩
  have hh := hm (show (0:ℝ) ∈ Ico 0 T from ⟨le_rfl,by linarith⟩) ht' ht'.1
  simp only [g,mul_zero,Real.exp_zero,mul_one] at hh
  have he : 2 ≤ Real.exp (k*t) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    have hr : 1 ≤ (ε^2)⁻¹*t := (one_le_inv_mul₀ (by positivity : 0 < ε^2)).mpr
      (hT.trans ht.1)
    unfold k
    linarith only [hr]
  by_contra! h
  have hx := mul_lt_mul_of_pos_right (sub_lt_sub_right h (a/2)) (Real.exp_pos (k*t))
  linarith only [hx,hh,h₀,mul_le_mul_of_nonneg_left he ha.le]

/-- Velocity $L^1$ closeness at the centre before the focus gives a
positive zero-velocity value throughout the second half of the interval.
Both constants are independent of the focusing time and Knudsen number. -/
theorem positive_floor :
    ∃ l > (0:ℝ), ∃ η > (0:ℝ), ∀ {ε T U B : ℝ} {F : Gas},
      0 < ε → ε^2 ≤ T/2 → T ≤ U → 0 ≤ B → Mild.Solution ε T U B F →
      (∀ t ∈ Ico 0 T, ∀ v, 0 ≤ F t 0 v) →
      (∀ t ∈ Ico 0 T, (∫ v, |F t 0 v - M v|) ≤ η) →
      ∀ t ∈ Ico (T/2) T, l ≤ F t 0 0 := by
  obtain ⟨a,ha,η,hη,h⟩ := Floor.near_equilibrium
  refine ⟨a/4,by positivity,η,hη,?_⟩
  intro ε T U B F hε hT hU hB hf hn hd
  have hp : 0 < T := by linarith only [hT,sq_pos_of_pos hε]
  have hc : ContinuousOn (fun t => F t 0 0) (Ico 0 T) := by
    simpa only [freeX,smul_zero,add_zero] using
      (hf.weighted.joint.line ε 0 0).mono (show Ico 0 T ⊆ Icc 0 U from
        fun t ht => ⟨ht.1,ht.2.le.trans hU⟩)
  obtain ⟨_,hk⟩ := Mild.kernel_bounds (U := T) hε hp.le (by linarith)
  refine Floor.scalar hε hT ha hc (hn 0 ⟨le_rfl,hp⟩ 0) ?_
  intro t ht
  have ht' : t ∈ Ico 0 T := ⟨ht.1.le,ht.2⟩
  have hu : t ∈ Icc 0 U := ⟨ht.1.le,ht.2.le.trans hU⟩
  have hs : t ∈ Mild.regularTimes T T := ⟨⟨ht.1.le,ht.2.le⟩,ht.2.ne⟩
  have hm := hf.weighted.joint.measurable hu 0
  have hb := hf.bound t hu 0
  have hi := ((hk.density t hs 0).dom hB hb).integrable hm
  have hq := ((hk.gain t hs 0 0).dom hB hB hb hb).integrable hm hm
  obtain ⟨hg,hr⟩ := h (hn t ht') hm hi hq (hd t ht')
  refine ⟨_,?_,zero_velocity_equation hf hU ht 0⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_comm 2]
  exact sub_le_sub hg (mul_le_mul_of_nonneg_left hr (hn t ht' 0))

end BoltzmannBlowup.Fluid.GaussianPulse
