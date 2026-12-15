module

public import BoltzmannBlowup.Fluid.Mild.Kernel

/-!
# Local domination of the density and gain

Section 5, `sec:perturbation`. Away from the focusing slice the narrow
profile decays rapidly in velocity locally in spacetime. Theorems
`LocalTail.density` and `LocalTail.gain` use this observation to pass
continuity through the two collision integrals. The dominating function
for the gain follows directly from conservation of energy.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open BoltzmannBlowup.Fluid.Gain
open BoltzmannBlowup.Regular (bracket_le_norm norm_le_bracket bracket_one)

namespace BoltzmannBlowup.Fluid.Mild

/-- Local uniform control by an integrable power of the velocity bracket. -/
def LocalTail (T U m : ℝ) (F : Gas) : Prop :=
  ∀ p ∈ regularTimes T U ×ˢ (univ : Set Phase), ∃ D : ℝ, 0 < D ∧
    ∀ᶠ q in 𝓝[regularTimes T U ×ˢ univ] p,
      ∀ z, |F q.1 q.2.1 z| ≤ D * bracket z ^ (-m)

/-- The velocity bracket is recovered from the transported bracket
with a loss depending only on time and position. -/
theorem local_bracket {ε T t : ℝ} (hε : 0 < ε) (h : t ≠ T) (x z : Vel) :
    bracket z ≤ (1 + |((T - t) / ε)⁻¹| * (1 + ‖x‖)) *
      bracket ((bracket z ^ transportB) • Y ε T t x z) := by
  let d := (T - t) / ε
  have hd : d ≠ 0 := div_ne_zero (sub_ne_zero.mpr h.symm) hε.ne'
  have hz : d⁻¹ • (Y ε T t x z - x) = z := by
    unfold Y freeX
    rw [add_sub_cancel_left, inv_smul_smul₀ hd]
  have hn : ‖z‖ ≤ |d⁻¹| * (bracket (Y ε T t x z) + ‖x‖) := by
    calc
      _ = ‖d⁻¹ • (Y ε T t x z - x)‖ := congrArg norm hz.symm
      _ ≤ _ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (add_le_add_left (norm_le_bracket _) _)) (abs_nonneg _)
  have hb := bracket_one (Y ε T t x z)
  refine (bracket_le_norm z).trans ((add_le_add_right hn 1).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bracket_le_narrow_bracket ε T t x z)
    (by positivity : 0 ≤ 1 + |d⁻¹| * (1 + ‖x‖)))
  linarith only [hb, mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (norm_nonneg x) hb) (abs_nonneg d⁻¹)]

variable {ε T U j m B : ℝ} {F G : Gas}

/-- Any narrow profile plus an integrable tail up to exponent eight
provides local domination. This also applies to the derivative weight. -/
theorem localTail_of_narrow (hε : 0 < ε) (hj : 0 ≤ j) (hm : m ≤ 8)
    (hB : 0 ≤ B) (hf : ∀ t ∈ Icc 0 U, ∀ x z, |F t x z| ≤ B *
      (narrow ε T j t x z + bracket z ^ (-m))) : LocalTail T U m F := by
  intro p hp
  let D := fun p : ℝ × Phase => 1 + |((T - p.1) / ε)⁻¹| * (1 + ‖p.2.1‖)
  have hD (q) : 0 < D q := by unfold D; positivity
  have hc : ContinuousAt D p := by
    have hn : (T - p.1) / ε ≠ 0 := div_ne_zero (sub_ne_zero.mpr hp.1.2.symm) hε.ne'
    unfold D
    fun_prop
  have hn : ∀ᶠ q in 𝓝[regularTimes T U ×ˢ univ] p, D q < D p + 1 :=
    (hc.continuousWithinAt.eventually (gt_mem_nhds (lt_add_one (D p))))
  have hDp := hD p
  refine ⟨B * ((D p + 1) ^ (8 : ℝ) + 1) + 1, by positivity, ?_⟩
  filter_upwards [hn, self_mem_nhdsWithin] with q hq hr
  intro z
  have hz := bracket_pos z
  have hY := bracket_pos ((bracket z ^ transportB) • Y ε T q.1 q.2.1 z)
  have hd := decay_compare hz hY (by positivity : 0 < D p + 1)
    (by norm_num : (0 : ℝ) ≤ 8) ((local_bracket hε hr.1.2 q.2.1 z).trans
      (mul_le_mul_of_nonneg_right hq.le hY.le))
  have hN : narrow ε T j q.1 q.2.1 z ≤ (D p + 1) ^ (8 : ℝ) * bracket z ^ (-m) := by
    unfold narrow
    exact (mul_le_of_le_one_left (by positivity) (decay_le_one hj z)).trans
      (hd.trans (mul_le_mul_of_nonneg_left (decay_mono hm z) (by positivity)))
  refine (hf q.1 hr.1.1 q.2.1 z).trans ((mul_le_mul_of_nonneg_left
    (add_le_add_left hN _) hB).trans ?_)
  linarith only [Real.rpow_nonneg hz.le (-m)]

/-- The basic transported envelope is locally dominated by the power 9/2. -/
theorem Weighted.localTail (h : Weighted ε T U B F) (hε : 0 < ε) (hB : 0 ≤ B) :
    LocalTail T U (9 / 2) F := by
  apply localTail_of_narrow (j := decayP) hε (by norm_num [decayP]) (by norm_num) hB
  simpa only [neg_div, Control, Fluid.envelope] using h.bound

/-- A larger exponent gives domination by any smaller power. -/
theorem LocalTail.weaken (hf : LocalTail T U m F) (hj : j ≤ m) :
    LocalTail T U j F := by
  intro p hp
  obtain ⟨C,hC,hc⟩ := hf p hp
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with q hq
  intro z
  exact (hq z).trans (mul_le_mul_of_nonneg_left (decay_mono hj z) hC.le)

/-- Joint continuity of the density away from the focus. -/
theorem LocalTail.density (hf : LocalTail T U m F) (hm : 3 < m)
    (h : Joint (Icc 0 U) F) : Joint (regularTimes T U) (fun t x _ => rho F t x) := by
  intro p hp
  obtain ⟨C,hC,hc⟩ := hf p hp
  refine continuousWithinAt_of_dominated (F := fun (q : ℝ × Phase) z => F q.1 q.2.1 z)
    ?_ ?_ ((integrable_bracket hm).const_mul C) ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact (h.measurable hq.1.1 q.2.1).aestronglyMeasurable
  · filter_upwards [hc] with q hq
    exact ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hq z
  · refine ae_of_all _ fun z => ?_
    exact ContinuousOn.comp h (s := regularTimes T U ×ˢ univ) (f := fun q : ℝ × Phase => (q.1, q.2.1, z)) (by fun_prop)
      (fun _ hq => ⟨hq.1.1,trivial⟩) p hp

/-- Energy conservation transfers a pair of polynomial tails to the
variable integrated in the gain. -/
theorem polynomial_product (hm : 0 ≤ m) (v : Vel) (p : CollisionSpace) :
    bracket (postV v p.1 p.2.val) ^ (-m) * bracket (postW v p.1 p.2.val) ^ (-m) ≤
      bracket p.1 ^ (-m) := by
  let u := postV v p.1 p.2.val
  let z := postW v p.1 p.2.val
  have hσ : ‖p.2.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using p.2.property
  have he : ‖u‖ ^ 2 + ‖z‖ ^ 2 = ‖v‖ ^ 2 + ‖p.1‖ ^ 2 :=
    collision_energy v p.1 p.2.val hσ
  have hb : bracket p.1 ≤ bracket u * bracket z := by
    apply le_of_sq_le_sq _ (mul_nonneg (bracket_pos _).le (bracket_pos _).le)
    rw [mul_pow, bracket_sq, bracket_sq, bracket_sq]
    nlinarith only [he, sq_nonneg ‖v‖, mul_nonneg (sq_nonneg ‖u‖) (sq_nonneg ‖z‖)]
  rw [← Real.mul_rpow (bracket_pos _).le (bracket_pos _).le]
  exact Real.rpow_le_rpow_of_nonpos (bracket_pos _) hb (neg_nonpos.mpr hm)

/-- Joint continuity of the gain away from the focus. -/
theorem LocalTail.gain (hf : LocalTail T U m F) (hg : LocalTail T U m G) (hm : 3 < m)
    (h : Joint (Icc 0 U) F) (k : Joint (Icc 0 U) G) :
    Joint (regularTimes T U) (fun t x v => Qplus (F t x) (G t x) v) := by
  intro p hp
  obtain ⟨C,hC,hc⟩ := hf p hp
  obtain ⟨D,hD,hd⟩ := hg p hp
  refine continuousWithinAt_of_dominated (F := fun q : ℝ × Phase =>
    QplusTerm (F q.1 q.2.1) (G q.1 q.2.1) q.2.2) ?_ ?_
    (((integrable_bracket hm).comp_fst scattering).const_mul (C * D)) ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact (measurable_term (h.measurable hq.1.1 q.2.1) (k.measurable hq.1.1 q.2.1)
      q.2.2).aestronglyMeasurable
  · filter_upwards [hc,hd] with q hq hr
    refine ae_of_all _ fun w => ?_
    rw [Real.norm_eq_abs, QplusTerm, abs_mul]
    refine (mul_le_mul (hq _) (hr _) (abs_nonneg _)
      ((abs_nonneg _).trans (hq _))).trans ?_
    rw [mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_left (polynomial_product (by linarith) _ _) (by positivity)
  · refine ae_of_all _ fun w => ?_
    exact (ContinuousOn.comp h (s := regularTimes T U ×ˢ univ) (f := fun q : ℝ × Phase =>
      (q.1, q.2.1, postV q.2.2 w.1 w.2.val)) (by unfold postV; fun_prop)
        (fun _ hq => ⟨hq.1.1,trivial⟩) p hp).mul
      (ContinuousOn.comp k (s := regularTimes T U ×ˢ univ) (f := fun q : ℝ × Phase =>
        (q.1, q.2.1, postW q.2.2 w.1 w.2.val)) (by unfold postW; fun_prop)
          (fun _ hq => ⟨hq.1.1,trivial⟩) p hp)

end BoltzmannBlowup.Fluid.Mild
