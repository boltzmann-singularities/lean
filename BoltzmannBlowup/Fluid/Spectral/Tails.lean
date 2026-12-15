module

public import BoltzmannBlowup.Fluid.Spectral.Grazing
public import BoltzmannBlowup.Fluid.Spectral.Localized

/-!
# Uniform approximation of the mixed collision product

For Remark 4 after `sec:conclude`, the two Maxwellian tails each
cost their L² size. Once the two velocities bearing Maxwellian factors
are bounded, a large relative speed forces small deflection. The cap
estimate applies to the remaining error.
The main declaration is `uniform_cutoff`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace BoltzmannBlowup.Fluid.Spectral

open Energy (SquareBound collisionVolume beforePair afterPair before_preserving after_preserving)

variable {τ R : ℝ} {f : Vel → ℝ}

/-- The square root of the Maxwellian outside the velocity ball. -/
private def tail (R : ℝ) := (ball (0 : Vel) R)ᶜ.indicator sqrtM

private theorem small_tail (hτ : 0 < τ) :
    ∃ R > (0 : ℝ), SquareBound volume (tail R) (τ ^ 2) := by
  have h : Tendsto (fun R : ℝ => ∫ v, (ball (0 : Vel) R)ᶜ.indicator M v)
      atTop (𝓝 (∫ _ : Vel, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence M
      (.of_forall fun _ => (integrable_M.indicator measurableSet_ball.compl).aestronglyMeasurable)
      _ integrable_M
    · refine .of_forall fun v => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop ‖v‖] with R hR
      simp [mem_ball,hR]
    · exact .of_forall fun _ => .of_forall fun v =>
        (norm_indicator_le_norm_self M v).trans (Real.norm_of_nonneg (M_pos v).le).le
  rw [integral_zero] at h
  obtain ⟨R,hR,hb⟩ := ((eventually_gt_atTop 0).and
    (h.eventually (gt_mem_nhds (pow_pos hτ 2)))).exists
  refine ⟨R,hR,SquareBound.of_le (continuous_sqrtM.measurable.indicator
    measurableSet_ball.compl) (integrable_M.indicator measurableSet_ball.compl)
    (ae_of_all _ fun v => ?_) hb.le⟩
  simp only [tail,indicator]
  split <;> simp [sqrtM_sq]

private theorem grazing_square (τ : ℝ) (hf : SquareBound volume f 1) :
    SquareBound collisionVolume ((grazing τ).indicator (incoming f)) (τ ^ 2) := by
  let H (q : Vel × Vel) := f q.1 ^ 2 * M q.2
  have hm : Measurable H := ((hf.meas.comp measurable_fst).pow_const 2).mul
    (continuous_M.measurable.comp measurable_snd)
  have hi : Integrable H (volume.prod volume) := hf.int.mul_prod integrable_M
  have hle : (∫ q, H q ∂volume.prod volume) ≤ 1 := by
    unfold H
    rw [integral_prod_mul (fun v => f v ^ 2) M,integral_M,mul_one]
    exact hf.le
  refine SquareBound.of_le ((incoming_meas hf.meas).indicator (grazing_meas τ))
    ((before_preserving.integrable_comp_of_integrable hi).indicator (grazing_meas τ))
    (ae_of_all _ fun p => ?_) ?_
  · simp only [indicator,incoming,Function.comp_apply,H,beforePair]
    split <;> simp [mul_pow,sqrtM_sq]
  · exact (grazing_integral τ hm hi (fun _ => mul_nonneg (sq_nonneg _) (M_pos _).le)).trans
      (mul_le_of_le_one_right (sq_nonneg _) hle)

private theorem outside {p : Vel × CollisionSpace} (hτ : 0 < τ) (hR : 0 < R)
    (hp : p ∉ region (R + 2 * R / τ) (2 * R / τ)) :
    p.2.1 ∈ (ball (0:Vel) R)ᶜ ∨ (afterPair p).1 ∈ (ball (0:Vel) R)ᶜ ∨ p ∈ grazing τ := by
  simp only [mem_compl_iff,mem_ball,dist_zero_right]
  refine or_iff_not_imp_left.mpr fun hw => or_iff_not_imp_left.mpr fun hu => ?_
  have hw' := not_not.mp hw
  have hu' := not_not.mp hu
  have hd : 2 * R / τ < ‖p.1 - p.2.1‖ := by
    by_contra! he
    exact hp ⟨by linarith [norm_le_norm_sub_add p.1 p.2.1],he⟩
  refine ⟨lt_trans (by positivity) hd,?_⟩
  have he : p.1 - (afterPair p).2 = (afterPair p).1 - p.2.1 := by
    have h : (afterPair p).1 + (afterPair p).2 = p.1 + p.2.1 :=
      collision_momentum p.1 p.2.1 p.2.2
    rw [sub_eq_sub_iff_add_eq_add,← h]
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith [(div_lt_iff₀ hτ).mp hd])

private theorem small_product {u v : Vel × CollisionSpace → ℝ} (hτ : 0 < τ)
    (hu : SquareBound collisionVolume u 1) (hv : SquareBound collisionVolume v (τ ^ 2)) :
    (∫ p, |u p * v p| ∂collisionVolume) ≤ τ := by
  have ha {g : Vel × CollisionSpace → ℝ} {A : ℝ} (hg : SquareBound collisionVolume g A) :
      SquareBound collisionVolume (fun p => |g p|) A :=
    ⟨continuous_abs.measurable.comp hg.meas,by simpa only [sq_abs] using hg.int,by simpa only [sq_abs] using hg.le⟩
  simp_rw [abs_mul]
  exact le_of_sq_le_sq ((ha hu).unit_pair (ha hv)) hτ.le

private theorem remainder {A D : ℝ} {u v w : Vel × CollisionSpace → ℝ}
    (hτ : 0 < τ) (hf : SquareBound volume f 1)
    (hu : SquareBound collisionVolume u (τ ^ 2)) (hv : SquareBound collisionVolume v (τ ^ 2))
    (hw : SquareBound collisionVolume w (τ ^ 2))
    (ho : ∀ p ∉ region A D, u p = incoming f p ∨ v p = outgoing f p ∨ w p = incoming f p) :
    |cross f - localized A D f| ≤ 3 * τ := by
  have h : SquareBound collisionVolume (incoming f) 1 :=
    ⟨incoming_meas hf.meas,(incoming_memLp hf.memLp).integrable_sq,
      (incoming_energy hf.meas).trans_le hf.le⟩
  have g : SquareBound collisionVolume (outgoing f) 1 :=
    ⟨outgoing_meas hf.meas,(outgoing_memLp hf.memLp).integrable_sq,
      (outgoing_energy hf.meas).trans_le hf.le⟩
  let H (p) := incoming f p * outgoing f p
  let J (p) := |outgoing f p * u p| + |incoming f p * v p|
  have hJ : Integrable J collisionVolume := (g.mul hu).abs.add (h.mul hv).abs
  have hH : Integrable H collisionVolume := h.mul g
  unfold cross localized
  rw [← integral_sub hH (hH.indicator (region_meas A D))]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono (hH.sub (hH.indicator (region_meas A D))).abs
    (hJ.add (g.mul hw).abs) ?_).trans ?_
  · intro p
    simp only [Pi.add_apply,Pi.sub_apply,J,H]
    by_cases hp : p ∈ region A D
    · rw [indicator_of_mem hp,sub_self,abs_zero]
      positivity
    rw [indicator_of_notMem hp,sub_zero]
    rcases ho p hp with he | he | he
    · rw [he,mul_comm (incoming f p)]
      linarith [abs_nonneg (incoming f p * v p),abs_nonneg (outgoing f p * w p)]
    · rw [he]
      linarith [abs_nonneg (outgoing f p * u p),abs_nonneg (outgoing f p * w p)]
    · rw [he,mul_comm (incoming f p)]
      linarith [abs_nonneg (outgoing f p * u p),abs_nonneg (incoming f p * v p)]
  · simp only [Pi.add_apply]
    rw [integral_add hJ (g.mul hw).abs,integral_add (g.mul hu).abs (h.mul hv).abs]
    linarith [small_product hτ g hu,small_product hτ h hv,small_product hτ g hw]

/-- A single cutoff gives a uniform approximation to the mixed form
on the full velocity L² unit ball. -/
theorem uniform_cutoff (hτ : 0 < τ) :
    ∃ A D : ℝ, 0 < D ∧ ∀ {f : Vel → ℝ}, SquareBound volume f 1 →
      |cross f - localized A D f| ≤ 3 * τ := by
  obtain ⟨R,hR,ht⟩ := small_tail hτ
  refine ⟨R + 2 * R / τ,2 * R / τ,by positivity,fun {f} hf => ?_⟩
  have hu := (hf.tensor ht).comp before_preserving
  have hv := (ht.tensor hf).comp after_preserving
  rw [one_mul] at hu
  rw [mul_one] at hv
  refine remainder hτ hf hu hv (grazing_square τ hf) fun p hp => ?_
  rcases outside hτ hR hp with h | h | h
  · exact Or.inl (by simp only [tail,beforePair,indicator_of_mem h,incoming])
  · exact Or.inr (Or.inl (by simp only [tail,indicator_of_mem h,outgoing]))
  · exact Or.inr (Or.inr (indicator_of_mem h _))

end BoltzmannBlowup.Fluid.Spectral
