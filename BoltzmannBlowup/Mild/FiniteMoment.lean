module

public import BoltzmannBlowup.Mild.Classical
public import BoltzmannBlowup.Moment.Defs
public import BoltzmannBlowup.Comparison.Weight

/-!
# Classical transport through the focusing time for a finite moment

For Remark 3 (`rem:schwartz`), a finite left side of (1.5), `eq:moment`,
provides an integrable majorant for the frequency at all times. The
static gain estimate in (2.2) handles the other term. We prove
`IsPositiveSolution.derivWithin_of_moment` and the ordinary derivative
`IsPositiveSolution.deriv_origin_of_moment` used in (1.6), `eq:truncation`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BoltzmannBlowup

variable {k : Kernel} {d R : ℝ} {a : Vel → Vel → ℝ} {f : Gas}

/-- Continuity at fixed time and position, including the focusing slice. -/
theorem FutureContinuous.velocity (hc : FutureContinuous f) (t : ℝ) (ht : 0 ≤ t) (x : Vel) :
    Continuous (f t x) := by
  exact continuousOn_univ.mp (ContinuousOn.comp
    (f := fun v : Vel => (t,x,v)) hc (by fun_prop) fun _ _ => ⟨ht,mem_univ _⟩)

/-- Evaluation at any continuous spatial path and fixed velocity. -/
theorem FutureContinuous.path (hc : FutureContinuous f) {X : ℝ → Vel}
    (hX : Continuous X) (v : Vel) : ContinuousOn (fun t => f t (X t) v) (Ici 0) :=
  ContinuousOn.comp (f := fun t : ℝ => (t,X t,v)) hc (by fun_prop)
    fun _ ht => ⟨ht,mem_univ _⟩

/-- The gain stays continuous along any continuous path, even at time one. -/
theorem GasBall.gain_continuous_path (hf : GasBall k R f) (hc : FutureContinuous f)
    {X : ℝ → Vel} (hX : Continuous X) (v : Vel) :
    ContinuousOn (fun t => gain k f f t (X t) v) (Ici 0) := by
  refine continuousOn_of_dominated
    (fun t _ => (hf.gain_integrable t (X t) v).aestronglyMeasurable)
    (fun t _ => ae_of_all _ fun z => ?_)
    ((static_gain_all k v).1.const_mul (R * R)) (ae_of_all _ fun z => ?_)
  · refine (gainTerm_bound k (f := f) (g := f) (hf.abs_le t (X t)) (hf.abs_le t (X t))
      v z).trans (mul_le_mul_of_nonneg_left ?_ (mul_self_nonneg _))
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (envelope_le_profile _ _ _ _) (envelope_le_profile _ _ _ _)
        (envelope_pos _ _ _ _).le (profile_pos _ _).le) (Real.rpow_nonneg (norm_nonneg _) _)
  · exact continuousOn_const.mul ((hc.path hX _).mul (hc.path hX _))

/-- Pointwise comparison to a real integrable majorant for the loss. -/
theorem GasBall.loss_majorant_of_moment (hf : GasBall k R f) (hc : FutureContinuous f)
    (hM : supMoment k (futureSup f) < ⊤) (v : Vel) :
    ∃ B : Vel → ℝ, Integrable B ∧ ∀ t ≥ 0, ∀ x w : Vel, ‖‖v - w‖ ^ k.γ * f t x w‖ ≤ B w := by
  let m := fun w => ENNReal.ofReal (bracket w ^ k.γ) * futureSup f w
  have hm : Measurable m :=
    (show Measurable (fun w => bracket w ^ k.γ) by unfold bracket; fun_prop).ennreal_ofReal.mul
      (futureSup_measurable hc.velocity)
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hM.ne
  refine ⟨_, hi.const_mul (2 * bracket v ^ k.γ), fun t ht x w => ?_⟩
  have hw : 0 ≤ bracket w ^ k.γ := Real.rpow_nonneg (bracket_pos _).le _
  have hv : 0 ≤ bracket v ^ k.γ := Real.rpow_nonneg (bracket_pos _).le _
  have hfin : futureSup f w ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (b := ENNReal.ofReal R) ?_
    exact iSup_le fun u => iSup_le fun y => ENNReal.ofReal_le_ofReal (hf.le_radius u y w)
  have hb := (ENNReal.ofReal_le_iff_le_toReal hfin).mp (le_futureSup f ht x w)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (hf.nonneg _ _ _))]
  simp only [m, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw, ← mul_assoc]
  exact mul_le_mul (Comparison.speed_le_product k v w) hb (hf.nonneg _ _ _) (by positivity)

/-- At finite moment the loss exists at every time, also at the origin at time one. -/
theorem GasBall.loss_integrable_of_moment (hf : GasBall k R f) (hc : FutureContinuous f)
    (hM : supMoment k (futureSup f) < ⊤) {t : ℝ} (ht : 0 ≤ t) (x v : Vel) :
    Integrable (fun w : Vel => ‖v - w‖ ^ k.γ * f t x w) := by
  obtain ⟨B,hi,hb⟩ := hf.loss_majorant_of_moment hc hM v
  exact hi.mono' (((show Continuous (fun w : Vel => ‖v - w‖ ^ k.γ) by
    fun_prop (disch := exact k.nonneg)).mul
      (hc.velocity t ht x)).aestronglyMeasurable) (ae_of_all _ (hb t ht x))

/-- With finite moment the collision frequency is continuous along any such path. -/
theorem GasBall.loss_continuous_path (hf : GasBall k R f) (hc : FutureContinuous f)
    (hM : supMoment k (futureSup f) < ⊤) {X : ℝ → Vel} (hX : Continuous X) (v : Vel) :
    ContinuousOn (fun t => loss k f t (X t) v) (Ici 0) := by
  obtain ⟨B,hi,hb⟩ := hf.loss_majorant_of_moment hc hM v
  exact continuousOn_of_dominated
    (fun t ht => (hf.loss_integrable_of_moment hc hM ht (X t) v).aestronglyMeasurable)
    (fun t ht => ae_of_all _ (hb t ht (X t))) hi
    (ae_of_all _ fun w => continuousOn_const.mul (hc.path hX w))

/-- The collision operator is continuous in time on every characteristic. -/
theorem GasBall.collision_continuous_of_moment (hf : GasBall k R f) (hc : FutureContinuous f)
    (hM : supMoment k (futureSup f) < ⊤) (y v : Vel) :
    ContinuousOn (fun t => collisionRhs k f t (y + t • v) v) (Ici 0) := by
  have hX : Continuous (fun t : ℝ => y + t • v) := by fun_prop
  exact (hf.gain_continuous_path hc hX v).sub
    ((hc.path hX v).mul (hf.loss_continuous_path hc hM hX v))

/-- The characteristic equation is classical on every finite slab in the finite
moment case. At the initial time this means the right derivative. -/
theorem IsPositiveSolution.derivWithin_of_moment (hf : IsPositiveSolution k d a f)
    (hc : FutureContinuous f) (hM : supMoment k (futureSup f) < ⊤)
    {t T : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (y v : Vel) :
    HasDerivWithinAt (fun s => f s (y + s • v) v)
      (collisionRhs k f t (y + t • v) v) (Icc 0 T) t := by
  let H := fun s : ℝ => collisionRhs k f s (y + s • v) v
  have hH : ContinuousOn H (Icc 0 T) :=
    (hf.1.collision_continuous_of_moment hc hM y v).mono Icc_subset_Ici_self
  have hi : IntegrableOn H (Icc 0 T) := hH.integrableOn_Icc
  have hmeas : StronglyMeasurableAtFilter H (𝓝[Icc 0 T] t) volume :=
    ⟨_, self_mem_nhdsWithin, hi.aestronglyMeasurable⟩
  have hInt : IntervalIntegrable H volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hi.mono_set (Icc_subset_Icc le_rfl ht.2))
  let : Fact (t ∈ Icc (0 : ℝ) T) := ⟨ht⟩
  have h := intervalIntegral.integral_hasDerivWithinAt_right hInt (s := Icc 0 T) hmeas (hH t ht)
  have he (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) :
      f u (y + u • v) v = a y v + ∫ r in (0 : ℝ)..u, H r := by
    rw [hf.equation_initial hu.1, intervalIntegral.integral_of_le hu.1, integral_Icc_eq_integral_Ioc]
    rfl
  exact (h.const_add (a y v)).congr he (he t ht)

/-- In particular the time derivative at the centre is a genuine derivative
at the focusing time, with both collision integrals finite. -/
theorem IsPositiveSolution.deriv_origin_of_moment (hf : IsPositiveSolution k d a f)
    (hc : FutureContinuous f) (hM : supMoment k (futureSup f) < ⊤) :
    HasDerivAt (fun t => f t 0 0) (gain k f f 1 0 0 - f 1 0 0 * frequency k f 1) 1 := by
  have h := hf.derivWithin_of_moment hc hM
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 2 by norm_num) 0 0
  simpa only [smul_zero, add_zero, collisionRhs, loss_origin] using
    h.hasDerivAt (Icc_mem_nhds zero_lt_one one_lt_two)

end BoltzmannBlowup
