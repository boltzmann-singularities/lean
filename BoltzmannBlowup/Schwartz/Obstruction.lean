module

public import BoltzmannBlowup.Criterion.LogTail
public import BoltzmannBlowup.Data.VelocitySupremum
public import BoltzmannBlowup.Focused
public import BoltzmannBlowup.Interpolation.Initial
public import BoltzmannBlowup.Schwartz.Weight

/-!
# The critical velocity weight and the obstruction from higher weights

In the last paragraph of Remark 3 (`rem:schwartz`), the solution of
Theorem 1 has small critical time integral although its datum has
infinite supremum at every larger exponent. We state both claims
for pointwise suprema in `focused_weight_obstruction`. The elementary
implication `velocitySup_tendsto_of_frequency` shows that the first
limit in `eq:sing` (1.3) forces divergence of every higher weighted
norm. For Schwartz data, `schwartz_moment_growth` shows that even the
moment of the spatial supremum in (1.5) must grow from a finite value
to infinity, assuming only nonnegativity at the origin before time one.
For the small-data solutions of the remark, all higher velocity
weights are propagated by `schwartz_velocity_propagation`. This uses
the characteristic estimate directly within the class of the remark.
It does not invoke the cited continuation criterion for other solutions.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace BoltzmannBlowup

/-- The extended pointwise supremum of the absolute value with a velocity
weight, for comparison with the essential supremum `velocitySup`. -/
def velocityPeak (p : ℝ) (g : Vel → Vel → ℝ) : ℝ≥0∞ :=
  ⨆ z : Vel × Vel, ‖bracket z.2 ^ p * g z.1 z.2‖ₑ

/-- On continuous phase slices the pointwise and essential suprema agree. -/
theorem velocityPeak_eq_velocitySup (p : ℝ) {g : Vel → Vel → ℝ}
    (hg : Continuous (Function.uncurry g)) : velocityPeak p g = velocitySup p g := by
  let G := fun z : Vel × Vel => bracket z.2 ^ p * g z.1 z.2
  have hG : Continuous G :=
    ((bracket_contDiff.continuous.comp continuous_snd).rpow_const
      (fun z => Or.inl (bracket_pos z.2).ne')).mul hg
  let μ : Measure (Vel × Vel) := volume.prod volume
  change (⨆ z, ‖G z‖ₑ) = eLpNorm G ∞ μ
  rw [eLpNorm_exponent_top hG.aestronglyMeasurable]
  refine le_antisymm (iSup_le fun z => ?_)
    (eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun z => le_iSup (fun y => ‖G y‖ₑ) z))
  exact (isClosed_le hG.eNorm continuous_const).closure_subset
    (Measure.dense_of_ae (ae_le_eLpNormEssSup (f := G) (μ := μ)) z)

/-- Both assertions about the actual example in the last paragraph of
Remark 3. The time integrand is measurable and finite, and all higher
initial suprema are infinite, including for arbitrarily small amplitudes. -/
theorem focused_weight_obstruction (k : Kernel) {d : ℝ} (hd : 0 < d)
    (hs : d ≤ SmallData.threshold) :
    (∀ t ≥ 0, velocityPeak (degree k) (focused k d t) ≤ ENNReal.ofReal (2*d)) ∧
    IntegrableOn (fun t => (velocityPeak (degree k) (focused k d t)).toReal) (Icc (0 : ℝ) 1) ∧
    (∫⁻ t in Icc (0 : ℝ) 1, velocityPeak (degree k) (focused k d t)) ≤ ENNReal.ofReal (2*d) ∧
    (∫ t in Icc (0 : ℝ) 1, (velocityPeak (degree k) (focused k d t)).toReal) ≤ 2*d ∧
    ∀ η : ℝ, 0 < η → velocityPeak (degree k + η) (datum k d) = ⊤ := by
  have hf := focused_isMildFixedPoint k hd hs
  have hc := hf.continuousOn_global hd hs
  have he (t : ℝ) (ht : 0 ≤ t) :
      velocityPeak (degree k) (focused k d t) = velocitySup (degree k) (focused k d t) := by
    apply velocityPeak_eq_velocitySup
    exact hc.comp_continuous (f := fun z : Vel × Vel => (t,z))
      (by fun_prop) (fun _ => ⟨ht,mem_univ _⟩)
  have hb (t : ℝ) (ht : 0 ≤ t) :
      velocityPeak (degree k) (focused k d t) ≤ ENNReal.ofReal (2*d) :=
    (he t ht).trans_le (hf.1.critical_supremum_le t)
  have he' : (fun t => (velocitySup (degree k) (focused k d t)).toReal) =ᵐ[
      volume.restrict (Icc (0 : ℝ) 1)] fun t => (velocityPeak (degree k) (focused k d t)).toReal :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => congrArg ENNReal.toReal (he t ht.1).symm
  obtain ⟨hi,h⟩ := hf.critical_supremum_integral
  refine ⟨hb,hi.integrable.congr he',?_,(integral_congr_ae he').symm.trans_le h,fun η hη => ?_⟩
  · refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (2*d))
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hb t ht.1)).trans_eq ?_
    rw [setLIntegral_const,Real.volume_Icc,sub_zero,ENNReal.ofReal_one,mul_one]
  · rw [velocityPeak_eq_velocitySup (g := datum k d) _ (datum_smooth k d).continuous]
    exact datum_supercritical_supremum k hd hη

/-- Every polynomial velocity weight is bounded initially for a Schwartz datum. -/
theorem schwartz_velocitySup_lt_top (g : SchwartzMap (Vel × Vel) ℝ) (p : ℝ) :
    velocitySup p (fun x v => g (x,v)) < ⊤ := by
  let n := ⌈p⌉₊
  let C := (2 : ℝ)^n * ((Finset.Iic (n,0)).sup fun m : ℕ × ℕ =>
    SchwartzMap.seminorm ℝ m.1 m.2) g
  rw [← velocityPeak_eq_velocitySup _ (show Continuous (Function.uncurry (fun x v => g (x,v))) from
    g.continuous)]
  refine lt_of_le_of_lt (b := ENNReal.ofReal C) (iSup_le fun z => ?_) ENNReal.ofReal_lt_top
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n,0))
    (k := n) (n := 0) le_rfl le_rfl g z
  rw [norm_iteratedFDeriv_zero] at h
  have h₁ : 1 ≤ bracket z.2 := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have h₂ : bracket z.2 ≤ 1 + ‖z‖ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le z) 2,norm_nonneg z]
  have h₃ := Real.rpow_le_rpow_of_exponent_le h₁ (show p ≤ (n : ℝ) from Nat.le_ceil _)
  rw [Real.rpow_natCast] at h₃
  rw [Real.eNorm_eq_ofReal_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos (bracket_pos _) _)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
    (h₃.trans (pow_le_pow_left₀ (bracket_pos _).le h₂ _)) (abs_nonneg _)).trans h)

/-- A bounded supercritical velocity weight controls the frequency
at that same instant. No kinetic evolution or envelope is assumed. -/
theorem frequency_le_of_velocitySup (k : Kernel) {f : Gas} {t η : ℝ} (hη : 0 < η)
    (hc : Continuous (Function.uncurry (f t))) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hb : velocitySup (degree k + η) (f t) ≤ A) :
    Integrable (fun v => speed k v * f t 0 v) ∧
    frequency k f t ≤
      ∫ v : Vel, A.toReal * (1 + ‖v‖ ^ 2) ^ (-(3 + η) / 2) := by
  have hdim : (Module.finrank ℝ Vel : ℝ) < 3 + η := by
    rw [show Module.finrank ℝ Vel = 3 by simp [Vel]]
    push_cast
    exact lt_add_of_pos_right _ hη
  have hi : Integrable (fun v : Vel => A.toReal * (1 + ‖v‖ ^ 2) ^ (-(3 + η) / 2)) :=
    (integrable_rpow_neg_one_add_norm_sq hdim).const_mul A.toReal
  rw [← velocityPeak_eq_velocitySup _ hc] at hb
  have h (v : Vel) :
      ‖speed k v * f t 0 v‖ ≤ A.toReal * (1 + ‖v‖ ^ 2) ^ (-(3 + η) / 2) := by
    have hV := bracket_pos v
    have hP := Real.rpow_pos_of_pos hV (degree k + η)
    have hp : ‖bracket v ^ (degree k + η) * f t 0 v‖ₑ ≤ A :=
      (le_iSup (fun z : Vel × Vel => ‖bracket z.2 ^ (degree k + η) * f t z.1 z.2‖ₑ) (0,v)).trans hb
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_iff_le_toReal hA, abs_mul,abs_of_pos hP] at hp
    have hs := speed_le_moment_weight k v
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (speed_nonneg k v)]
    refine (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans ?_
    rw [Real.rpow_div_two_eq_sqrt _ (show 0 ≤ 1 + ‖v‖ ^ 2 by positivity)]
    change _ ≤ A.toReal * bracket v ^ (-(3+η))
    rw [Real.rpow_neg hV.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hV _),
      mul_right_comm,← Real.rpow_add hV, show k.γ+(3+η) = degree k + η by unfold degree; ring]
    exact hp
  have hm : Continuous (f t 0) := hc.comp (continuous_const.prodMk continuous_id)
  refine ⟨hi.mono' ((speed_measurable k).mul hm.measurable).aestronglyMeasurable (Eventually.of_forall h),?_⟩
  exact (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hi (Eventually.of_forall h))

/-- In particular an origin singularity in (1.3) would require every
supercritical velocity norm to diverge as time tends to one. -/
theorem velocitySup_tendsto_of_frequency (k : Kernel) {f : Gas} {η : ℝ} (hη : 0 < η)
    (hc : ∀ t ∈ Ioo (0 : ℝ) 1, Continuous (Function.uncurry (f t)))
    (h : Tendsto (frequency k f) (𝓝[<] (1 : ℝ)) atTop) :
    Tendsto (fun t => velocitySup (degree k + η) (f t)) (𝓝[<] (1 : ℝ)) (𝓝 ⊤) := by
  refine tendsto_order.mpr ⟨fun A hA => ?_, fun _ h' => (not_top_lt h').elim⟩
  have ht : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  filter_upwards [ht,h.eventually (eventually_gt_atTop
    (∫ v : Vel, A.toReal * (1 + ‖v‖ ^ 2) ^ (-(3 + η) / 2)))] with t ht hb
  exact lt_of_not_ge (fun h' => hb.not_ge (frequency_le_of_velocitySup k hη (hc t ht) hA.ne h').2)

/-- For any candidate with Schwartz initial data, the divergent moment
in (1.3) would force an increase from finite initial values to infinity
in every supercritical velocity norm. -/
theorem schwartz_weight_growth (k : Kernel) {f : Gas} {g : SchwartzMap (Vel × Vel) ℝ}
    (hg : ∀ x v, f 0 x v = g (x,v))
    (hc : ∀ t ∈ Ioo (0 : ℝ) 1, Continuous (Function.uncurry (f t)))
    (h : Tendsto (frequency k f) (𝓝[<] (1 : ℝ)) atTop) (η : ℝ) (hη : 0 < η) :
    velocitySup (degree k + η) (f 0) < ⊤ ∧
    Tendsto (fun t => velocitySup (degree k + η) (f t)) (𝓝[<] (1 : ℝ)) (𝓝 ⊤) := by
  refine ⟨?_,velocitySup_tendsto_of_frequency k hη hc h⟩
  rw [show f 0 = fun x v => g (x,v) from funext (fun x => funext (hg x))]
  exact schwartz_velocitySup_lt_top g _

/-- To obtain (1.3) from a Schwartz datum, the solution would have to
create a divergent moment dynamically. Here the instantaneous version
of the moment in (1.5) tends to infinity from a finite initial value.
Only nonnegativity at the spatial origin is needed for this implication. -/
theorem schwartz_moment_growth (k : Kernel) {f : Gas} {g : SchwartzMap (Vel × Vel) ℝ}
    (hg : ∀ x v, f 0 x v = g (x,v))
    (hn : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v, 0 ≤ f t 0 v)
    (h : Tendsto (frequency k f) (𝓝[<] (1 : ℝ)) atTop) :
    supMoment k (spaceSup (f 0)) < ⊤ ∧
    Tendsto (fun t => supMoment k (spaceSup (f t))) (𝓝[<] (1 : ℝ)) (𝓝 ⊤) := by
  constructor
  · let p := degree k + 1
    let a := fun x v => g (x,v)
    have hb : velocityPeak p a < ⊤ :=
      (velocityPeak_eq_velocitySup p (g := a) g.continuous).trans_lt
        (schwartz_velocitySup_lt_top g p)
    apply supMoment_lt_top_of_extra_power k zero_lt_one (ENNReal.toReal_nonneg (a := velocityPeak p a))
    intro x v
    have hv := Real.rpow_pos_of_pos (bracket_pos v) p
    have hu : ‖bracket v ^ p * g (x,v)‖ₑ ≤ velocityPeak p a :=
      le_iSup (fun z : Vel × Vel => ‖bracket z.2 ^ p * a z.1 z.2‖ₑ) (x,v)
    rw [Real.eNorm_eq_ofReal_abs,ENNReal.ofReal_le_iff_le_toReal hb.ne] at hu
    rw [hg,le_div_iff₀ hv,mul_comm]
    exact (le_abs_self _).trans hu
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (ENNReal.tendsto_ofReal_nhds_top.mpr h) tendsto_const_nhds ?_
      (Eventually.of_forall fun _ => le_top)
    have ht : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
    filter_upwards [ht] with t ht
    have hp : 0 ≤ᵐ[volume] (fun v => speed k v * f t 0 v) :=
      ae_of_all _ fun v => mul_nonneg (speed_nonneg k v) (hn t ht v)
    by_cases hi : Integrable (fun v => speed k v * f t 0 v)
    · rw [frequency,ofReal_integral_eq_lintegral_ofReal hi hp]
      refine lintegral_mono fun v => ?_
      rw [ENNReal.ofReal_mul (speed_nonneg k v)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (speed_le_moment_weight k v))
        (le_spaceSup _ _ _)
    rw [frequency,integral_undef hi,ENNReal.ofReal_zero]
    exact bot_le

/-- All polynomial velocity norms of a solution in Remark 3 with Schwartz
initial data are uniformly bounded on the entire time half-line. -/
theorem schwartz_velocity_propagation {k : Kernel} {d : ℝ} {a : Vel → Vel → ℝ} {f : Gas}
    (hd : 0 < d) (hs : d ≤ SmallData.threshold)
    (ha : AdmissibleDatum k d a) (hf : IsPositiveSolution k d a f)
    {g : SchwartzMap (Vel × Vel) ℝ} (hg : ∀ z, g z = a z.1 z.2)
    (p : ℝ) : (⨆ t : Ici (0 : ℝ), velocitySup p (f t)) < ⊤ := by
  have hc := hf.continuousOn ha hd hs
  have hi : ∀ x v, 0 ≤ g (x,v) ∧ g (x,v) ≤ d * envelope k 0 x v := by
    intro x v
    rw [hg]
    exact ha.bound x v
  have h : Schwartz.Solution k d g (Regular.moving f) := by
    refine ⟨hd,hs,initial_schwartz_diff hi,?_,?_,?_⟩
    · exact hc.comp (f := fun q : ℝ × Regular.Phase => (q.1,q.2.1 + q.1 • q.2.2,q.2.2))
        (by fun_prop) (fun _ hq => ⟨hq.1,mem_univ _⟩)
    · intro t _ z
      have hy : focusY t (z.1 + t • z.2) z.2 = Regular.Y z := by
        unfold focusY Regular.Y
        module
      rw [Regular.moving,abs_of_nonneg (hf.1.nonneg ..)]
      simpa only [envelope,hy,Schwartz.weight,neg_one_mul] using hf.1.le t (z.1 + t • z.2) z.2
    · intro t ht z
      simp only [Regular.collision, Pi.sub_apply, Regular.outgoing_eq, Regular.incoming_eq,
        Regular.moving, hg]
      exact hf.equation_initial ht z.1 z.2
  let n := ⌈p⌉₊
  obtain ⟨C,hC,hb⟩ := h.velocity n
  refine lt_of_le_of_lt (b := ENNReal.ofReal C) (iSup_le fun t => ?_) ENNReal.ofReal_lt_top
  have hct : Continuous (Function.uncurry (f t)) :=
    hc.comp_continuous (f := fun z : Vel × Vel => ((t : ℝ),z))
      (by fun_prop) (fun _ => ⟨t.property,mem_univ _⟩)
  rw [← velocityPeak_eq_velocitySup p hct]
  refine iSup_le (fun z => ?_)
  let y : Regular.Phase := (z.1 - (t : ℝ) • z.2, z.2)
  have h₁ : bracket z.2 ^ p ≤ Schwartz.energy y ^ n := by
    refine (Real.rpow_le_rpow_of_exponent_le (Regular.bracket_one _) (Nat.le_ceil p)).trans ?_
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (bracket_pos _).le
      (le_self_pow₀ (Regular.bracket_one z.2) (by norm_num : (2 : ℕ) ≠ 0)) _
  have h₂ : Schwartz.weight k (1/4) y ≤ 1 :=
    (mul_le_of_le_one_left (Real.exp_pos _).le (profile_le_one k _)).trans
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)))
  have h₃ : |f t z.1 z.2| * Schwartz.energy y ^ n ≤ C := by
    have hu := (hb t t.property y).trans (mul_le_of_le_one_right hC h₂)
    simpa only [Regular.diff,Regular.moving,y,sub_add_cancel] using hu
  rw [Real.eNorm_eq_ofReal_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos (bracket_pos _) _),mul_comm]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)).trans h₃)

end BoltzmannBlowup
