module

public import Landau.Data.EntropyLog
public import Landau.Data.EntropyTrace
public import Landau.Conservation.Time

/-!
# Differentiating the entropy on pre-focusing time intervals

Section 4.1 of Theorem 1 (`theo:main`). The change to moving coordinates
eliminates transport from the entropy derivative. We differentiate under
the integral using a common bound on slopes on every compact time slab.
This includes the right derivative at the datum. Mass conservation
removes the additive constant log ε from the integrated test.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace Landau

private theorem abs_slope_le {T A : ℝ} {f df : ℝ → ℝ}
    (ht : T < 1) (hf : ∀ t ∈ Ico (0:ℝ) 1, HasDerivWithinAt f (df t) (Ico 0 1) t)
    (h : ∀ t ∈ Icc (0:ℝ) T, |df t| ≤ A)
    {a b : ℝ} (ha : a ∈ Icc (0:ℝ) T) (hb : b ∈ Icc (0:ℝ) T) (hab : a < b) :
    |slope f a b| ≤ A := by
  have hgt (t : ℝ) : HasDerivWithinAt (fun r => A * r) A (Icc 0 T) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul A).hasDerivWithinAt (s := Icc 0 T)
  have hsub : Icc (0:ℝ) T ⊆ Ico 0 1 := Icc_subset_Ico_right ht
  have hi := abs_sub_le_of_deriv_bound (convex_Icc _ _)
    (fun t h' => (hf t (hsub h')).mono hsub) (dg := fun _ => A) (fun t _ => hgt t) h ha hb hab.le
  rw [slope_def_field, abs_div, abs_of_pos (sub_pos.mpr hab), div_le_iff₀ (sub_pos.mpr hab), mul_sub]
  exact hi

/-- Differentiation under a phase integral including the initial endpoint.
The slab majorant may depend on its terminal time. -/
theorem hasDerivWithinAt_integral_Ico {F dF : ℝ → Phase → ℝ}
    (hF : ∀ r ∈ Ico (0:ℝ) 1, Integrable (F r) (volume.prod volume))
    (hd : ∀ r ∈ Ico (0:ℝ) 1, ∀ q, HasDerivWithinAt (fun t => F t q) (dF r q) (Ico 0 1) r)
    (hb : ∀ T ∈ Ico (0:ℝ) 1, ∃ H : Phase → ℝ, Integrable H (volume.prod volume) ∧
      ∀ q r, r ∈ Icc (0:ℝ) T → |dF r q| ≤ H q)
    {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    HasDerivWithinAt (fun r => ∫ q, F r q ∂volume.prod volume)
      (∫ q, dF t q ∂volume.prod volume) (Ico 0 1) t := by
  obtain ⟨T, htT, hT⟩ := exists_between ht.2
  obtain ⟨H,hHi,hH⟩ := hb T ⟨ht.1.trans htT.le, hT⟩
  let l := 𝓝[Ico 0 1 \ {t}] t
  let S := fun r (q : Phase) => slope (fun t => F t q) t r
  have he : ∀ᶠ r in l, r ∈ Ico (0:ℝ) 1 ∧ r ≠ t ∧ r < T := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds htT)]
      with r hr hr' using ⟨hr.1, hr.2, hr'⟩
  have hm : ∀ᶠ r in l, AEStronglyMeasurable (S r) (volume.prod volume) := by
    filter_upwards [he] with r hr
    simp only [S, slope_def_field]
    exact (((hF r hr.1).sub (hF t ht)).div_const _).aestronglyMeasurable
  have hb' : ∀ᶠ r in l, ∀ᵐ q ∂volume.prod volume, ‖S r q‖ ≤ H q := by
    filter_upwards [he] with r hr
    refine .of_forall fun q => ?_
    have hrt : r ∈ Icc (0:ℝ) T := ⟨hr.1.1,hr.2.2.le⟩
    have htt : t ∈ Icc (0:ℝ) T := ⟨ht.1,htT.le⟩
    unfold S
    rw [Real.norm_eq_abs]
    rcases hr.2.1.lt_or_gt with h | h
    · rw [slope_comm]
      exact abs_slope_le hT (fun u hu => hd u hu q) (hH q) hrt htt h
    · exact abs_slope_le hT (fun u hu => hd u hu q) (hH q) htt hrt h
  have hli := tendsto_integral_filter_of_dominated_convergence H hm hb' hHi
    (f := dF t) (.of_forall fun q => hasDerivWithinAt_iff_tendsto_slope.mp (hd t ht q))
  refine hasDerivWithinAt_iff_tendsto_slope.mpr (hli.congr' ?_)
  filter_upwards [he] with r hr
  simp only [S, slope_def_field, integral_div, integral_sub (hF r hr.1) (hF t ht)]

/-- Entropy density in the moving phase variables. -/
def movingEntropy (ε : ℝ) (g : ℝ → Phase → ℝ) (t : ℝ) (q : Phase) : ℝ :=
  ε * g t q * Real.log (ε * g t q)

/-- The differentiated entropy density with the logarithm normalised
by α. The amplitude ε in the collision term is unchanged. -/
def entropyDeriv (ε α : ℝ) (g : ℝ → Phase → ℝ) (t : ℝ) (q : Phase) : ℝ :=
  (1 + Real.log (α * g t q)) * (ε * movingRhs ε (1 - t) (g t) q)

/-- The integral on a physical phase slice equals the moving entropy integral. -/
theorem entropy_eq_moving (ε : ℝ) (g : ℝ → Phase → ℝ) (t : ℝ) :
    entropy (fun z : Phase => physical ε g t z.1 z.2) =
    ∫ q, movingEntropy ε g t q ∂volume.prod volume :=
  integral_flight_shear (1 - t) (movingEntropy ε g t)

namespace Controlled

open Conservation

variable {ε t α : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
include hg

/-- Finite entropy in moving coordinates on every pre-focusing slice. -/
theorem integrable_movingEntropy (ht : t ∈ Ico (0:ℝ) 1) :
    Integrable (movingEntropy ε g t) (volume.prod volume) := by
  have he := hg.pos
  have hc := (hg.smooth t ht).continuous
  have hm := (measurable_const (a := ε)).mul hc.measurable
  refine (integrable_entropyWeight.const_mul (ε * C 0 * entropyLogConst C ε)).mono'
    (hm.mul (Real.measurable_log.comp hm)).aestronglyMeasurable (.of_forall fun q => ?_)
  rw [movingEntropy, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos he]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hg.moving_value_le ht q) he.le)
    ((le_add_of_nonneg_left zero_le_one).trans (hg.abs_log_bound he ht q)) (abs_nonneg _) ?_).trans_eq ?_
  · exact mul_nonneg he.le (mul_nonneg (hg.const_pos _).le (P_pos _ _).le)
  · unfold entropyWeight
    ring

/-- The derivative of r log r has the expected form since the barrier is positive. -/
theorem movingEntropy_deriv (ht : t ∈ Ico (0:ℝ) 1) (q : Phase) :
    HasDerivWithinAt (fun r => movingEntropy ε g r q) (entropyDeriv ε ε g t q) (Ico 0 1) t := by
  have hd := (hg.equation ht q).const_mul ε
  have hp := mul_pos hg.pos (hg.moving_pos ht q)
  refine (hd.fun_mul (hd.log hp.ne')).congr_deriv ?_
  rw [mul_div_cancel₀ _ hp.ne']
  unfold entropyDeriv
  ring

/-- Inserting the logarithmic entropy test into any profile bound on the equation. -/
theorem entropyDeriv_le (hα : 0 < α) (ht : t ∈ Ico (0:ℝ) 1) (q : Phase) {M : ℝ}
    (h : |movingRhs ε (1 - t) (g t) q| ≤ M * P q.1 q.2) :
    |entropyDeriv ε α g t q| ≤ entropyLogConst C α * ε * M * entropyWeight q := by
  have hl : |1 + Real.log (α * g t q)| ≤ entropyLogConst C α * (bracket q.1 + bracket q.2) :=
    (abs_add_le 1 (Real.log (α * g t q))).trans (by
    rw [abs_one]; exact hg.abs_log_bound hα ht q)
  rw [entropyDeriv, abs_mul, abs_mul, abs_of_pos hg.pos]
  refine (mul_le_mul hl (mul_le_mul_of_nonneg_left h hg.pos.le)
    (mul_nonneg hg.pos.le (abs_nonneg _)) ((abs_nonneg _).trans hl)).trans_eq ?_
  unfold entropyWeight
  ring

/-- Absolute convergence for the differentiated test with any positive
normalisation of the logarithm. -/
theorem integrable_entropyDeriv (hα : 0 < α) (ht : t ∈ Ico (0:ℝ) 1) :
    Integrable (entropyDeriv ε α g t) (volume.prod volume) := by
  have hm := Real.measurable_log.comp
    ((measurable_const (a := α)).mul (hg.smooth t ht).continuous.measurable)
  have hf : Measurable (entropyDeriv ε α g t) :=
    (measurable_const.add hm).mul
      (measurable_const.mul (measurable_movingRhs (hg.smooth _ ht) _ _))
  refine (integrable_entropyWeight.const_mul
    (entropyLogConst C α * ε * (C 0 * ε * Lambda (1 - t)))).mono'
    hf.aestronglyMeasurable (.of_forall fun q => ?_)
  rw [Real.norm_eq_abs]
  exact hg.entropyDeriv_le hα ht q (hg.movingRhs_le ht.2 ⟨ht.1,le_rfl⟩ q)

/-- The total entropy has the integral of the formal derivative as
its derivative, also from the right at time zero. -/
theorem entropy_hasDerivWithinAt (ht : t ∈ Ico (0:ℝ) 1) :
    HasDerivWithinAt (fun r => entropy (fun z : Phase => physical ε g r z.1 z.2))
      (∫ q, entropyDeriv ε ε g t q ∂volume.prod volume) (Ico 0 1) t := by
  simp only [entropy_eq_moving]
  refine hasDerivWithinAt_integral_Ico (F := movingEntropy ε g) (dF := entropyDeriv ε ε g)
    (fun _ ht => hg.integrable_movingEntropy ht) (fun _ ht => hg.movingEntropy_deriv ht) ?_ ht
  intro T hT
  refine ⟨_, integrable_entropyWeight.const_mul (entropyLogConst C ε * ε *
    (C 0 * ε * Lambda (1 - T))), fun q r hr => ?_⟩
  exact hg.entropyDeriv_le hg.pos ⟨hr.1,hr.2.trans_lt hT.2⟩ q (hg.movingRhs_le hT.2 hr q)

/-- The log ε term cancels by the local conservation of mass. -/
theorem integral_entropyDeriv_normalise (ht : t ∈ Ico (0:ℝ) 1) :
    (∫ q, entropyDeriv ε ε g t q ∂volume.prod volume) =
    ∫ q, entropyDeriv ε 1 g t q ∂volume.prod volume := by
  let F := tested ε Invariant.mass (movingRhs ε (1 - t) (g t))
  have hi : Integrable F (volume.prod volume) := hg.integrable_tested_rhs ht Invariant.mass
  have he : entropyDeriv ε ε g t = (fun q => Real.log ε * F q) + entropyDeriv ε 1 g t := by
    funext q
    simp only [F, tested, Invariant.test, entropyDeriv, Real.log_mul hg.pos.ne'
      (hg.moving_pos ht q).ne', Pi.add_apply, one_mul]
    ring
  simp only [he, Pi.add_apply]
  rw [integral_add (hi.const_mul (Real.log ε)) (hg.integrable_entropyDeriv zero_lt_one ht),
    integral_const_mul, show (∫ q, F q ∂volume.prod volume) = 0 from hg.integral_tested_rhs ht _,
    mul_zero, zero_add]

end Controlled
end Landau
