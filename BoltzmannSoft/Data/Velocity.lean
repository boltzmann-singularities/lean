module

public import BoltzmannSoft.Data.Chain
public import BoltzmannSoft.Data.Moments

/-!
# Velocity regularity of the sheared datum

For Theorem 1 (`theo:main`, §1.2) we refine the derivative argument of
Remark 2 (`rem:data`) by differentiating at fixed y = x+v. The estimate
`velocity_derivative_bound` costs no powers of D(V). Dilation in y
gives an integrable factor D(V)⁻³ for each derivative order, leading
to the joint bounds `velocity_derivative_integrable` and
`velocity_derivative_L1`.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ContDiff

namespace BoltzmannSoft.InitialChain

/-- The real-valued sheared datum F(y,v) in §1.2. -/
def sheared (k : Kernel) (d : ℝ) (y v : Vel) : ℝ := datum k d (y - v) v

private theorem shear_contDiff {g : Phase → ℝ} (hg : ContDiff ℝ ω g) (y : Vel) :
    ContDiff ℝ ω (fun v : Vel => g (y - v, v)) := by
  have idv : ContDiff ℝ ω (fun v : Vel => v) := contDiff_id
  have hb : ContDiff ℝ ω (fun v : Vel => (y - v, v)) :=
    ((contDiff_const (c := y)).sub idv).prodMk idv
  exact hg.comp hb

private theorem shear_analytic (k : Kernel) (d : ℝ) (y : Vel) :
    ContDiff ℝ ω (sheared k d y) := by
  unfold sheared
  exact shear_contDiff (contDiff_omega_iff_analyticOnNhd.mpr (datum_analytic k d)) y

/-- Joint smoothness of every velocity derivative in both variables. -/
theorem velocity_contDiff (k : Kernel) (d : ℝ) (j : ℕ) :
    ContDiff ℝ ω (fun z : Phase => iteratedFDeriv ℝ j (sheared k d z.1) z.2) := by
  induction j with
  | zero =>
    have hy : ContDiff ℝ ω (fun z : Phase => z.1) := contDiff_fst
    have hv : ContDiff ℝ ω (fun z : Phase => z.2) := contDiff_snd
    have hs : ContDiff ℝ ω (fun z : Phase => sheared k d z.1 z.2) :=
      (datum_analytic k d).contDiff.comp ((hy.sub hv).prodMk hv)
    exact (continuousMultilinearCurryFin0 ℝ Vel ℝ).symm.contDiff.comp hs
  | succ j ih =>
    have hf : ContDiff ℝ ω (Function.uncurry
        (fun z : Phase => iteratedFDeriv ℝ j (sheared k d z.1))) := by
      have hy : ContDiff ℝ ω (fun p : Phase × Vel => p.1.1) :=
        contDiff_fst.comp contDiff_fst
      exact ih.comp (hy.prodMk (contDiff_snd (E := Phase) (F := Vel)))
    have hd : ContDiff ℝ ω
        (fun z : Phase => fderiv ℝ (iteratedFDeriv ℝ j (sheared k d z.1)) z.2) :=
      hf.fderiv contDiff_snd le_top
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => Vel) ℝ).symm.contDiff.comp hd

private theorem shear_lines (k : Kernel) (d : ℝ) {j : ℕ} (u : Fin j → Vel) :
    ∃ hs : List Phase, (∀ h ∈ hs, Y h = 0) ∧
      ∀ y : Vel, (fun v => iteratedFDeriv ℝ j (sheared k d y) v u) =
        fun v => mixed (fun p => datum k d p.1 p.2) hs (y - v, v) := by
  induction j with
  | zero => exact ⟨[], by simp, fun _ => rfl⟩
  | succ j ih =>
    obtain ⟨hs, hh, he⟩ := ih (Fin.tail u)
    refine ⟨(-u 0, u 0) :: hs, ?_, ?_⟩
    · intro h hmem
      rcases List.mem_cons.mp hmem with rfl | hm
      · simp [Y]
      · exact hh h hm
    intro y
    funext v
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ j (sheared k d y)) v :=
      ContDiff.differentiable_iteratedFDeriv (m := j) (n := ((j + 1 : ℕ) : ℕ∞ω))
        (by exact_mod_cast Nat.lt_succ_self j) ((shear_analytic k d y).analyticOnNhd
          (s := Set.univ) |>.contDiff) v
    rw [hd.iteratedFDeriv_succ_apply_left',
      ← (hd.continuousMultilinear_apply_const (Fin.tail u)).lineDeriv_eq_fderiv, he y, mixed]
    have hp (t : ℝ) :
        (y - (v + t • u 0), v + t • u 0) =
        ((y - v, v) : Phase) + t • ((-u 0, u 0) : Phase) := by
      apply Prod.ext
      · change y - (v + t • u 0) = y - v + t • (-u 0)
        rw [smul_neg, ← sub_eq_add_neg, sub_add_eq_sub_sub]
      · rfl
    unfold lineDeriv
    simp_rw [hp]

/-- The decay estimate for every order of velocity derivative at fixed y. -/
theorem velocity_derivative_bound (k : Kernel) (d : ℝ) (j : ℕ) :
    ∃ C : ℝ, ∀ y v : Vel, ‖iteratedFDeriv ℝ j (sheared k d y) v‖ ≤
      C * (profile k v * Real.exp (-(‖width k v • y‖ ^ 2 / 2))) := by
  let W : Phase → ℝ := fun z =>
    profile k z.2 * Real.exp (-(‖width k z.2 • z.1‖ ^ 2 / 2))
  have hw (z : Phase) : 0 < W z := mul_pos (profile_pos k z.2) (Real.exp_pos _)
  let T := fun z : Phase => (W z)⁻¹ • iteratedFDeriv ℝ j (sheared k d z.1) z.2
  have hb : ∀ u : Fin j → Vel, ∃ C : ℝ, ∀ z, ‖T z u‖ ≤ C := by
    intro u
    obtain ⟨hs, hh, he⟩ := shear_lines k d u
    obtain ⟨C, _, hc⟩ := fixed_derivative_bound k hs hh
    refine ⟨C * |d|, fun z => ?_⟩
    change ‖(W z)⁻¹ • (iteratedFDeriv ℝ j (sheared k d z.1) z.2 u)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw z)), Real.norm_eq_abs,
      inv_mul_le_iff₀ (hw z), mul_comm (W z), congrFun (he z.1) z.2]
    simpa only [W, Q, D, Y, sub_add_cancel, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      using hc d (z.1 - z.2, z.2)
  obtain ⟨C, hc⟩ := uniform_norm (A := Vel) T hb
  refine ⟨C, fun y v => ?_⟩
  have h := hc (y,v)
  unfold T at h
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw _)),
    inv_mul_le_iff₀ (hw _), mul_comm _ C] at h
  exact h

/-- The squared velocity derivative is integrable on the full sheared
phase space at every integer order. -/
theorem velocity_derivative_integrable (k : Kernel) (d : ℝ) (j : ℕ) :
    Integrable (fun z : Phase => ‖iteratedFDeriv ℝ j (sheared k d z.1) z.2‖ ^ 2)
      (volume.prod volume) := by
  let F := fun v => bracket v ^ 2 * profile k v
  have hm : Measurable F := by unfold F profile bracket; fun_prop
  have hn (v : Vel) : 0 ≤ F v := mul_nonneg (sq_nonneg _) (profile_pos k v).le
  obtain ⟨C, hc⟩ := velocity_derivative_bound k d j
  have hi := (shifted_scaled_gaussian_integrable k (fun _ => 0) measurable_const hm hn
    (energy_weight_integrable k)).const_mul (C ^ 2)
  refine hi.mono' ((velocity_contDiff k d j).continuous.norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have ha : profile k z.2 ≤ 1 := by
    simpa only [pow_zero, mul_one] using weight_le k z (j := 0) (Nat.zero_le _)
  have hb : profile k z.2 ^ 2 ≤ F z.2 := by
    rw [pow_two]
    have hV : 1 ≤ bracket z.2 := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
    exact mul_le_mul_of_nonneg_right (ha.trans (one_le_pow₀ hV)) (profile_pos _ _).le
  refine (pow_le_pow_left₀ (norm_nonneg _) (hc z.1 z.2) 2).trans ?_
  rw [add_zero, mul_pow, mul_pow, sq (Real.exp _), ← Real.exp_add,
    show -(‖width k z.2 • z.1‖ ^ 2 / 2) + -(‖width k z.2 • z.1‖ ^ 2 / 2) =
      -(‖width k z.2 • z.1‖ ^ 2) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)
    (sq_nonneg _)

/-- The first power is integrable as well. This permits Fourier
differentiation in v by the L¹ identity before applying Plancherel. -/
theorem velocity_derivative_L1 (k : Kernel) (d : ℝ) (j : ℕ) :
    Integrable (fun z : Phase => ‖iteratedFDeriv ℝ j (sheared k d z.1) z.2‖)
      (volume.prod volume) := by
  let F := fun v => bracket v ^ 2 * profile k v
  let g := fun y : Vel => Real.exp (-(‖y‖ ^ 2 / 2))
  have hg : Integrable g := by
    have h := integrable_focusing_gaussian (t := 1 - Real.sqrt (1/2))
      (sub_lt_self _ (by positivity))
    have he (y : Vel) : ‖(1 - (1 - Real.sqrt (1 / 2))) • y‖ ^ 2 = ‖y‖ ^ 2 / 2 := by
      rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ring
    simpa only [g, he] using h
  have hn (v : Vel) : 0 ≤ F v := mul_nonneg (sq_nonneg _) (profile_pos k v).le
  have hw : Integrable (fun z : Phase => F z.2 * g (width k z.2 • z.1))
      (volume.prod volume) := by
    have hm : Measurable (fun z : Phase => F z.2 * g (width k z.2 • z.1)) := by
      unfold F g profile width bracket
      fun_prop
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun v =>
        ((integrable_comp_smul_iff volume g (width_pos k v).ne').2 hg).const_mul (F v)
    · refine ((energy_weight_integrable k).mul_const (∫ x, g x)).congr
        (Filter.Eventually.of_forall fun v => ?_)
      have hp (x : Vel) : 0 ≤ F v * g (width k v • x) :=
        mul_nonneg (hn v) (Real.exp_pos _).le
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (hp _)]
      rw [integral_const_mul, Measure.integral_comp_smul volume g,
        show Module.finrank ℝ Vel = 3 by simp [Vel], smul_eq_mul,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (width_pos k v).le _)),
        show width k v ^ (-3 : ℤ) = (width k v ^ 3)⁻¹ by norm_num, mul_assoc]
  obtain ⟨C, hc⟩ := velocity_derivative_bound k d j
  refine (hw.const_mul |C|).mono' (velocity_contDiff k d j).continuous.norm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hV : 1 ≤ bracket z.2 := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hb : profile k z.2 ≤ F z.2 :=
    le_mul_of_one_le_left (profile_pos k z.2).le (one_le_pow₀ hV)
  exact (hc z.1 z.2).trans (mul_le_mul (le_abs_self C)
    (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)
    (mul_nonneg (profile_pos k z.2).le (Real.exp_pos _).le) (abs_nonneg _))

end BoltzmannSoft.InitialChain
