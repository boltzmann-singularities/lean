module

public import BoltzmannBlowup.Data.Sobolev

/-!
# Quantitative velocity regularity of the sheared datum

Section 2.1 after (2.1), `eq:chain`, in the proof of Theorem 1 (`theo:main`).
At fixed y all velocity derivatives have a Gaussian bound uniform in γ.
`sheared_velocity_sobolev_bound` integrates the partial Fourier estimate,
with the factor 4ⁿ from the three coordinate directions. In particular,
`sheared_velocity_sobolev_integer` gives every integer order separately
and `sheared_velocity_sobolev_uniform` bounds the squared norm by Cₙ d².
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped FourierTransform ContDiff Real

namespace BoltzmannBlowup

open InitialChain

private theorem sheared_velocity_smooth (k : Kernel) (d : ℝ) (y : Vel) :
    ContDiff ℝ ∞ (sheared k d y) := by
  have idv : ContDiff ℝ ∞ (fun v : Vel => v) := contDiff_id
  have h := (datum_smooth k d).comp (((contDiff_const (c := y)).sub idv).prodMk idv)
  change ContDiff ℝ ∞ (fun v => sheared k d y v)
  simpa only [Function.comp_def, sheared] using h

private theorem tangent_directions {j : ℕ} (u : Fin j → Vel) :
    ∃ hs : List Phase, (∀ h ∈ hs, Y h = 0) ∧
      ∀ (k : Kernel) (y : Vel), (fun v => iteratedFDeriv ℝ j (sheared k 1 y) v u) =
        fun v => mixed (fun p => datum k 1 p.1 p.2) hs (y - v, v) := by
  induction j with
  | zero => exact ⟨[], by simp, fun _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨hs, hh, he⟩ := ih (Fin.tail u)
    refine ⟨(-u 0, u 0) :: hs, ?_, ?_⟩
    · intro h hmem
      rcases List.mem_cons.mp hmem with rfl | hm
      · simp [Y]
      · exact hh h hm
    intro k y
    funext v
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ j (sheared k 1 y)) v :=
      ContDiff.differentiable_iteratedFDeriv (m := j) (n := ((j + 1 : ℕ) : ℕ∞ω))
        (by exact_mod_cast Nat.lt_succ_self j) ((sheared_velocity_smooth k 1 y).of_le (by simp)) v
    rw [hd.iteratedFDeriv_succ_apply_left',
      ← (hd.continuousMultilinear_apply_const (Fin.tail u)).lineDeriv_eq_fderiv,
      he k y, mixed]
    have hp (t : ℝ) :
        (y - (v + t • u 0), v + t • u 0) =
        ((y - v, v) : Phase) + t • ((-u 0, u 0) : Phase) := by
      apply Prod.ext
      · change y - (v + t • u 0) = y - v + t • (-u 0)
        rw [smul_neg, ← sub_eq_add_neg, sub_add_eq_sub_sub]
      · rfl
    unfold lineDeriv
    simp_rw [hp]

/-- The operator norm of a pure velocity derivative at fixed y costs no
power of the concentration width. The constant depends only on the order. -/
theorem velocity_derivative_uniform (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Kernel) (d : ℝ) (y v : Vel),
      ‖iteratedFDeriv ℝ j (sheared k d y) v‖ ≤
        C * |d| * (profile k v * Real.exp (-(‖width k v • y‖ ^ 2 / 2))) := by
  let W (k : Kernel) (y v : Vel) := profile k v * Real.exp (-(‖width k v • y‖ ^ 2 / 2))
  have hw (k : Kernel) (y v : Vel) : 0 < W k y v :=
    mul_pos (profile_pos k v) (Real.exp_pos _)
  let T := fun p : Kernel × Phase =>
    (W p.1 p.2.1 p.2.2)⁻¹ • iteratedFDeriv ℝ j (sheared p.1 1 p.2.1) p.2.2
  have hb (u : Fin j → Vel) : ∃ C : ℝ, ∀ p, ‖T p u‖ ≤ C := by
    obtain ⟨hs, hh, he⟩ := tangent_directions u
    obtain ⟨C, _, hc⟩ := fixed_derivative_bound_uniform hs hh
    refine ⟨C, fun ⟨k, y, v⟩ => ?_⟩
    change ‖(W k y v)⁻¹ • (iteratedFDeriv ℝ j (sheared k 1 y) v u)‖ ≤ C
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw k y v)),
      inv_mul_le_iff₀ (hw k y v), Real.norm_eq_abs, congrFun (he k y) v, mul_comm _ C]
    simpa only [W, Q, D, Y, sub_add_cancel, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, abs_one, mul_one] using hc k 1 (y - v, v)
  obtain ⟨C, hc⟩ := uniform_norm_family (A := Vel) T hb
  refine ⟨max C 0, le_max_right _ _, fun k d y v => ?_⟩
  have hs := (hc (k, y, v)).trans (le_max_left C 0)
  change ‖(W k y v)⁻¹ • iteratedFDeriv ℝ j (sheared k 1 y) v‖ ≤ max C 0 at hs
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw k y v)),
    inv_mul_le_iff₀ (hw k y v)] at hs
  have he : sheared k d y = d • sheared k 1 y := by
    funext v
    simp only [Pi.smul_apply, smul_eq_mul, sheared, datum, one_mul, mul_assoc]
  have hf : ContDiff ℝ j (sheared k 1 y) := (sheared_velocity_smooth k 1 y).of_le (by simp)
  rw [he, iteratedFDeriv_const_smul_apply hf.contDiffAt, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hs (abs_nonneg d)).trans_eq (by unfold W; ring)

/-- Quantitative L²_y H^s_v bound for the sheared datum. Only the zeroth
and nth derivatives enter the right hand side for 0 ≤ s ≤ n. -/
theorem sheared_velocity_sobolev_bound (k : Kernel) (d : ℝ) (n : ℕ)
    {s : ℝ} (hs : 0 ≤ s) (hsn : s ≤ n) :
    let G := fun z : Phase => (1 + ‖z.1‖ ^ 2) ^ s *
      ‖𝓕 (fun v => (sheared k d z.2 v : ℂ)) z.1‖ ^ 2
    Integrable G (volume.prod volume) ∧
      (∫ z, G z ∂volume.prod volume) ≤ 4 ^ n *
        ((∫ z : Phase, ‖sheared k d z.1 z.2‖ ^ 2 ∂volume.prod volume) +
          3 * ∫ z : Phase, ‖iteratedFDeriv ℝ n (sheared k d z.1) z.2‖ ^ 2 ∂volume.prod volume) := by
  intro G
  have hm : Measurable (fun z : Phase => sheared k d z.1 z.2) :=
    (datum_smooth k d).continuous.measurable.comp
      (show Measurable (fun z : Phase => (z.1 - z.2, z.2)) by fun_prop)
  have hi := velocity_derivative_L1 k d
  have h₂ : Integrable (fun z : Phase => ‖sheared k d z.1 z.2‖ ^ 2) (volume.prod volume) := by
    simpa only [norm_iteratedFDeriv_zero] using velocity_derivative_integrable k d 0
  have hn := velocity_derivative_integrable k d n
  have hG : Integrable G (volume.prod volume) :=
    velocity_sobolev_of_derivatives (g := sheared k d) hs hsn hm
      (sheared_velocity_smooth k d) (fun j _ => hi j) h₂ hn
  refine ⟨hG, ?_⟩
  rw [integral_prod_symm _ hG, integral_prod _ h₂, integral_prod _ hn,
    ← integral_const_mul, ← integral_add h₂.integral_prod_left (hn.integral_prod_left.const_mul 3),
    ← integral_const_mul]
  refine integral_mono_ae hG.integral_prod_right
    ((h₂.integral_prod_left.add (hn.integral_prod_left.const_mul 3)).const_mul (4 ^ n)) ?_
  have hall : ∀ᵐ y ∂(volume : Measure Vel), ∀ j : ℕ, j ≤ n →
      Integrable (fun v => ‖iteratedFDeriv ℝ j (sheared k d y) v‖) :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun _ => (hi j).prod_right_ae
  filter_upwards [hall, h₂.prod_right_ae, hn.prod_right_ae] with y hy h₂y hny
  have h := (derivative_sobolev_bound hs hsn (sheared_velocity_smooth k d y) hy h₂y hny).2
  rw [show Module.finrank ℝ Vel = 3 by simp [Vel], Nat.cast_ofNat,
    show (1 : ℝ) + 3 = 4 by norm_num] at h
  exact h

/-- At every integer order j, the sheared initial datum is in L²_y H^j_v. -/
theorem sheared_velocity_sobolev_integer (k : Kernel) (d : ℝ) (j : ℕ) :
    Integrable (fun z : Phase => (1 + ‖z.1‖ ^ 2) ^ (j : ℝ) *
      ‖𝓕 (fun v => (sheared k d z.2 v : ℂ)) z.1‖ ^ 2) (volume.prod volume) :=
  (sheared_velocity_sobolev_bound k d j (Nat.cast_nonneg j) le_rfl).1


/-- All squared velocity derivative integrals are O(d²) uniformly in γ.
This uses the same critical logarithm as the kinetic energy. -/
theorem velocity_derivative_square_uniform (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Kernel) (d : ℝ),
      (∫ z : Phase, ‖iteratedFDeriv ℝ j (sheared k d z.1) z.2‖ ^ 2 ∂volume.prod volume)
        ≤ C * d ^ 2 := by
  obtain ⟨A, _, ha⟩ := velocity_derivative_uniform j
  let W := fun v : Vel =>
    (bracket v ^ 3 * Real.log (Real.exp 1 + bracket v) ^ (41/40 : ℝ))⁻¹
  let G := fun y : Vel => Real.exp (-(‖y‖ ^ 2))
  have hG : Integrable G := by
    simpa only [G, sub_zero, one_smul] using
      integrable_focusing_gaussian (by norm_num : (0 : ℝ) < 1)
  have hW : Integrable W := integrable_critical_log (by norm_num)
  have hw (v : Vel) : 0 ≤ W v := by
    rw [show W v = _ from (energy_weight_eq Kernel.constant v).symm]
    have := width_pos Kernel.constant v
    have := profile_pos Kernel.constant v
    positivity
  have hw' : 0 ≤ ∫ v, W v := integral_nonneg hw
  have hg : 0 ≤ ∫ y, G y := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨A ^ 2 * (∫ y, G y) * (∫ v, W v), by positivity, fun k d => ?_⟩
  have hi := velocity_derivative_integrable k d j
  rw [integral_prod_symm _ hi]
  let B := A ^ 2 * d ^ 2 * ∫ y, G y
  refine le_trans (b := ∫ v, B * W v) ?_ (le_of_eq ?_)
  · refine integral_mono hi.integral_prod_right (hW.const_mul B) (fun v => ?_)
    have hp := profile_pos k v
    have hd := width_pos k v
    have hV : 1 ≤ bracket v := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
    have hb : profile k v ^ 2 ≤ bracket v ^ 2 * profile k v := by
      have h₁ : profile k v ≤ 1 := by
        simpa only [pow_zero, mul_one] using weight_le k (0, v) (j := 0) (Nat.zero_le _)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (h₁.trans (one_le_pow₀ hV)) hp.le
    have hbound := ((integrable_comp_smul_iff volume G hd.ne').2 hG).const_mul
      (A ^ 2 * d ^ 2 * (bracket v ^ 2 * profile k v))
    refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hbound
      (Eventually.of_forall fun y => ?_)) (le_of_eq ?_)
    · refine (pow_le_pow_left₀ (norm_nonneg _) (ha k d y v) 2).trans ?_
      rw [mul_pow, mul_pow, mul_pow, sq_abs, sq (Real.exp _), ← Real.exp_add,
        show -(‖width k v • y‖ ^ 2 / 2) + -(‖width k v • y‖ ^ 2 / 2) =
          -(‖width k v • y‖ ^ 2) by ring, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity))
        (Real.exp_pos _).le
    · rw [integral_const_mul, Measure.integral_comp_smul volume G,
        show Module.finrank ℝ Vel = 3 by simp [Vel], smul_eq_mul,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hd.le _)),
        show W v = _ from (energy_weight_eq k v).symm,
        show width k v ^ (-3 : ℤ) = (width k v ^ 3)⁻¹ by norm_num]
      unfold B
      ring
  · rw [integral_const_mul]
    unfold B
    ring

/-- A single constant for all γ and all exponents in [0,n] in the velocity
estimate. In particular n = 9 covers every sγ in the revised manuscript. -/
theorem sheared_velocity_sobolev_uniform (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Kernel) (d s : ℝ), 0 ≤ s → s ≤ n →
      (∫ z : Phase, (1 + ‖z.1‖ ^ 2) ^ s *
        ‖𝓕 (fun v => (sheared k d z.2 v : ℂ)) z.1‖ ^ 2 ∂volume.prod volume) ≤ C * d ^ 2 := by
  obtain ⟨A, hA, ha⟩ := velocity_derivative_square_uniform 0
  obtain ⟨B, hB, hb⟩ := velocity_derivative_square_uniform n
  refine ⟨4 ^ n * (A + 3 * B), by positivity, fun k d s hs hsn => ?_⟩
  have h₀ := ha k d
  simp only [norm_iteratedFDeriv_zero] at h₀
  refine (sheared_velocity_sobolev_bound k d n hs hsn).2.trans ?_
  rw [mul_assoc _ (A + 3 * B), add_mul, mul_assoc 3 B]
  exact mul_le_mul_of_nonneg_left (add_le_add h₀ (mul_le_mul_of_nonneg_left (hb k d)
    (by norm_num))) (by positivity)

end BoltzmannBlowup
